import OMAStatements.S_oeis_a179383

-- Reduction oeis-a179383.R1 of A179383: a(n) = 2*k(n)-1 where k(n) is the sequence of positions of records in A179382.
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a179383_R1

open OMA.S_oeis_a179383 Finset Function

-- Following the orbit observations of @perturbedmuffin and @ilpoli.
-- Doubling wraps at precisely the odd residues, reversing one odd-part step.

lemma twoUnit {d : ℕ} (ho : Odd d) : IsUnit (2 : ZMod d) := by
  simpa using (ZMod.isUnit_iff_coprime 2 d).mpr (Nat.coprime_two_left.mpr ho)

lemma residueCast (d i : ℕ) [NeZero d] : ((2^i % d : ℕ) : ZMod d) = 2^i := by
  simp

lemma residueEnd {d : ℕ} (hd : 1 < d) : 2^(orderOf (2 : ZMod d)) % d = 1 := by
  have : NeZero d := ⟨by omega⟩
  have h := congrArg ZMod.val (pow_orderOf_eq_one (2 : ZMod d))
  rw [← residueCast, ZMod.val_natCast, Nat.mod_mod, ← Nat.cast_one (R := ZMod d),
    ZMod.val_natCast, Nat.mod_eq_of_lt hd] at h
  exact h

lemma distinctPowers {d : ℕ} (hd : 1 < d) (ho : Odd d) :
    Set.InjOn (fun i : ℕ => 2^(i+1) % d) (↑(range (orderOf (2 : ZMod d))) : Set ℕ) := by
  have : NeZero d := ⟨by omega⟩
  intro i hi j hj he
  have h := congrArg (fun x : ℕ => (x : ZMod d)) he
  change ((2^(i+1) % d : ℕ) : ZMod d) = ((2^(j+1) % d : ℕ) : ZMod d) at h
  rw [residueCast, residueCast, pow_succ, pow_succ] at h
  exact pow_injOn_Iio_orderOf (mem_range.mp hi) (mem_range.mp hj) ((twoUnit ho).mul_right_cancel h)

lemma oddStrip {x : ℕ} (h : Odd x) : x / 2 ^ x.factorization 2 = x := by
  rw [Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ x from fun hd =>
    (Nat.not_even_iff_odd.mpr h) (even_iff_two_dvd.mpr hd)),pow_zero,Nat.div_one]

lemma doubleStrip (x : ℕ) : (2*x) / 2 ^ (2*x).factorization 2 = x / 2 ^ x.factorization 2 := by
  rw [Nat.ordCompl_mul]
  have h : 2 / 2 ^ (2 : ℕ).factorization 2 = 1 := by simp [Nat.prime_two.factorization]
  rw [h,one_mul]

lemma walk {d : ℕ} (hd : 1 < d) (ho : Odd d) :
    let x := fun i : ℕ => 2^i % d
    let a := fun i : ℕ => x i / 2 ^ (x i).factorization 2
    let c := fun i : ℕ => ((range i).filter fun j => Odd (x (j+1))).card
    ∀ i j, i ≤ j → (step d)^[c j - c i] (a j) = a i := by
  intro x a c i j hij
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    have hx : x (j+1) = 2*x j % d := by
      unfold x
      rw [pow_succ', Nat.mul_mod_mod]
    have hb : x j < d := Nat.mod_lt _ (by omega)
    have hm : c i ≤ c j := card_le_card (filter_subset_filter _ (range_mono h))
    have hc : c (j+1) = c j + if Odd (x (j+1)) then 1 else 0 := by
      unfold c
      rw [range_add_one]
      by_cases hh : Odd (x (j+1)) <;> simp [Finset.filter_insert, hh]
    by_cases h2 : 2*x j < d
    · rw [Nat.mod_eq_of_lt h2] at hx
      have he : ¬ Odd (x (j+1)) := by rw [hx,Nat.odd_iff]; omega
      have ha : a (j+1) = a j := by unfold a; rw [hx, doubleStrip]
      rw [hc, if_neg he, Nat.add_zero, ha]
      exact ih
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hx
      have he : Odd (x (j+1)) := by rw [Nat.odd_iff] at ho ⊢; omega
      have ha : step d (a (j+1)) = a j := by
        unfold a
        rw [oddStrip he]
        unfold step
        rw [show x (j+1) + d = 2 * x j by omega, doubleStrip]
      rw [hc, if_pos he, show c j + 1 - c i = (c j - c i) + 1 by omega, iterate_succ_apply, ha]
      exact ih


lemma periodCount {n d : ℕ} (heq : 2*n-1 = d) (hd : 1 < d) (ho : Odd d) :
    let S := (range (orderOf (2 : ZMod d))).image fun i : ℕ => 2^(i+1) % d
    P n = (S.filter Odd).card := by
  have : NeZero d := ⟨by omega⟩
  intro S
  let T := orderOf (2 : ZMod d)
  let x := fun i : ℕ => 2^i % d
  let A := fun i : ℕ => x i / 2 ^ (x i).factorization 2
  let C := fun i : ℕ => ((range i).filter fun j => Odd (x (j+1))).card
  have ht : 0 < T := (twoUnit ho).isOfFinOrder.orderOf_pos
  have hx : x T = 1 := residueEnd hd
  have hA : A T = 1 := by unfold A; rw [hx, oddStrip odd_one]
  have ha : A 0 = 1 := by
    unfold A x
    rw [pow_zero, Nat.mod_eq_of_lt hd, oddStrip odd_one]
  have w : ∀ i j, i ≤ j → (step d)^[C j - C i] (A j) = A i := walk hd ho
  have hCT : C T = (S.filter Odd).card := by
    unfold S
    rw [filter_image]
    exact (card_image_of_injOn ((distinctPowers hd ho).mono
      (show (↑((range T).filter fun j => Odd (x (j+1))) : Set ℕ) ⊆ ↑(range T)
        from fun _ h => (mem_filter.mp h).1))).symm
  have hpos : 1 ≤ C T := by
    apply Finset.card_pos.mpr
    refine ⟨T-1, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩⟩
    rw [Nat.sub_add_cancel ht,hx]
    exact odd_one
  let R := {k : ℕ | 1 ≤ k ∧ (step d)^[k] 1 = 1}
  have hm : C T ∈ R := by
    refine ⟨hpos, ?_⟩
    have hh := w 0 T (Nat.zero_le _)
    rw [hA,ha,show C 0 = 0 by simp [C],Nat.sub_zero] at hh
    exact hh
  have hP : P n = sInf R := by unfold P; rw [heq]
  refine le_antisymm (by rw [hP, ← hCT]; exact Nat.sInf_le hm) ?_
  have hret : P n ∈ R := hP.symm ▸ Nat.sInf_mem (show R.Nonempty from ⟨_,hm⟩)
  have hper : IsPeriodicPt (step d) (P n) 1 := hret.2
  have sub : S.filter Odd ⊆ (range (P n)).image (fun k => (step d)^[k] 1) := by
    intro y hy
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    let k := C T - C (i+1)
    refine mem_image.mpr ⟨k % P n, mem_range.mpr (Nat.mod_lt _ hret.1), ?_⟩
    have hh := w (i+1) T (mem_range.mp hi)
    have hAi : A (i+1) = x (i+1) := oddStrip hy'
    rw [hA,hAi] at hh
    exact (hper.iterate_mod_apply k).trans hh
  exact (card_le_card sub).trans (card_image_le.trans_eq (card_range _))


lemma orbitFacts {d : ℕ} (hd : 1 < d) (ho : Odd d) :
    let S := (range (orderOf (2 : ZMod d))).image fun i : ℕ => 2^(i+1) % d
    S.card = orderOf (2 : ZMod d) ∧ S ⊆ (range d).filter d.Coprime ∧
    ∀ x ∈ S, 2*x < d → 2*x ∈ S := by
  have : NeZero d := ⟨by omega⟩
  intro S
  let T := orderOf (2 : ZMod d)
  have ht : 0 < T := (twoUnit ho).isOfFinOrder.orderOf_pos
  refine ⟨(card_image_of_injOn (distinctPowers hd ho)).trans (card_range _), ?_, ?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
    rw [Nat.coprime_comm, ← ZMod.isUnit_iff_coprime, residueCast]
    exact (twoUnit ho).pow _
  · intro x hx hlt
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    refine mem_image.mpr ⟨(i+1) % T, mem_range.mpr (Nat.mod_lt _ ht), ?_⟩
    have hh := congrArg (fun y : ZMod d => y.val)
      (congrArg (fun z : ZMod d => 2*z) (pow_mod_orderOf (2 : ZMod d) (i+1)))
    change (2 * (2 : ZMod d)^((i+1)%T)).val = (2 * (2 : ZMod d)^(i+1)).val at hh
    rw [← pow_succ', ← pow_succ', ← residueCast, ← residueCast, ZMod.val_natCast,
      ZMod.val_natCast, Nat.mod_mod, Nat.mod_mod] at hh
    rw [hh, pow_succ', ← Nat.mul_mod_mod, Nat.mod_eq_of_lt hlt]

lemma balance {d : ℕ} (hd : 1 < d) (ho : Odd d) :
    let U := (range d).filter d.Coprime
    2 * (U.filter Odd).card = d.totient := by
  intro U
  have flip (x : ℕ) (hx : x ∈ U) : d-x ∈ U ∧ x < d := by
    obtain ⟨hl,hc⟩ := mem_filter.mp hx
    have h := mem_range.mp hl
    have hz : x ≠ 0 := by
      rintro rfl
      simp at hc
      omega
    exact ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), (Nat.coprime_self_sub_right h.le).mpr hc⟩,h⟩
  rw [Nat.odd_iff] at ho
  have hcard : (U.filter Odd).card = (U.filter fun x => ¬ Odd x).card := by
    apply card_bij (fun a _ => d-a)
    · intro x hx
      obtain ⟨h,hx⟩ := mem_filter.mp hx
      obtain ⟨hh,hl⟩ := flip x h
      exact mem_filter.mpr ⟨hh,by rw [Nat.odd_iff] at hx ⊢; omega⟩
    · intro a ha b hb he
      have := (flip a (mem_filter.mp ha).1).2
      have := (flip b (mem_filter.mp hb).1).2
      omega
    · intro x hx
      obtain ⟨h,hx⟩ := mem_filter.mp hx
      obtain ⟨hh,hl⟩ := flip x h
      exact ⟨d-x,mem_filter.mpr ⟨hh, by rw [Nat.odd_iff] at hx ⊢; omega⟩,by omega⟩
  change _ = U.card
  have h := card_filter_add_card_filter_not (s := U) Odd
  omega

lemma oddBound {d : ℕ} (ho : Odd d) (S : Finset ℕ) (hl : ∀ x ∈ S, x < d)
    (hc : ∀ x ∈ S, 2*x < d → 2*x ∈ S) :
    2 * (S.filter Odd).card ≤ S.card + d / 4 := by
  let O := S.filter Odd
  have hsmall : (O.filter fun x => 2*x < d).card ≤ (S.filter fun x => ¬ Odd x).card := by
    apply card_le_card_of_injOn (fun x => 2*x)
    · intro x hx
      obtain ⟨h1,h2⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hc _ (mem_filter.mp h1).1 h2, by dsimp; rw [Nat.odd_iff]; omega⟩
    · intro a _ b _ h
      dsimp at h
      omega
  have hlarge : (O.filter fun x => ¬ 2*x < d).card ≤ d/4 := by
    rw [← card_range (d/4)]
    have aux (x) (h : x ∈ O.filter fun x => ¬ 2*x < d) :
        x < d ∧ d % 2 = 1 ∧ x % 2 = 1 ∧ d ≤ 2*x := by
      obtain ⟨h1,h2⟩ := mem_filter.mp h
      obtain ⟨h3,h4⟩ := mem_filter.mp h1
      exact ⟨hl x h3,Nat.odd_iff.mp ho,Nat.odd_iff.mp h4,le_of_not_gt h2⟩
    apply card_le_card_of_injOn (fun x => (d-x)/2-1)
    · intro x hx
      have := aux x hx
      exact mem_range.mpr (by dsimp; omega)
    · intro a ha b hb he
      have := aux a ha
      have := aux b hb
      dsimp at he
      omega
  have he := card_filter_add_card_filter_not (s := O) (fun x => 2*x < d)
  have he' := card_filter_add_card_filter_not (s := S) Odd
  change O.card + _ = _ at he'
  change 2 * O.card ≤ _
  omega


lemma compare {i : ℕ} (hi : 0 < i) :
    let d := 2*i+1
    let t := orderOf (2 : ZMod d)
    t ≤ d.totient ∧ 2 * P (i+1) ≤ d.totient ∧
    (t = d.totient → 2 * P (i+1) = t) ∧
    (t ≠ d.totient → t ≤ d.totient/2 ∧ 2 * P (i+1) ≤ d.totient/2 + d/4) := by
  intro d t
  have hd : 1 < d := by unfold d; omega
  have ho : Odd d := ⟨i,rfl⟩
  have : NeZero d := ⟨by omega⟩
  let S := (range t).image fun j : ℕ => 2^(j+1) % d
  let U := (range d).filter d.Coprime
  have hw : P (i+1) = (S.filter Odd).card := periodCount (by unfold d; omega) hd ho
  have hf : S.card = t ∧ S ⊆ U ∧ ∀ x ∈ S, 2*x < d → 2*x ∈ S := orbitFacts hd ho
  have hb : 2 * (U.filter Odd).card = d.totient := balance hd ho
  have hle : t ≤ d.totient := hf.1 ▸ (card_le_card hf.2.1 : S.card ≤ d.totient)
  rw [hw]
  refine ⟨hle, (Nat.mul_le_mul_left 2 (card_le_card (filter_subset_filter Odd hf.2.1))).trans_eq hb,
    ?_, ?_⟩
  · intro he
    have hu := eq_of_subset_of_card_le hf.2.1 (show U.card ≤ S.card by rw [hf.1,he]; exact le_rfl)
    rw [hu,hb,he]
  · intro hn
    have hdiv : t ∣ d.totient := by
      apply orderOf_dvd_of_pow_eq_one
      have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
        (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr ho))
      simpa using h
    have hhalf : t ≤ d.totient / 2 := by
      obtain ⟨k,hk⟩ := hdiv
      have ht : 0 < t := (twoUnit ho).isOfFinOrder.orderOf_pos
      have hk2 : 2 ≤ k := by
        by_contra! h
        interval_cases k <;> simp_all
      have h2 := Nat.mul_le_mul_left t hk2
      omega
    have h := oddBound ho S (fun _ hx => mem_range.mp (mem_filter.mp (hf.2.1 hx)).1) hf.2.2
    rw [hf.1] at h
    exact ⟨hhalf,by omega⟩


-- The three inputs ask for primes with primitive root 2 in explicit intervals.
def H1 : Prop :=
  ∀ d : ℕ, 5 ≤ d → Odd d → ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧
    orderOf (2 : ZMod q) = q-1 ∧ d.totient/2 + d/4 ≤ q ∧ q ≤ d

def H2 : Prop :=
  ∀ p k : ℕ, p.Prime → Odd p → 3 ≤ k →
    orderOf (2 : ZMod (p^k)) = (p^k).totient →
    ∃ q : ℕ, q.Prime ∧ orderOf (2 : ZMod q) = q-1 ∧ (p^k).totient < q ∧ q < p^k

def H3 : Prop :=
  ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p →
    orderOf (2 : ZMod (p^2)) = (p^2).totient →
    ∃ q : ℕ, q.Prime ∧ orderOf (2 : ZMod q) = q-1 ∧ (p^2).totient < q ∧ q < p^2

lemma fullPower {d : ℕ} (hd : 1 < d) (ho : Odd d)
    (hf : orderOf (2 : ZMod d) = d.totient) :
    ∃ p k : ℕ, p.Prime ∧ Odd p ∧ d = p^k := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨u,hu⟩ := twoUnit ho
  apply (ZMod.isCyclic_units_iff_of_odd ho).mp
  apply isCyclic_of_orderOf_eq_card u
  rw [← orderOf_units, hu, hf, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

lemma initial : P 1 = 1 ∧ orderOf (2 : ZMod 1) = 1 ∧
    orderOf (2 : ZMod 3) = 2 ∧ P 2 = 1 := by
  have hp : P 1 = 1 := by
    let R := {k : ℕ | 1 ≤ k ∧ (step 1)^[k] 1 = 1}
    have h : 1 ∈ R := by
      refine ⟨le_rfl,?_⟩
      change (2 : ℕ) / 2 ^ (2 : ℕ).factorization 2 = 1
      simp [Nat.prime_two.factorization]
    exact le_antisymm (Nat.sInf_le (s := R) h)
      (Nat.sInf_mem (show R.Nonempty from ⟨1,h⟩)).1
  have h3 : orderOf (2 : ZMod 3) = 2 := by
    have hd : orderOf (2 : ZMod 3) ∣ 2 := orderOf_dvd_of_pow_eq_one (by decide)
    exact ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left (by rw [orderOf_eq_one_iff]; decide)
  refine ⟨hp, orderOf_eq_one_iff.mpr (Subsingleton.elim _ _), h3, ?_⟩
  have h : 2 * P 2 = orderOf (2 : ZMod 3) := (compare (i := 1) (by decide)).2.2.1
    (by change orderOf (2 : ZMod 3) = Nat.totient 3; rw [h3, Nat.totient_prime (by decide)])
  omega

lemma primeValue {q : ℕ} (hq : q.Prime) (hl : 3 ≤ q)
    (hf : orderOf (2 : ZMod q) = q-1) :
    ∃ j : ℕ, 0 < j ∧ q = 2*j+1 ∧ orderOf (2 : ZMod (2*j+1)) = 2*j ∧ P (j+1) = j := by
  obtain ⟨j,rfl⟩ := hq.odd_of_ne_two (by omega)
  have hj : 0 < j := by omega
  have hp := (compare hj).2.2.1 (hf.trans (Nat.totient_prime hq).symm)
  exact ⟨j,hj,rfl,by omega,by omega⟩

lemma prior {q i : ℕ} (hq : q.Prime) (hl : 3 ≤ q)
    (hf : orderOf (2 : ZMod q) = q-1) (hlt : q < 2*i+1) (hr : IsRecOrd i) :
    q ≤ orderOf (2 : ZMod (2*i+1)) := by
  obtain ⟨j,_,rfl,he,_⟩ := primeValue hq hl hf
  have h := hr j (by omega)
  omega


lemma dominate (h1 : H1) {i : ℕ} (hi : 0 < i) :
    ∃ j : ℕ, 0 < j ∧ j ≤ i ∧ orderOf (2 : ZMod (2*j+1)) = (2*j+1).totient ∧
      2 * P (j+1) = orderOf (2 : ZMod (2*j+1)) ∧ P (i+1) ≤ P (j+1) ∧
      orderOf (2 : ZMod (2*i+1)) ≤ orderOf (2 : ZMod (2*j+1)) := by
  by_cases h : orderOf (2 : ZMod (2*i+1)) = (2*i+1).totient
  · exact ⟨i,hi,le_rfl,h,(compare hi).2.2.1 h,le_rfl,le_rfl⟩
  have hi2 : 2 ≤ i := by
    by_contra! hlt
    have : i = 1 := by omega
    subst i
    apply h
    change orderOf (2 : ZMod 3) = Nat.totient 3
    rw [initial.2.2.1, Nat.totient_prime (by decide)]
  obtain ⟨q,hq,hl,hf,hb,hu⟩ := h1 (2*i+1) (by omega) ⟨i,rfl⟩
  obtain ⟨j,hj,rfl,he,hp⟩ := primeValue hq hl hf
  obtain ⟨ht,hw⟩ := (compare hi).2.2.2 h
  refine ⟨j,hj,by omega,hf.trans (Nat.totient_prime hq).symm,by omega,by omega,?_⟩
  have : 1 ≤ (2*i+1)/4 := by omega
  omega

lemma recFull (h1 : H1) {i : ℕ} (hi : 0 < i) (hr : IsRecOrd i) :
    orderOf (2 : ZMod (2*i+1)) = (2*i+1).totient := by
  obtain ⟨j,_,hji,hj,_,_,he⟩ := dominate h1 hi
  rcases hji.eq_or_lt with rfl | hlt
  · exact hj
  · exact ((hr _ hlt).not_ge he).elim

lemma recEquiv (h1 : H1) {i : ℕ} (hi : 2 ≤ i) :
    IsRecP (i+1) ↔ IsRecOrd i := by
  obtain ⟨hp,h0,h3,hp2⟩ := initial
  have h3' : orderOf (2 : ZMod (2*1+1)) = 2 := h3
  have h0' : orderOf (2 : ZMod (2*0+1)) = 1 := h0
  constructor
  · intro hr
    obtain ⟨j,_,hji,_,hb,hj,_⟩ := dominate h1 (show 0 < i by omega)
    have hj' : j = i := hji.eq_or_lt.resolve_right fun hl =>
      (hr.2 (j+1) (by omega) (by omega)).not_ge hj
    subst j
    intro k hk
    by_cases hk0 : k = 0
    · subst k
      have := hr.2 1 le_rfl (by omega)
      omega
    obtain ⟨l,_,hl,_,he,_,ht⟩ := dominate h1 (show 0 < k by omega)
    have := hr.2 (l+1) (by omega) (by omega)
    omega
  · intro hr
    have he := (compare (show 0 < i by omega)).2.2.1 (recFull h1 (by omega) hr)
    refine ⟨by omega, ?_⟩
    rintro (_ | k) hk hki
    · omega
    by_cases hk0 : k = 0
    · subst k
      have := hr 1 (by omega)
      change P 1 < P (i+1)
      omega
    obtain ⟨l,_,hl,_,hb,ht,_⟩ := dominate h1 (show 0 < k by omega)
    have := hr l (by omega)
    omega

lemma recordsInfinite (h1 : H1) : (Set.ofPred IsRecP).Infinite := by
  classical
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨q,hq,hq3,hf,hb,_⟩ := h1 (2*(4*a+4)+1) (by omega) ⟨_,rfl⟩
  obtain ⟨j,hj,rfl,_,hp⟩ := primeValue hq hq3 hf
  have hex : ∃ k : ℕ, 1 ≤ k ∧ a < P k := ⟨j+1,by omega,by omega⟩
  let k := Nat.find hex
  have hs : 1 ≤ k ∧ a < P k := Nat.find_spec hex
  have hrec : IsRecP k := by
    refine ⟨hs.1,fun i hi hik => ?_⟩
    exact (le_of_not_gt fun h => Nat.find_min hex hik ⟨hi,h⟩).trans_lt hs.2
  refine ⟨k,hrec,?_⟩
  obtain ⟨i,hi⟩ : ∃ i : ℕ, k = i+1 := ⟨k-1, by omega⟩
  rw [hi] at hs ⊢
  by_cases he : i = 0
  · subst i
    have := initial.1
    change 1 ≤ 1 ∧ a < P 1 at hs
    omega
  have := (compare (show 0 < i by omega)).2.1
  have := Nat.totient_le (2*i+1)
  omega


lemma early : IsRecP 1 ∧ ¬ IsRecP 2 ∧ IsRecOrd 0 ∧ IsRecOrd 1 := by
  obtain ⟨hp,h0,h3,hp2⟩ := initial
  refine ⟨⟨le_rfl,fun j hj h => by omega⟩, ?_,fun j hj => by omega,?_⟩
  · intro h
    have := h.2 1 le_rfl (by decide)
    omega
  · intro j hj
    have : j = 0 := by omega
    subst j
    change orderOf (2 : ZMod 1) < orderOf (2 : ZMod 3)
    omega

lemma indexRec (h1 : H1) {n : ℕ} (hn : 2 ≤ n) :
    ∃ i : ℕ, 2 ≤ i ∧ Nat.nth IsRecP (n-1) = i+1 ∧ a n = 2*i+1 ∧ IsRecOrd i := by
  have inf := recordsInfinite h1
  have h := Nat.nth_mem_of_infinite inf (n-1)
  have h0 := (Nat.nth_mem_of_infinite inf 0).1
  have hlt := Nat.nth_strictMono inf (show 0 < n-1 by omega)
  have hn2 : Nat.nth IsRecP (n-1) ≠ 2 := by
    intro he
    rw [he] at h
    exact early.2.1 h
  let i := Nat.nth IsRecP (n-1) - 1
  have hi : 2 ≤ i := by unfold i; omega
  have he : Nat.nth IsRecP (n-1) = i+1 := by unfold i; omega
  rw [he] at h
  exact ⟨i,hi,he,by unfold a; omega,(recEquiv h1 hi).mp h⟩

lemma shift (h1 : H1) {n : ℕ} (hn : 1 < n) : a n = b (n+1) := by
  classical
  have hc : ∀ i : ℕ, 2 ≤ i → Nat.count IsRecOrd i = Nat.count IsRecP (i+1) + 1 := by
    intro i hi
    induction i,hi using Nat.le_induction with
    | base =>
      have h0 : ¬ IsRecP 0 := by intro h; have := h.1; omega
      obtain ⟨h1,h2,h3,h4⟩ := early
      norm_num [Nat.count_succ, show 2 = 1+1 from rfl,h0,h1,h2,h3,h4]
    | succ i hi ih =>
      rw [Nat.count_succ, Nat.count_succ IsRecP (i+1), ih]
      simp only [recEquiv h1 hi]
      omega
  obtain ⟨i,hi,he,ha,hr⟩ := indexRec h1 hn
  have hnth := Nat.count_nth_of_infinite (recordsInfinite h1) (n-1)
  rw [he] at hnth
  have ho := Nat.nth_count hr
  rw [hc i hi,hnth, Nat.sub_add_cancel (by omega)] at ho
  rw [ha,b,Nat.add_sub_cancel,ho]

lemma primeRecord (h1 : H1) (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    (∃ n : ℕ, 1 ≤ n ∧ a n = p) ↔ orderOf (2 : ZMod p) = p-1 := by
  classical
  constructor
  · rintro ⟨n,_,he⟩
    have hr := Nat.nth_mem_of_infinite (recordsInfinite h1) (n-1)
    unfold a at he
    obtain ⟨i,hi,hi2⟩ : ∃ i : ℕ, Nat.nth IsRecP (n-1) = i+1 ∧ 2 ≤ i :=
      ⟨Nat.nth IsRecP (n-1)-1, by omega, by omega⟩
    rw [hi] at hr
    have heq : p = 2*i+1 := by omega
    have hfull := recFull h1 (by omega : 0 < i) ((recEquiv h1 hi2).mp hr)
    rw [← heq] at hfull
    exact hfull.trans (Nat.totient_prime hp)
  · intro hf
    obtain ⟨i,_,rfl,he,_⟩ := primeValue hp (by omega) hf
    have hr : IsRecOrd i := by
      intro j hj
      by_cases hz : j = 0
      · subst j
        have h0 : orderOf (2 : ZMod (2*0+1)) = 1 := initial.2.1
        omega
      have := (compare (show 0 < j by omega)).1
      have := Nat.totient_le (2*j+1)
      omega
    have hP := (recEquiv h1 (by omega : 2 ≤ i)).mpr hr
    refine ⟨Nat.count IsRecP (i+1)+1,by omega,?_⟩
    rw [a,Nat.add_sub_cancel,Nat.nth_count hP]
    omega


lemma shape (h1 : H1) (h2 : H2) {N : ℕ}
    (h3 : ∀ p : ℕ, p.Prime → N ≤ p →
      orderOf (2 : ZMod (p^2)) = (p^2).totient →
      ∃ q : ℕ, q.Prime ∧ orderOf (2 : ZMod q) = q-1 ∧ (p^2).totient < q ∧ q < p^2)
    {n : ℕ} (hn : 2 ≤ n) :
    (a n).Prime ∨ ∃ p : ℕ, p.Prime ∧ a n = p^2 ∧ p < N := by
  obtain ⟨i,hi,_,ha,hr⟩ := indexRec h1 hn
  have hf := recFull h1 (by omega) hr
  have block (d : ℕ) (he : 2*i+1 = d) :
      ¬ ∃ q : ℕ, q.Prime ∧ orderOf (2 : ZMod q) = q-1 ∧ d.totient < q ∧ q < d := by
    subst d
    rintro ⟨q,hq,hf',hu,hl⟩
    have h := hr 1 (by omega)
    have h3' : orderOf (2 : ZMod (2*1+1)) = 2 := initial.2.2.1
    have := prior hq (by omega) hf' hl hr
    omega
  obtain ⟨p,k,hp,ho,he⟩ := fullPower (by omega) ⟨i,rfl⟩ hf
  rw [he] at hf ha
  by_cases hk : 3 ≤ k
  · exact (block _ he (h2 p k hp ho hk hf)).elim
  interval_cases k
  · rw [pow_zero] at he
    omega
  · left
    rwa [ha,pow_one]
  · exact Or.inr ⟨p,hp,ha,lt_of_not_ge fun h => block _ he (h3 p hp h hf)⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a179383.main := by
  classical
  intro h1 h2 h3
  obtain ⟨N,hN⟩ := h3
  refine ⟨?_,?_,primeRecord h1,1,fun n hn => shift h1 hn⟩
  · intro n hn
    rcases shape h1 h2 hN hn with hp | ⟨p,hp,he,_⟩
    · exact Or.inl hp
    · exact Or.inr ⟨p,hp,he⟩
  · apply (Set.finite_Iic (N^2+2)).subset
    rintro n ⟨hn,hs⟩
    change n ≤ N^2 + 2
    by_cases h : 2 ≤ n
    · rcases shape h1 h2 hN h with hp | ⟨p,_,he,hl⟩
      · exact ((Nat.prime_iff.mp hp).not_isSquare hs).elim
      · have hk : n-1 ≤ Nat.nth IsRecP (n-1) :=
          Nat.le_nth fun hf => ((recordsInfinite h1) hf).elim
        have := Nat.pow_le_pow_left hl.le 2
        unfold a at he
        omega
    · omega

end OMA.R_oeis_a179383_R1
