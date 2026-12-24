import OMAStatements.S_mo_403290
import Mathlib

-- Problem: mo-403290
-- Upstream: https://mathoverflow.net/questions/403290
-- Credit: @pankajarm
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_403290 Function Finset ArithmeticFunction
namespace OMA.Aux_mo_403290

lemma orbits {X : Type} [DecidableEq X] (f : X → X) (h : ℕ) (hp : 0 < h)
    (s : Finset X) (hs : ∀ x ∈ s, minimalPeriod f x = h)
    (hc : ∀ x ∈ s, ∀ i : ℕ, f^[i] x ∈ s) : h ∣ s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | ⟨x,hx⟩
    · simp [he]
    let t := (range h).image fun i => f^[i] x
    have ht : t ⊆ s := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact hc x hx i
    have ct : t.card = h := by
      rw [show t = _ from rfl, card_image_of_injOn, card_range]
      intro i hi j hj hij
      apply iterate_injOn_Iio_minimalPeriod (f := f) (x := x) _ _ hij
      · change i < minimalPeriod f x
        rw [hs x hx]
        exact mem_range.mp hi
      · change j < minimalPeriod f x
        rw [hs x hx]
        exact mem_range.mp hj
    have back : ∀ y ∈ s, ∀ i : ℕ, f^[i] y ∈ t → y ∈ t := by
      intro y hy i hi
      obtain ⟨j,_,hj⟩ := mem_image.mp hi
      let a := i*h-i
      have ha : f^[a] (f^[i] y) = y := by
        rw [← iterate_add_apply, show a+i = i*h from Nat.sub_add_cancel (by nlinarith)]
        exact isPeriodicPt_iff_minimalPeriod_dvd.mpr (by rw [hs y hy]; exact dvd_mul_left _ _)
      refine mem_image.mpr ⟨(a+j)%h, mem_range.mpr (Nat.mod_lt _ hp), ?_⟩
      rw [← hs x hx, iterate_mod_minimalPeriod_eq, iterate_add_apply, hj, ha]
    have sub : s \ t ⊂ s := by
      refine ⟨sdiff_subset, fun e => ?_⟩
      exact (mem_sdiff.mp (e hx)).2 (mem_image.mpr ⟨0,mem_range.mpr hp,rfl⟩)
    have hd := ih _ sub (fun y hy => hs y (mem_sdiff.mp hy).1) (by
      intro y hy i
      obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
      exact mem_sdiff.mpr ⟨hc y hy i, fun e => hn (back y hy i e)⟩)
    rw [← card_sdiff_add_card_eq_card ht, ct]
    exact dvd_add hd dvd_rfl

variable (M : ℕ) [NeZero M] (α : ℤ)
lemma fixed (k : ℕ) : (coxeterFixedSet M α k).card = Nat.gcd (α ^ k - 1).natAbs M := by
  classical
  let z := α ^ k - 1
  let K := (nsmulAddMonoidHom (α := ZMod M) z.natAbs).ker
  have e : coxeterFixedSet M α k = (K : Set (ZMod M)).toFinset := by
    ext x
    simp only [coxeterFixedSet, mem_filter, mem_univ, true_and, Set.mem_toFinset,
      SetLike.mem_coe, K, AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, nsmul_eq_mul]
    rw [← Int.cast_pow, ← Int.cast_one (R := ZMod M), ← Int.cast_sub]
    change (z : ZMod M) * x = 0 ↔ _
    rcases Int.natAbs_eq z with hz | hz <;> conv_lhs => rw [hz]
    all_goals simp
  rw [e, Set.toFinset_card, ← Nat.card_eq_fintype_card]
  change Nat.card ↥K = _
  unfold K
  rw [IsAddCyclic.card_nsmulAddMonoidHom_ker,
    Nat.card_eq_fintype_card, ZMod.card, Nat.gcd_comm]

lemma uniform (h : ℕ) (hp : 1 ≤ h) (he : (α : ZMod M)^h = 1) :
    ((coxeterRegularSet M α h).card : ℤ) =
      ∑ d ∈ h.divisors, moebius d * (Nat.gcd (α ^ (h/d) - 1).natAbs M : ℤ) ∧
    h ∣ (coxeterRegularSet M α h).card := by
  let f : ZMod M → ZMod M := fun x => α * x
  have eq (x : ZMod M) (k : ℕ) :
      ((α : ZMod M)^k - 1)*x = 0 ↔ minimalPeriod f x ∣ k := by
    have it : f^[k] x = (α : ZMod M)^k * x := by
      induction k with
      | zero => simp
      | succ k ih => rw [iterate_succ_apply', ih, pow_succ']; simp [f, mul_assoc]
    rw [← isPeriodicPt_iff_minimalPeriod_dvd, sub_mul, one_mul, sub_eq_zero]
    change _ ↔ f^[k] x = x
    rw [it]
  have dh (x : ZMod M) : minimalPeriod f x ∣ h := (eq x h).mp (by rw [he]; simp)
  let S := fun k => univ.filter fun x => minimalPeriod f x = k
  have er : coxeterRegularSet M α h = S h := by
    ext x
    simp only [coxeterRegularSet, S, mem_filter, mem_univ, true_and, mem_range, ne_eq, eq]
    constructor
    · intro a
      exact le_antisymm (Nat.le_of_dvd hp (dh x)) (le_of_not_gt fun lt =>
        a _ lt (Nat.pos_of_dvd_of_pos (dh x) hp) dvd_rfl)
    · intro a k lt pos dvd
      rw [a] at dvd
      exact lt.not_ge (Nat.le_of_dvd pos dvd)
  rw [er]
  constructor
  · have inv := (sum_eq_iff_sum_mul_moebius_eq (f := fun k => ((S k).card : ℤ))
        (g := fun k => ((coxeterFixedSet M α k).card : ℤ))).mp (by
      intro n hn
      have maps : Set.MapsTo (minimalPeriod f) (coxeterFixedSet M α n : Set (ZMod M)) ↑n.divisors := by
        intro x hx
        exact Nat.mem_divisors.mpr ⟨(eq x n).mp (mem_filter.mp hx).2, hn.ne'⟩
      rw [card_eq_sum_card_fiberwise maps, Nat.cast_sum]
      apply sum_congr rfl
      intro i hi
      have di := (Nat.mem_divisors.mp hi).1
      congr 2
      ext x
      simp only [S, coxeterFixedSet, mem_filter, mem_univ, true_and, eq]
      exact ⟨fun a => ⟨a.symm ▸ di,a⟩, And.right⟩) h hp
    simp only [Int.cast_id] at inv
    rw [Nat.sum_divisorsAntidiagonal (fun d k => (moebius d : ℤ) * ((coxeterFixedSet M α k).card : ℤ))] at inv
    simpa only [fixed] using inv.symm
  · apply orbits f h hp
    · exact fun _ hx => (mem_filter.mp hx).2
    intro x hx i
    have hx' := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _, (minimalPeriod_apply_iterate
      (minimalPeriod_pos_iff_mem_periodicPts.mp (hx'.symm ▸ hp : 0 < minimalPeriod f x)) i).trans hx'⟩

lemma muZero (n : ℕ) (hn : 2 ≤ n) : ∑ d ∈ n.divisors, moebius d = 0 := by
  have inv := (sum_eq_iff_sum_mul_moebius_eq (f := fun i => if i = 1 then (1 : ℤ) else 0)
    (g := fun _ => (1 : ℤ))).mp (by
      intro k hk
      simp [Nat.mem_divisors, hk.ne']) n (by omega)
  simp only [Int.cast_id, mul_one, if_neg (show n ≠ 1 by omega)] at inv
  rw [Nat.sum_divisorsAntidiagonal (fun d _ => moebius d)] at inv
  exact inv

variable {q n k : ℕ}

lemma ppos (hq : 2 ≤ q) (k : ℕ) : 1 ≤ q^k := Nat.one_le_pow _ _ (by omega)

lemma dpow (q k : ℕ) : q-1 ∣ q^k-1 := by
  simpa using Nat.pow_sub_one_dvd_pow_sub_one q (one_dvd k)

lemma zn (hq : 2 ≤ q) (k : ℕ) : ((q : ℤ)^k - 1).natAbs = q^k-1 := by
  rw [← Nat.cast_pow, ← Int.ofNat_one, ← Int.ofNat_sub (ppos hq k), Int.natAbs_natCast]

omit [NeZero M] in
lemma zm (hq : 2 ≤ q) (hd : M ∣ q^n-1) : (((q : ℤ) : ZMod M))^n = 1 := by
  have e := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Nat.cast_sub (ppos hq n), Nat.cast_pow, Nat.cast_one, sub_eq_zero] at e
  simpa using e

lemma plusDvd (hd : k ∣ n) (ho : Odd (n/k)) (q : ℕ) : q^k+1 ∣ q^n+1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have e : (q : ZMod (q^k+1))^k = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl (q^k+1))
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, ← Nat.mul_div_cancel' hd, pow_mul,
    e, ho.neg_pow, one_pow, neg_add_cancel]

lemma normGcd (hq : 2 ≤ q) (hk : k ∣ n) :
    Nat.gcd (q^k-1) ((q^n-1)/(q-1)) =
      (q^k-1)/(q-1) * Nat.gcd (q-1) (n/k) := by
  let a := (q^k-1)/(q-1)
  let b := ∑ i ∈ range (n/k), (q^k)^i
  have ha : a*(q-1) = q^k-1 := Nat.div_mul_cancel (dpow q k)
  have hb : b*(q^k-1) = q^n-1 := by
    rw [← Nat.mul_div_cancel' hk, pow_mul]
    by_cases h : q^k = 1
    · simp [h]
    unfold b
    rw [Nat.geomSum_eq (by have := ppos hq k; omega), Nat.div_mul_cancel (dpow _ _)]
  have he : (q^n-1)/(q-1) = a*b := by
    rw [← hb, ← ha, ← mul_assoc, Nat.mul_div_cancel _ (by omega), mul_comm]
  have hm : b ≡ n/k [MOD q-1] := by
    have hu := (Nat.modEq_iff_dvd' (ppos hq k)).mpr (dpow q k)
    simpa [b] using (Nat.ModEq.sum (s := range (n/k)) (f := fun i => (q^k)^i)
      (g := fun _ => 1) fun i _ => by simpa using (hu.symm.pow i))
  rw [he, ← ha, Nat.gcd_mul_left, Nat.gcd_comm (q-1) b, hm.gcd_eq, Nat.gcd_comm (n/k)]
  rw [Nat.mul_div_cancel _ (by omega)]

lemma parity (hq : 2 ≤ q) (hk : 0 < k) : Nat.gcd (q^k-1) 2 = Nat.gcd (q-1) 2 := by
  have e : q^k ≡ q [MOD 2] := by
    change q^k % 2 = q % 2
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one q with h|h <;> simp [h, hk.ne']
  exact (Nat.ModEq.sub (ppos hq k) (by omega : 1 ≤ q) e (Nat.ModEq.refl 1)).gcd_eq

lemma oddGcd (hq : 2 ≤ q) {d r : ℕ} (ho : Odd d) (he : n = r*d) :
    Nat.gcd (q^(2*r)-1) (q^n+1) = q^r+1 := by
  obtain ⟨j,hj⟩ := ho
  have hn : n = (2*r)*j+r := by rw [he,hj]; ring
  apply Nat.dvd_antisymm
  · let g := Nat.gcd (q^(2*r)-1) (q^n+1)
    have a : 1 ≡ q^(2*r) [MOD g] :=
      (Nat.modEq_iff_dvd' (ppos hq _)).mpr (Nat.gcd_dvd_left _ _)
    have b : q^r+1 ≡ q^n+1 [MOD g] := by
      apply Nat.ModEq.add _ (Nat.ModEq.refl 1)
      rw [hn, pow_add, pow_mul]
      simpa only [one_pow, one_mul] using
        (show 1^j*q^r ≡ (q^(2*r))^j*q^r [MOD g] from (a.pow j).mul (Nat.ModEq.refl _))
    exact Nat.modEq_zero_iff_dvd.mp (b.trans (Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_right _ _)))
  · apply Nat.dvd_gcd
    · refine ⟨q^r-1, ?_⟩
      rw [mul_comm 2, pow_mul, Nat.mul_sub, mul_one]
      rw [add_mul, one_mul, sq]
      omega
    · apply (ZMod.natCast_eq_zero_iff _ _).mp
      have e : (q : ZMod (q^r+1))^r = -1 := by
        apply eq_neg_of_add_eq_zero_left
        simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using
          (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl (q^r+1))
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, he, pow_mul, e,
        (show Odd d from ⟨j,hj⟩).neg_pow, one_pow, neg_add_cancel]

lemma splitOdd {d : ℕ} (hd : d ∣ 2*n) (ho : Odd d) :
    d ∣ n ∧ 2*n/d = 2*(n/d) := by
  have hd' : d ∣ n := (Nat.coprime_two_left.mpr ho).symm.dvd_of_dvd_mul_left hd
  exact ⟨hd', Nat.mul_div_assoc _ hd'⟩

lemma spGcd (hq : 2 ≤ q) (hn : 1 ≤ n) (hk : k ∣ 2*n) :
    Nat.gcd (q^k-1) (q^n+1) =
      if k ∣ n then Nat.gcd (q-1) 2 else q^(k/2)+1 := by
  split
  next h =>
    have e : 1 ≡ q^n [MOD q^k-1] :=
      (Nat.modEq_iff_dvd' (ppos hq _)).mpr (Nat.pow_sub_one_dvd_pow_sub_one q h)
    rw [Nat.gcd_comm, ← (e.add (Nat.ModEq.refl 1)).gcd_eq, Nat.gcd_comm]
    exact parity hq (Nat.pos_of_dvd_of_pos hk (by omega))
  next h =>
    let d := 2*n/k
    have ed : k*d = 2*n := Nat.mul_div_cancel' hk
    have ho : Odd d := by
      apply Nat.not_even_iff_odd.mp
      rintro ⟨i,hi⟩
      rw [hi,mul_add] at ed
      exact h ⟨i,by omega⟩
    obtain ⟨hd,he⟩ := splitOdd (Nat.div_dvd_of_dvd hk) ho
    have ek : k = 2*(n/d) := (Nat.div_div_self hk (by omega)).symm.trans he
    rw [ek, Nat.mul_div_cancel_left _ (by decide)]
    exact oddGcd hq ho (Nat.div_mul_cancel hd).symm

lemma spSum (hq : 2 ≤ q) (hn : 1 ≤ n) :
    (∑ d ∈ (2*n).divisors, moebius d * (Nat.gcd (q^(2*n/d)-1) (q^n+1) : ℤ)) =
    (∑ d ∈ n.divisors.filter (fun d => d%2 = 1), moebius d * ((q^(n/d)+1 : ℕ) : ℤ)) +
    (Nat.gcd (q-1) 2 : ℤ) * ∑ e ∈ n.divisors, moebius (2*e) := by
  rw [← sum_filter_add_sum_filter_not _ (fun d => d%2 = 1), mul_sum]
  congr 1
  · apply sum_congr
    · ext d
      simp only [mem_filter, Nat.mem_divisors]
      exact ⟨fun ⟨⟨hd,_⟩,ho⟩ => ⟨⟨(splitOdd hd (Nat.odd_iff.mpr ho)).1, by omega⟩, ho⟩,
        fun ⟨⟨hd,_⟩,ho⟩ => ⟨⟨dvd_mul_of_dvd_right hd _, by omega⟩,ho⟩⟩
    intro d hd
    obtain ⟨hm,ho⟩ := mem_filter.mp hd
    have dd := (Nat.mem_divisors.mp hm).1
    have odd := Nat.odd_iff.mpr ho
    obtain ⟨dn,e⟩ := splitOdd (dvd_mul_of_dvd_right dd 2) odd
    rw [e, oddGcd hq odd (Nat.div_mul_cancel dn).symm]
  · symm
    refine sum_bij (fun i _ => 2*i) ?_ ?_ ?_ ?_
    · intro i hi
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp hi).1, by omega⟩, by omega⟩
    · intro i _ j _ e
      omega
    · intro d hd
      obtain ⟨hm,ho⟩ := mem_filter.mp hd
      have e : d = 2*(d/2) := by omega
      have dd := (Nat.mem_divisors.mp hm).1
      rw [e] at dd
      exact ⟨d/2, Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) dd, by omega⟩, e.symm⟩
    · intro i hi
      have d := Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hi).1
      rw [Nat.mul_div_mul_left _ _ (by decide), spGcd hq hn (dvd_mul_of_dvd_right d _),
        if_pos d, mul_comm]

lemma normCount (hq : 2 ≤ q) (hn : 1 ≤ n) [NeZero ((q^n-1)/(q-1))] :
    ((coxeterRegularSet ((q^n-1)/(q-1)) (q : ℤ) n).card : ℤ) =
      ∑ d ∈ n.divisors, moebius d * (((q^(n/d)-1)/(q-1)*Nat.gcd (q-1) d : ℕ) : ℤ) := by
  rw [(uniform _ _ _ hn (zm _ hq (Nat.div_dvd_of_dvd (dpow q n)))).1]
  apply sum_congr rfl
  intro d hd
  have dd := (Nat.mem_divisors.mp hd).1
  rw [zn hq, normGcd hq (Nat.div_dvd_of_dvd dd), Nat.div_div_self dd (by omega)]

lemma normTwo (hq : 2 ≤ q) [NeZero ((q^2-1)/(q-1))] :
    (coxeterRegularSet ((q^2-1)/(q-1)) (q : ℤ) 2).card / 2 =
      if q%2 = 0 then q/2 else (q-1)/2 := by
  have e := normCount hq (by decide : 1 ≤ 2)
  rw [Nat.prime_two.divisors, sum_insert (by decide), sum_singleton,
    moebius_apply_one, moebius_apply_prime Nat.prime_two] at e
  have a : (q^2-1)/(q-1) = q+1 := by rw [← Nat.geomSum_eq hq, sum_range_succ]; simp [add_comm]
  norm_num [a, Nat.div_self (show 0 < q-1 by omega)] at e
  rw [Nat.gcd_comm (q-1), Nat.gcd_rec] at e
  split
  next h =>
    rw [show (q-1)%2 = 1 by omega] at e
    norm_num at e
    omega
  next h =>
    rw [show (q-1)%2 = 0 by omega] at e
    norm_num at e
    omega

lemma negAbs (q : ℕ) (ho : Odd k) : ((-(q : ℤ))^k - 1).natAbs = q^k+1 := by
  rw [ho.neg_pow, show -(q : ℤ)^k - 1 = -((q : ℤ)^k + 1) by ring, Int.natAbs_neg,
    ← Nat.cast_pow, ← Int.ofNat_one, ← Nat.cast_add, Int.natAbs_natCast]

lemma minusOne (q n : ℕ) : (q : ZMod (q^n+1))^n = -1 := by
  apply eq_neg_of_add_eq_zero_left
  simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl (q^n+1))

end OMA.Aux_mo_403290

open OMA.Aux_mo_403290

theorem OMA.solution : type_of% @OMA.S_mo_403290.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M _ α h hp he
    exact ⟨fixed M α, uniform M α h hp he⟩
  · intro q n hq hn _
    rw [(uniform _ _ _ (by omega : 1 ≤ n) (zm _ hq (dvd_refl (q^n-1)))).1]
    unfold irredPolyCountNum
    conv_rhs => rw [← sub_zero (∑ d ∈ n.divisors, moebius d * (q : ℤ)^(n/d)), ← muZero n hn]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro d hd
    rw [zn hq, Nat.gcd_eq_left (Nat.pow_sub_one_dvd_pow_sub_one q
      (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1)), Nat.cast_sub (ppos hq _),
      Nat.cast_pow, Nat.cast_one, mul_sub, mul_one]
  · intro q n hq hn
    exact ⟨fun _ hk => normGcd hq hk, normCount hq hn⟩
  · intro q hq _
    exact normTwo hq
  · intro q n _ hn ho _
    have odd := Nat.odd_iff.mpr ho
    have e : ((-(q : ℤ) : ℤ) : ZMod (q^n+1))^n = 1 := by
      rw [Int.cast_neg, Int.cast_natCast, odd.neg_pow, minusOne, neg_neg]
    rw [(uniform _ _ _ (by omega : 1 ≤ n) e).1]
    unfold irredPolyCountNum
    conv_rhs => rw [← add_zero (∑ d ∈ n.divisors, moebius d * (q : ℤ)^(n/d)), ← muZero n (by omega)]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro d hd
    have dd := (Nat.mem_divisors.mp hd).1
    have dk := Nat.div_dvd_of_dvd dd
    have od : Odd (n/(n/d)) := by rw [Nat.div_div_self dd (by omega)]; exact odd.of_dvd_nat dd
    rw [negAbs q (odd.of_dvd_nat dk), Nat.gcd_eq_left (plusDvd dk od q),
      Nat.cast_add, Nat.cast_pow, Nat.cast_one, mul_add, mul_one]
  · intro q n hq hn
    refine ⟨fun _ hk => spGcd hq hn hk, ?_⟩
    intro _
    have e : ((q : ℤ) : ZMod (q^n+1))^(2*n) = 1 := by
      rw [Int.cast_natCast, mul_comm 2, pow_mul, minusOne, neg_one_sq]
    rw [(uniform _ _ _ (by omega : 1 ≤ 2*n) e).1, ← spSum hq hn]
    simp only [zn hq]
