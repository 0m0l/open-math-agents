import OMAStatements.S_mo_403924

namespace Necklace403
open OMA.S_mo_403924 Finset Function
open scoped Classical

/-! For an allowed cut, the status of the boundary pair determines
which side of the nonzero differential this basis vector belongs to. -/

variable {I : Type} {A : Rules I} {w : ℕ → I} {n k l : ℕ}

lemma spread (h : Cut A w n k) (g : Cut A w n l) : l ≤ k+1 := by
  by_contra! hi
  have hu := h.2.2 k le_rfl (hi.trans_le g.1)
  simp [dual,g.2.1 k hi] at hu

lemma cutPair (h : Cut A w n k) (g : Cut A w n (k+1)) :
    ∃ b, ∀ j, Cut A w n j ↔ j = b ∨ j = b+1 := by
  refine ⟨k,fun j => ⟨fun hj => ?_,?_⟩⟩
  · have := spread h hj
    have := spread hj g
    omega
  · rintro (rfl|rfl)
    · exact h
    · exact g

theorem exactCuts (I : Type) (A : Rules I) (w : ℕ → I) (n : ℕ) (hn : 0 < n) :
    (∀ k, ¬ Cut A w n k) ∨ (∃ b, ∀ k, Cut A w n k ↔ k = b ∨ k = b+1) := by
  by_cases H : ∃ k, Cut A w n k
  · right
    obtain ⟨k,h⟩ := H
    have hk := h.1
    by_cases f : ∀ i, i+1 = k → i+1 < n → A (w i) (w (i+1)) = false
    · cases k with
      | zero =>
        exact cutPair h ⟨hn,fun i hi => by omega,fun i _ hi => h.2.2 i (Nat.zero_le i) hi⟩
      | succ k =>
        refine cutPair (k := k) ⟨by omega,fun i hi => h.2.1 i (by omega),?_⟩ h
        intro i hki hi
        rcases hki.eq_or_lt with he|he
        · simp [dual,f i (by omega) hi]
        · exact h.2.2 i he hi
    · push Not at f
      obtain ⟨i,rfl,hi,ha⟩ := f
      refine cutPair h ⟨hi,?_,fun j hj => h.2.2 j (by omega)⟩
      intro j hj
      by_cases e : j = i
      · simpa [e] using ha
      · exact h.2.1 j (by omega)
  · exact Or.inl (not_exists.mp H)

open MvPolynomial

lemma adams (a b : ℕ) (f : CharRing I) : ψ a (ψ b f) = ψ (a*b) f := by
  induction f using MvPolynomial.induction_on with
  | C z => simp [ψ]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,map_mul,map_mul,hf]
    simp only [ψ,aeval_X,map_pow,pow_mul]

lemma liftFrob (p : ℕ) (hp : p.Prime) (f : CharRing I) :
    reduce p (ψ p f) = (reduce p f)^p := by
  let : Fact p.Prime := ⟨hp⟩
  induction f using MvPolynomial.induction_on with
  | C z =>
    simp only [ψ,reduce,aeval_C,map_C]
    rw [← map_pow,ZMod.pow_card]
    exact MvPolynomial.map_C _ _
  | add f g hf hg => simp only [map_add,hf,hg,add_pow_char]
  | mul_X f i hf =>
    rw [map_mul,map_mul,map_mul,hf,mul_pow]
    simp only [ψ,aeval_X,map_pow]

end Necklace403


namespace Necklace403
open OMA.S_mo_403924 Finset

/-! The difference of transfer matrices has rank at most one.
Resolvent identities can thus be proved directly over the integral
polynomial ring without logarithms or denominators. -/

variable {I : Type} [Fintype I] [DecidableEq I] (A : Rules I)

omit [Fintype I] [DecidableEq I] in
lemma diff : (links A) - (-links (dual A)) = (freeLink I) := by
  apply Matrix.ext
  intro i j
  cases h : A i j <;> simp [freeLink,links,dual,h]

omit [DecidableEq I] in
lemma rankOne (W : Matrix I I (CharRing I)) :
    Matrix.trace ((freeLink I) * W) • (freeLink I) = (freeLink I) * W * (freeLink I) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.trace,Matrix.diag_apply,
    Matrix.mul_apply,freeLink,Matrix.of_apply,sum_mul]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

lemma inner (n : ℕ) :
    ∑ k ∈ range (n+1), hilb A (n-k) • ((freeLink I) * (-links (dual A)) ^ k) = (freeLink I) * (links A) ^ n := by
  induction n with
  | zero => simp [hilb]
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,pow_zero,mul_one]
    have h : ∑ k ∈ range (n+1), hilb A (n-k) • ((freeLink I) * (-links (dual A)) ^ (k+1)) = (freeLink I) * (links A) ^ n * (-links (dual A)) := by
      rw [← ih,Finset.sum_mul]
      apply sum_congr rfl
      intro k _
      rw [pow_succ,← mul_assoc,smul_mul_assoc]
    rw [h,hilb,rankOne,← mul_add]
    have ht : (-links (dual A)) + (freeLink I) = (links A) := by rw [← diff A,add_sub_cancel]
    rw [ht,pow_succ,mul_assoc]

noncomputable def weighted (n : ℕ) :=
  ∑ k ∈ range (n+1), hilb A (n-k) • ((links A) ^ (k+1) - (-links (dual A)) ^ (k+1))

lemma weighted_succ (n : ℕ) :
    weighted A (n+1) = (links A) * weighted A n + (freeLink I) * (links A) ^ (n+1) := by
  rw [← inner A (n+1)]
  unfold weighted
  rw [sum_range_succ',sum_range_succ' (fun k => hilb A (n+1-k) • ((freeLink I) * (-links (dual A))^k)),mul_sum]
  simp only [Nat.succ_sub_succ_eq_sub,Nat.zero_add,pow_one,pow_zero,mul_one,diff]
  rw [← add_assoc,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [mul_smul_comm,← smul_add]
  congr 1
  rw [← diff A, sub_mul, mul_sub, pow_succ' (links A) (k+1), pow_succ' (-links (dual A)) (k+1)]
  abel

lemma weightedTrace (n r : ℕ) :
    Matrix.trace ((links A)^r * weighted A n) =
      ((n+1 : ℕ) : CharRing I) * hilb A (n+r+1) := by
  induction n generalizing r with
  | zero =>
    have h : weighted A 0 = (freeLink I) := by simp [weighted,hilb,← diff A]
    rw [h, Matrix.trace_mul_comm]
    simp [hilb]
  | succ n ih =>
    rw [weighted_succ,mul_add,← mul_assoc,← pow_succ,Matrix.trace_add,ih,
      Matrix.trace_mul_comm ((links A)^r), mul_assoc, ← pow_add]
    rw [show n + (r+1) = n+1+r by omega,hilb]
    push_cast
    ring

theorem logarithmic (n : ℕ) :
    ((n+1 : ℕ) : CharRing I) * hilb A (n+1) =
      ∑ k ∈ range (n+1), (Matrix.trace ((links A) ^ (k+1)) -
        (-1)^(k+1) * Matrix.trace (links (dual A) ^ (k+1))) * hilb A (n-k) := by
  have h := weightedTrace A n 0
  rw [pow_zero,one_mul,Nat.add_zero,weighted,Matrix.trace_sum] at h
  rw [← h]
  apply sum_congr rfl
  intro k _
  rw [Matrix.trace_smul,smul_eq_mul,mul_comm,Matrix.trace_sub]
  congr 2
  rw [show (-links (dual A)) = (-1 : CharRing I) • links (dual A) by simp, smul_pow,Matrix.trace_smul,smul_eq_mul]

end Necklace403


namespace Necklace403
open OMA.S_mo_403924 Finset Function
open scoped Classical

variable {I : Type} {n : ℕ}

def endAt (j : I) (f : Fin n → I) (k : ℕ) :=
  if hk : k < n then f ⟨k,hk⟩ else j

def prepend (i : I) (f : Fin n → I) : Fin (n+1) → I :=
  Fin.consEquiv (fun _ : Fin (n+1) => I) (i,f)

@[simp] lemma head_end (i j : I) (f : Fin n → I) :
    endAt j (prepend i f) 0 = i := by simp [endAt,prepend]

@[simp] lemma tail_end (i j : I) (f : Fin n → I) (k : ℕ) :
    endAt j (prepend i f) (k+1) = endAt j f k := by
  by_cases h : k < n
  · rw [endAt,endAt,dif_pos h,dif_pos (Nat.succ_lt_succ h)]
    change prepend i f (Fin.succ ⟨k,h⟩) = _
    simp only [prepend,Fin.consEquiv_apply,Fin.cons_succ]
  · simp [endAt,h]

lemma wt_head (A : Rules I) (i j : I) (f : Fin n → I) :
    wt A (n+1) (endAt j (prepend i f)) =
      links A i (endAt j f 0) * wt A n (endAt j f) := by
  unfold wt
  rw [prod_range_succ',mul_comm]
  simp only [head_end,tail_end]

lemma wt_repeat (A : Rules I) (i : I) (f : Fin n → I) :
    wt A (n+1) (repeatWord (Nat.succ_pos n) (prepend i f)) =
      links A i (endAt i f 0) * wt A n (endAt i f) := by
  rw [← wt_head]
  have h : ∀ k ≤ n+1, repeatWord (Nat.succ_pos n) (prepend i f) k =
      endAt i (prepend i f) k := by
    intro k hk
    rcases hk.eq_or_lt with h|h
    · subst k
      simp [repeatWord,endAt,prepend]
    · simp only [repeatWord,endAt,dif_pos h,Nat.mod_eq_of_lt h]
  unfold wt
  apply prod_congr rfl
  intro k hk
  rw [h k (mem_range.mp hk).le,h (k+1) (mem_range.mp hk)]

lemma repeat_inj (hn : 0 < n) :
    Injective (@repeatWord I n hn) := by
  intro f g h
  funext k
  simpa [repeatWord,Nat.mod_eq_of_lt k.isLt] using congrFun h k.val

variable [Fintype I]

lemma prepend_sum (f : (Fin (n+1) → I) → CharRing I) :
    ∑ w, f w = ∑ i, ∑ v : Fin n → I, f (prepend i v) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => I)).sum_comp f,Fintype.sum_prod_type]
  rfl

variable [DecidableEq I]

lemma matrix_walk (A : Rules I) (i j : I) (n : ℕ) :
    (links A ^ (n+1)) i j = ∑ f : Fin n → I,
      links A i (endAt j f 0) * wt A n (endAt j f) := by
  induction n generalizing i with
  | zero => simp [endAt,wt]
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply,prepend_sum]
    apply sum_congr rfl
    intro a _
    rw [ih,Finset.mul_sum]
    apply sum_congr rfl
    intro w _
    rw [head_end,wt_head]

lemma trace_walk (A : Rules I) (n : ℕ) (hn : 0 < n) :
    Matrix.trace (links A ^ n) = ∑ w ∈ words I n, wt A n w := by
  obtain _|n := n
  · omega
  rw [words,dif_pos hn,Finset.sum_image (repeat_inj hn).injOn, prepend_sum]
  simp only [Matrix.trace,Matrix.diag_apply,matrix_walk,wt_repeat]

end Necklace403


namespace Necklace403
open OMA.S_mo_403924 Finset Function
open scoped Classical

variable {I : Type} {w v : ℕ → I} {n m : ℕ}

lemma shifted (w : ℕ → I) (k t : ℕ) : shift^[t] w k = w (k+t) := by
  induction t generalizing k with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply']
    change shift^[t] w (k+1) = _
    rw [ih,show k+1+t = k+(t+1) by omega]

lemma isperiod (hn : 0 < n) [Fintype I] :
    w ∈ words I n ↔ IsPeriodicPt shift n w := by
  rw [words,dif_pos hn,mem_image]
  constructor
  · rintro ⟨f,_,rfl⟩
    change shift^[n] _ = _
    funext k
    simp [shifted,repeatWord]
  · intro h
    refine ⟨fun i => w i.val,mem_univ _,?_⟩
    funext k
    simpa [shifted,repeatWord] using congrFun (h.iterate_mod_apply k) 0

lemma member (w : ℕ → I) : reprWord w ∈ orbit w :=
  Classical.choose_spec (show (orbit w).Nonempty from ⟨w,0,rfl⟩)

lemma suborbit (h : v ∈ orbit w) : orbit v ⊆ orbit w := by
  obtain ⟨t,rfl⟩ := h
  rintro _ ⟨s,rfl⟩
  exact ⟨s+t,iterate_add_apply _ _ _ _⟩

lemma reverseOrbit (h : IsPeriodicPt shift n w) (hn : 0 < n)
    (e : v ∈ orbit w) : w ∈ orbit v := by
  obtain ⟨t,rfl⟩ := e
  refine ⟨n - (t % n),?_⟩
  change shift^[n-t%n] (shift^[t] w) = w
  rw [← h.iterate_mod_apply t,← iterate_add_apply,Nat.sub_add_cancel (Nat.mod_lt t hn).le]
  exact h

lemma sameRepr (h : IsPeriodicPt shift n w) (hn : 0 < n) (e : v ∈ orbit w) :
    reprWord v = reprWord w := by
  have hr := Set.Subset.antisymm (suborbit e) (suborbit (reverseOrbit h hn e))
  unfold reprWord
  congr 1

lemma primitiveShift (h : minimalPeriod shift w = n) (hn : 0 < n) (e : v ∈ orbit w) :
    minimalPeriod shift v = n := by
  obtain ⟨t,rfl⟩ := e
  rw [minimalPeriod_apply_iterate (minimalPeriod_pos_iff_mem_periodicPts.mp (h ▸ hn)),h]

lemma wt_rot (A : Rules I) (h : IsPeriodicPt shift n w) (hn : 0 < n) (t : ℕ) :
    wt A n (shift^[t] w) = wt A n w := by
  have one : ∀ v, IsPeriodicPt shift n v → wt A n (shift v) = wt A n v := by
    intro v hv
    cases n with
    | zero => omega
    | succ n =>
      have e (i : ℕ) : v (i+(n+1)) = v i := by
        rw [← shifted v i (n+1)]
        exact congrFun hv i
      have h0 := e 0
      have h1 := e 1
      rw [Nat.zero_add] at h0
      rw [Nat.add_comm 1] at h1
      unfold wt
      rw [prod_range_succ,prod_range_succ']
      simp only [shift,h0,h1]
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply',one _ (h.apply_iterate t),ih]

lemma wt_pow (A : Rules I) (h : IsPeriodicPt shift n w) (r : ℕ) :
    wt A (n*r) w = wt A n w ^ r := by
  induction r with
  | zero => simp [wt]
  | succ r ih =>
    rw [Nat.mul_succ, Nat.add_comm (n*r),pow_succ',← ih]
    unfold wt
    rw [prod_range_add]
    congr 1
    apply prod_congr rfl
    intro i _
    rw [Nat.add_comm n i,Nat.add_right_comm i n 1,
      ← shifted w i n,← shifted w (i+1) n]
    rw [show shift^[n] w = w from h]

lemma wt_adams (A : Rules I) (hr : 0 < m) : ψ m (wt A n w) = wt A n w ^ m := by
  unfold wt
  rw [map_prod,← prod_pow]
  apply prod_congr rfl
  intro i _
  cases e : A (w i) (w (i+1)) <;> simp [links,e,ψ,hr.ne']

end Necklace403


namespace Necklace403
open OMA.S_mo_403924 Finset Function
open scoped Classical

variable {I : Type} [Fintype I] (A : Rules I) {n d : ℕ}

noncomputable def primitive (I : Type) [Fintype I] (n : ℕ) :=
  (words I n).filter fun w => minimalPeriod shift w = n

noncomputable def reps (I : Type) [Fintype I] (n : ℕ) :=
  (words I n).filter fun w => minimalPeriod shift w = n ∧ reprWord w = w

lemma primitive_iff (hn : 0 < n) (w : ℕ → I) :
    w ∈ primitive I n ↔ minimalPeriod shift w = n := by
  simp only [primitive,mem_filter,isperiod hn,isPeriodicPt_iff_minimalPeriod_dvd]
  exact ⟨And.right,fun h => ⟨h ▸ dvd_refl _,h⟩⟩

lemma rep_iff (hn : 0 < n) (w : ℕ → I) :
    w ∈ reps I n ↔ minimalPeriod shift w = n ∧ reprWord w = w := by
  simp only [reps,mem_filter,isperiod hn,isPeriodicPt_iff_minimalPeriod_dvd]
  exact ⟨And.right,fun h => ⟨h.1 ▸ dvd_refl _,h⟩⟩

lemma to_rep (hn : 0 < n) (w : ℕ → I) (hw : w ∈ primitive I n) :
    reprWord w ∈ reps I n := by
  have hm := (primitive_iff hn _).mp hw
  have hp := (isperiod hn).mp (mem_filter.mp hw).1
  exact (rep_iff hn _).mpr ⟨primitiveShift hm hn (member _),sameRepr hp hn (member _)⟩

lemma oneRep (hn : 0 < n) (w : ℕ → I) (hw : w ∈ reps I n) :
    ∑ v ∈ primitive I n with reprWord v = w, wt A n v =
      (n : CharRing I) * wt A n w := by
  obtain ⟨hm,hr⟩ := (rep_iff hn w).mp hw
  have hp := (isperiod hn).mp (mem_filter.mp hw).1
  have h : (n : CharRing I) * wt A n w = ∑ _i ∈ range n, wt A n w := by simp
  rw [h]
  symm
  apply sum_bij (fun t _ => shift^[t] w)
  · intro t _
    have ho : shift^[t] w ∈ orbit w := ⟨t,rfl⟩
    exact mem_filter.mpr ⟨(primitive_iff hn _).mpr (primitiveShift hm hn ho),
      (sameRepr hp hn ho).trans hr⟩
  · intro t ht s hs he
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod
      (show t < minimalPeriod shift w from hm ▸ (mem_range.mp ht))
      (show s < minimalPeriod shift w from hm ▸ (mem_range.mp hs))).mp he
  · intro v hv
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    have hq := (isperiod hn).mp (mem_filter.mp hv).1
    have ho : w ∈ orbit v := he ▸ (member v)
    obtain ⟨t,ht⟩ := reverseOrbit hq hn ho
    exact ⟨t%n,mem_range.mpr (Nat.mod_lt t hn),(hp.iterate_mod_apply t).trans ht⟩
  · exact fun t _ => (wt_rot A hp hn t).symm

lemma countMarked (hn : 0 < n) :
    ∑ w ∈ primitive I n, wt A n w = (n : CharRing I) * necklaces A n := by
  rw [← sum_fiberwise_of_maps_to (to_rep hn),necklaces,Finset.mul_sum]
  exact sum_congr rfl (oneRep A hn)

lemma ordered (hn : 0 < n) (hd : d ∈ n.divisors) :
    ∑ w ∈ words I n with minimalPeriod shift w = d, wt A n w =
      (d : CharRing I) * ψ (n/d) (necklaces A d) := by
  have hdv := (Nat.mem_divisors.mp hd).1
  have hd0 := Nat.pos_of_dvd_of_pos hdv hn
  have hq := Nat.div_pos (Nat.le_of_dvd hn hdv) hd0
  have hset : ((words I n).filter fun w => minimalPeriod shift w = d) = primitive I d := by
    ext w
    rw [mem_filter,primitive_iff hd0,isperiod hn,isPeriodicPt_iff_minimalPeriod_dvd]
    exact ⟨And.right,fun e => ⟨e ▸ hdv,e⟩⟩
  rw [hset,← map_natCast (ψ (n/d)) d,← map_mul,← countMarked A hd0,map_sum]
  apply sum_congr rfl
  intro w hw
  rw [wt_adams A hq,← wt_pow A ((isperiod hd0).mp (mem_filter.mp hw).1),Nat.mul_div_cancel' hdv]

theorem splitTrace [DecidableEq I] (hn : 0 < n) :
    Matrix.trace (links A ^ n) = ∑ d ∈ n.divisors, (d : CharRing I) *
      ψ (n/d) (necklaces A d) := by
  have h : ∀ w ∈ words I n, minimalPeriod shift w ∈ n.divisors := by
    intro w hw
    exact Nat.mem_divisors.mpr ⟨((isperiod hn).mp hw).minimalPeriod_dvd,hn.ne'⟩
  rw [trace_walk A n hn,← sum_fiberwise_of_maps_to h]
  exact sum_congr rfl (fun _ => ordered A hn)

end Necklace403


namespace Necklace403
open OMA.S_mo_403924 Finset Function

/-! In even total degree a dual primitive of odd length must switch
sign. Its doubled contribution at the doubled length accounts for the
difference. This is where the second Adams operation enters. -/

variable {I : Type} [Fintype I] (A : Rules I) {n d : ℕ}

lemma quot_even (hd : d ∣ n) (ho : d % 2 = 1) (he : n % 2 = 0) :
    (n/d) % 2 = 0 := by
  simpa [Nat.mul_mod,ho] using (show d * (n/d) % 2 = 0 by
    rw [Nat.mul_div_cancel' hd,he])

lemma dbl (hd : d ∣ n) (ho : d % 2 = 1) (he : n % 2 = 0) : 2*d ∣ n := by
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero (quot_even hd ho he)
  refine ⟨k,?_⟩
  calc
    n = d * (n/d) := (Nat.mul_div_cancel' hd).symm
    _ = 2*d*k := by rw [hk]; ring

lemma halfDiv (hd : d ∣ n) (ho : d % 2 = 1) (he : n % 2 = 0) :
    n / (2*d) * 2 = n / d := by
  rw [Nat.mul_comm 2,← Nat.div_div_eq_div_mul,
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (quot_even hd ho he))]

lemma correction (n : ℕ) :
    (∑ d ∈ n.divisors, (d : CharRing I) * ψ (n/d)
      (if d%4 = 2 then ψ 2 (necklaces A (d/2)) else 0)) =
    ∑ d ∈ n.divisors, if d%2 = 1 ∧ n%2 = 0 then
      2 * (d : CharRing I) * ψ (n/d) (necklaces A d) else 0 := by
  have shiftIf (k : ℕ) (p : Prop) [Decidable p] (x : CharRing I) :
      ψ k (if p then x else 0) = if p then ψ k x else 0 := by
    by_cases h : p <;> simp [h]
  simp only [shiftIf,mul_ite,mul_zero,← sum_filter]
  symm
  apply sum_bij (fun d _ => 2*d)
  · intro d hd
    obtain ⟨h,ho,he⟩ := mem_filter.mp hd
    obtain ⟨hv,hn⟩ := Nat.mem_divisors.mp h
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dbl hv ho he,hn⟩,by omega⟩
  · intro d hd e he h
    omega
  · intro d hd
    obtain ⟨h,ho⟩ := mem_filter.mp hd
    obtain ⟨hv,hn⟩ := Nat.mem_divisors.mp h
    have ht : 2 ∣ n := dvd_trans (show 2 ∣ d by omega) hv
    have hq : d/2 ∣ n := dvd_trans (show d/2 ∣ d from ⟨2,by omega⟩) hv
    exact ⟨d/2,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hq,hn⟩,by omega⟩,by omega⟩
  · intro d hd
    obtain ⟨h,ho,he⟩ := mem_filter.mp hd
    rw [adams, halfDiv (Nat.mem_divisors.mp h).1 ho he,show 2*d/2=d by omega]
    push_cast
    rfl

lemma sign (I : Type) (d : ℕ) :
    (-1 : CharRing I)^d = if d%2 = 0 then 1 else -1 := by
  rcases Nat.even_or_odd d with h|h
  · rw [if_pos (Nat.even_iff.mp h),h.neg_one_pow]
  · rw [if_neg (mt Nat.even_iff.mpr (Nat.not_even_iff_odd.mpr h)),h.neg_one_pow]

omit [Fintype I] in
lemma signSwitch (hd : d ∣ n) (x y : CharRing I) :
    (d : CharRing I) * ψ (n/d) (x - (-1)^d * y) -
      (if d%2 = 1 ∧ n%2 = 0 then 2 * (d : CharRing I) * ψ (n/d) y else 0) =
    (d : CharRing I) * ψ (n/d) (x - (-1)^n * y) := by
  rw [sign,sign]
  by_cases h : d%2 = 0
  · have hd' := Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hd)
    simp [h,hd']
  · have ho : d%2 = 1 := by omega
    by_cases he : n%2 = 0
    · simp [ho,he]
      ring
    · simp [ho,he]

theorem ghost_eq (n : ℕ) :
    ghost A n = ∑ d ∈ n.divisors, (d : CharRing I) *
      ψ (n/d) (necklaces A d - (-1)^n * necklaces (dual A) d) := by
  unfold ghost logCoeff
  simp_rw [map_sub, mul_sub]
  rw [sum_sub_distrib]
  simp_rw [← mul_sub,← map_sub]
  rw [correction,← sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  exact signSwitch (Nat.mem_divisors.mp hd).1 _ _

end Necklace403


open Necklace403 OMA.S_mo_403924 Finset

theorem OMA.solution : type_of% @OMA.S_mo_403924.main := by
  refine ⟨exactCuts,fun I x => ⟨fun a b => adams a b x,
    fun p hp => liftFrob p hp x⟩,?_⟩
  intro I _ _ A n
  refine ⟨ghost_eq A _,?_⟩
  rw [logarithmic]
  apply sum_congr rfl
  intro k _
  rw [ghost_eq,splitTrace A (Nat.succ_pos k),splitTrace (dual A) (Nat.succ_pos k),
    Finset.mul_sum,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro d _
  simp only [map_sub,map_mul,map_pow,map_neg,map_one]
  ring
