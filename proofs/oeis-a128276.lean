import OMAStatements.S_oeis_a128276

open OMA.S_oeis_a128276

namespace A128276

def splits : List ℕ → List (ℕ × ℕ)
  | [] => [(1, 1)]
  | p :: l => (splits l).flatMap (fun (u, v) => [(p*u, v), (u, p*v)])

lemma splits_sound {l : List ℕ} {u v : ℕ} (h : (u,v) ∈ splits l) :
    u * v = l.prod := by
  induction l generalizing u v with
  | nil =>
    simp [splits] at h
    simp [h.1, h.2]
  | cons p l ih =>
    simp only [splits, List.mem_flatMap] at h
    obtain ⟨⟨a,b⟩, hab, h⟩ := h
    have e := ih hab
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [List.prod_cons, ← e, mul_comm, mul_left_comm]

lemma splits_complete {l : List ℕ} (hp : ∀ p ∈ l, Nat.Prime p)
    {u v : ℕ} (h : u*v = l.prod) : (u,v) ∈ splits l := by
  induction l generalizing u v with
  | nil =>
    have e : u*v = 1 := h
    have eu : u = 1 := by exact Nat.dvd_one.mp ⟨v,e.symm⟩
    subst u
    have ev : v = 1 := by simpa using e
    subst v
    simp [splits]
  | cons p l ih =>
    have pp := hp p (by simp)
    have h₀ : p ∣ u*v := by rw [h, List.prod_cons]; exact dvd_mul_right _ _
    have hl : ∀ q ∈ l, Nat.Prime q := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    simp only [splits, List.mem_flatMap]
    rcases pp.dvd_mul.mp h₀ with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · have he : a*v = l.prod := by
        apply Nat.eq_of_mul_eq_mul_left pp.pos
        simpa [List.prod_cons, mul_assoc] using h
      exact ⟨(a,v), ih hl he, by simp⟩
    · have he : u*b = l.prod := by
        apply Nat.eq_of_mul_eq_mul_left pp.pos
        simpa [List.prod_cons, mul_assoc, mul_comm, mul_left_comm] using h
      exact ⟨(u,b), ih hl he, by simp⟩

lemma splits_length (l : List ℕ) : (splits l).length = 2 ^ l.length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have h (L : List (ℕ × ℕ)) :
        (L.flatMap (fun (u,v) => [(p*u,v),(u,p*v)])).length = L.length * 2 := by
      induction L with
      | nil => rfl
      | cons hd tl ht =>
        rcases hd with ⟨u,v⟩
        simp [List.flatMap_cons, ht, Nat.add_mul]
    simp [splits, pow_succ, ih, h]

lemma good_sum {m u v : ℕ} (hg : Good m) (hu : 0 < u) (h : u*v = 2*m) :
    (u+v).Prime := by
  have he := hg u ⟨v,h.symm⟩
  rwa [← h, Nat.mul_div_cancel_left _ hu] at he

lemma coprime_of_prime_sum {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hp : (u+v).Prime) :
    u.Coprime v := by
  rcases hp.eq_one_or_self_of_dvd _ (dvd_add (Nat.gcd_dvd_left u v) (Nat.gcd_dvd_right u v)) with h | h
  · exact h
  · have := Nat.le_of_dvd hu (Nat.gcd_dvd_left u v)
    omega

lemma dickson_forms (hd : PrimeKTuple) {k : ℕ} (a b : Fin k → ℕ)
    (ha : ∀ i, 0 < a i)
    (hc : ∀ i p, Nat.Prime p → p ∣ a i → ¬ p ∣ b i)
    (hs : ∀ i p, Nat.Prime p → p ≤ k → ¬ p ∣ b i) :
    Set.Infinite {t : ℕ | ∀ i, (a i * k.factorial * t + b i).Prime} := by
  classical
  apply hd k (fun i => a i * k.factorial) b
  · intro i
    exact Nat.mul_pos (ha i) (Nat.factorial_pos _)
  · intro p pp
    by_cases hpk : p ≤ k
    · refine ⟨0, ?_⟩
      simp only [Nat.mul_zero, zero_add]
      intro h
      obtain ⟨i, -, hi⟩ := ((Nat.prime_iff.mp pp).dvd_finsetProd_iff _).mp h
      exact hs i p pp hpk hi
    · letI : Fact p.Prime := ⟨pp⟩
      let f : Fin k → ZMod p := fun i =>
        -(b i : ZMod p) / (a i * k.factorial : ℕ)
      let S : Finset (ZMod p) := Finset.univ.image f
      have hS : S.card ≤ k := by
        simpa [S] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := f))
      have hne : S ≠ Finset.univ := (Finset.card_lt_iff_ne_univ S).mp (by rw [ZMod.card]; omega)
      obtain ⟨z, -, hz⟩ := Finset.not_subset.mp (fun h => hne (Finset.Subset.antisymm (Finset.subset_univ _) h))
      refine ⟨z.val, ?_⟩
      intro h
      obtain ⟨i, -, hi⟩ := ((Nat.prime_iff.mp pp).dvd_finsetProd_iff _).mp h
      have hzero : (↑(a i * k.factorial : ℕ) : ZMod p) * z + (b i : ZMod p) = 0 := by
        have hcast : ((↑(a i * k.factorial * z.val + b i : ℕ)) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr hi
        simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using hcast
      by_cases hA : (↑(a i * k.factorial : ℕ) : ZMod p) = 0
      · have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp hA
        have hda := (pp.dvd_mul.mp hdvd).resolve_right (fun h => hpk (pp.dvd_factorial.mp h))
        rw [hA, zero_mul, zero_add] at hzero
        exact hc i p pp hda ((ZMod.natCast_eq_zero_iff _ _).mp hzero)
      · apply hz
        apply Finset.mem_image.mpr
        refine ⟨i, Finset.mem_univ _, ?_⟩
        apply (div_eq_iff hA).mpr
        rw [mul_comm]
        exact (eq_neg_of_add_eq_zero_left hzero).symm

def primeSplits (m : ℕ) : List (ℕ × ℕ) :=
  splits (2 :: m.primeFactorsList)

lemma primeSplits_sound {m u v : ℕ} (hm : 0 < m) (h : (u,v) ∈ primeSplits m) :
    u*v = 2*m := by
  simpa [List.prod_cons, Nat.prod_primeFactorsList hm.ne'] using splits_sound h

lemma primeSplits_complete {m u v : ℕ} (hm : 0 < m) (h : u*v = 2*m) :
    (u,v) ∈ primeSplits m := by
  apply splits_complete
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | h₁
    · exact Nat.prime_two
    · exact Nat.prime_of_mem_primeFactorsList h₁
  · simpa [List.prod_cons, Nat.prod_primeFactorsList hm.ne'] using h

lemma extend_good {m q : ℕ} (hm : 0 < m) (hq : q.Prime)
    (h : ∀ u v : ℕ, u*v = 2*m → (u*q+v).Prime) : Good (m*q) := by
  intro d hd
  obtain ⟨e, he⟩ := hd
  have he' : d*e = q*(2*m) := by rw [← he]; ring
  have hh : q ∣ d*e := by rw [he']; exact dvd_mul_right _ _
  have hdpos : 0 < d := by
    by_contra! h₀
    have : d = 0 := by omega
    subst d
    simp [hm.ne', hq.ne_zero] at he
  rw [he, Nat.mul_div_cancel_left _ hdpos]
  rcases hq.dvd_mul.mp hh with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · have hh' : u*e = 2*m := Nat.eq_of_mul_eq_mul_left hq.pos (by simpa [mul_assoc] using he')
    simpa [mul_comm q u] using h u e hh'
  · have hh' : u*d = 2*m := Nat.eq_of_mul_eq_mul_left hq.pos (by simpa [mul_comm, mul_left_comm, mul_assoc] using he')
    simpa [mul_comm q u, add_comm] using h u d hh'

def formA (l : List (ℕ × ℕ)) : Fin (l.length+1) → ℕ :=
  Fin.cases 1 (fun i => (l.get i).1)

def formB (l : List (ℕ × ℕ)) (s : ℕ) : Fin (l.length+1) → ℕ :=
  Fin.cases s (fun i => (l.get i).1*s + (l.get i).2)

lemma dickson_step (hd : PrimeKTuple) {m : ℕ} (hm : 0 < m) (hg : Good m) (s : ℕ)
    (hs : ∀ p : ℕ, p.Prime → p ≤ (primeSplits m).length + 1 →
      (¬ p ∣ s) ∧ (∀ u v : ℕ, u*v = 2*m → ¬ p ∣ u*s+v))
    (B : ℕ) : ∃ q : ℕ, B < q ∧ q.Prime ∧ Odd q ∧ Good (m*q) := by
  let l := primeSplits m
  have he (i : Fin l.length) : (l.get i).1 * (l.get i).2 = 2*m := by
    apply primeSplits_sound hm
    change ((l.get i).1, (l.get i).2) ∈ l
    rw [Prod.eta]
    exact List.get_mem l i
  have hu (i : Fin l.length) : 0 < (l.get i).1 := by
    have h := he i
    by_contra! h₀
    have hz : _ = 0 := Nat.eq_zero_of_le_zero h₀
    rw [hz] at h
    simp [hm.ne'] at h
  have hv (i : Fin l.length) : 0 < (l.get i).2 := by
    have h := he i
    by_contra! h₀
    have hz : _ = 0 := Nat.eq_zero_of_le_zero h₀
    rw [hz] at h
    simp [hm.ne'] at h
  have hinf := dickson_forms hd (formA l) (formB l s) ?_ ?_ ?_
  · obtain ⟨t, ht, htB⟩ := hinf.exists_gt (max B 2)
    change ∀ i, (formA l i * (l.length+1).factorial * t + formB l s i).Prime at ht
    let q := (l.length+1).factorial * t + s
    have hq : q.Prime := by simpa [formA, formB, q] using ht 0
    have hqt : t ≤ q := by
      exact le_trans (by simpa using Nat.mul_le_mul_right t (Nat.factorial_pos (l.length+1))) (Nat.le_add_right _ _)
    have hqB : max B 2 < q := lt_of_lt_of_le htB hqt
    have hodd : Odd q := hq.odd_of_ne_two (by omega)
    refine ⟨q, by omega, hq, hodd, extend_good hm hq ?_⟩
    intro u v huv
    have hmem : (u,v) ∈ l := primeSplits_complete hm huv
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
    have hti := ht i.succ
    simp only [formA, formB, Fin.cases_succ, hi] at hti
    convert hti using 1
    dsimp [q]
    ring
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [formA]
    · simpa [formA] using hu j
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro p hp hpa
      have hh : p ∣ 1 := hpa
      exact (hp.not_dvd_one hh).elim
    · intro p hp hpa hpb
      simp only [formA, formB, Fin.cases_succ] at hpa hpb
      have hsum : ((l.get j).1 + (l.get j).2).Prime := good_sum hg (hu j) (he j)
      have hco := coprime_of_prime_sum (hu j) (hv j) hsum
      have hdiv : p ∣ (l.get j).2 := by
        have hsub := Nat.dvd_sub hpb (dvd_mul_of_dvd_left hpa s)
        simpa using hsub
      have hgcd : p ∣ ((l.get j).1).gcd ((l.get j).2) := Nat.dvd_gcd hpa hdiv
      change ((l.get j).1).gcd ((l.get j).2) = 1 at hco
      rw [hco] at hgcd
      exact hp.not_dvd_one hgcd
  · intro i p hp hpk
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [formB] using (hs p hp hpk).1
    · simpa [formB] using (hs p hp hpk).2 _ _ (he j)

lemma good_one : Good 1 := by
  intro d hd
  have hd' : d ∣ 2 := by simpa using hd
  rcases Nat.prime_two.eq_one_or_self_of_dvd d hd' with rfl | rfl <;> decide

lemma dickson_infinite (hd : PrimeKTuple) (n B : ℕ) :
    ∃ m : ℕ, B < m ∧ OddPrimeProduct (n+1) m ∧ Good m := by
  induction n generalizing B with
  | zero =>
    have hs : ∀ p : ℕ, p.Prime → p ≤ (primeSplits 1).length+1 →
        (¬ p ∣ 5) ∧ (∀ u v : ℕ, u*v = 2*1 → ¬ p ∣ u*5+v) := by
      intro p hp hpk
      have hk : (primeSplits 1).length + 1 = 3 := by simp [primeSplits, splits_length]
      rw [hk] at hpk
      have hp₂ := hp.two_le
      have hpair (u v : ℕ) (h : u*v = 2*1) : (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by
        have hu : u ∣ 2 := ⟨v, by omega⟩
        rcases Nat.prime_two.eq_one_or_self_of_dvd u hu with rfl | rfl <;>
          simp at h ⊢ <;> omega
      refine ⟨?_, ?_⟩
      · interval_cases p <;> decide
      · intro u v h
        rcases hpair u v h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> interval_cases p <;> decide
    obtain ⟨q,hqB,hq,hqo,hg⟩ := dickson_step hd (m := 1) (by decide) good_one 5 hs B
    exact ⟨q,hqB,⟨hqo,by simp [Nat.primeFactorsList_prime hq]⟩,by simpa using hg⟩
  | succ n ih =>
    let k := 2 ^ (n+2) + 1
    obtain ⟨m,hm,⟨hmo,hmn⟩,hg⟩ := ih (k*k)
    have hmpos : 0 < m := by omega
    have hlen : (primeSplits m).length + 1 = k := by
      simp [primeSplits, splits_length, hmn, k, Nat.add_assoc]
    have hs : ∀ p : ℕ, p.Prime → p ≤ (primeSplits m).length+1 →
        (¬ p ∣ 1) ∧ (∀ u v : ℕ, u*v = 2*m → ¬ p ∣ u*1+v) := by
      intro p hp hpk
      rw [hlen] at hpk
      refine ⟨hp.not_dvd_one, ?_⟩
      intro u v huv
      have hu : 0 < u := by
        by_contra! h
        have : u = 0 := by omega
        simp [this, hmpos.ne'] at huv
      have hp' := good_sum hg hu huv
      have hgt : k < u+v := by
        by_contra! h
        have hle : u*v ≤ k*k := Nat.mul_le_mul (by omega) (by omega)
        omega
      simp only [mul_one]
      intro h
      rcases hp'.eq_one_or_self_of_dvd p h with hh | hh
      · exact hp.ne_one hh
      · omega
    obtain ⟨q,hqB,hq,hqo,hgq⟩ := dickson_step hd hmpos hg 1 hs B
    have hp := Nat.perm_primeFactorsList_mul hmpos.ne' hq.ne_zero
    have he := hp.length_eq
    rw [List.length_append, hmn, Nat.primeFactorsList_prime hq] at he
    exact ⟨m*q, lt_of_lt_of_le hqB (by simpa using Nat.mul_le_mul_right q hmpos),
      ⟨hmo.mul hqo, by simpa [Nat.add_assoc] using he⟩, hgq⟩

def cap : ℕ := 2000000000

def screen : List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,
   103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,
   199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,
   313,317,331,337]

lemma screen_bounds {p : ℕ} (h : p ∈ screen) : 1 < p ∧ p ≤ 337 := by
  have e : screen.all (fun q => decide (1 < q ∧ q ≤ 337)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp e p h)

lemma prime_mod_nonzero {p t : ℕ} (ht : t.Prime) (hp : 1 < p) (hpt : p < t) :
    t % p ≠ 0 := by
  intro h
  rcases ht.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega

lemma form_test_mod {p base j u v : ℕ} :
    (u*(base+2*(j%p))+v)%p = (u*(base+2*j)+v)%p := by
  have h : j%p ≡ j [MOD p] := Nat.mod_mod _ _
  exact ((Nat.ModEq.refl u).mul ((Nat.ModEq.refl base).add ((Nat.ModEq.refl 2).mul h))).add (Nat.ModEq.refl v)

def addRoot (p base u v root bits : ℕ) : ℕ :=
  if (u*(base+2*root)+v)%p == 0 then bits ||| (1 <<< root) else bits

lemma addRoot_sound {p base u v root bits j : ℕ} (h : (u*(base+2*j)+v)%p ≠ 0)
    (hb : bits.testBit (j%p) = false) :
    (addRoot p base u v root bits).testBit (j%p) = false := by
  unfold addRoot
  split
  · rename_i hzero
    have hh : root ≠ j%p := by
      intro he
      rw [he, form_test_mod] at hzero
      exact h (beq_iff_eq.mp hzero)
    rw [Nat.testBit_or, hb, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    simpa only [Bool.false_or, decide_eq_false_iff_not] using hh
  · exact hb

def rowMask (p base c T : ℕ) (pairs : List (ℕ × ℕ)) : ℕ :=
  let start := if p ≤ c then addRoot p base 1 0 (((p-base%p)*((p+1)/2))%p) 0 else 0
  let banned :=
    if T % p == 0 then start else
      let inv := ((2*T)%p)^(p-2)%p
      let off := (T * base)%p
      pairs.foldl (fun bits (u,v) =>
        let root := ((p-(off+v*v)%p)*inv)%p
        addRoot p base u v root bits) start
  banned ^^^ ((1 <<< p)-1)

lemma rowMask_sound {p base c T j : ℕ} {pairs : List (ℕ × ℕ)} (hp : 0 < p)
    (hr : p ≤ c → (base+2*j)%p ≠ 0)
    (h : ∀ u v : ℕ, (u,v) ∈ pairs → (u*(base+2*j)+v)%p ≠ 0) :
    (rowMask p base c T pairs).testBit (j%p) = true := by
  have hstart : (if p ≤ c then addRoot p base 1 0 (((p-base%p)*((p+1)/2))%p) 0 else 0).testBit (j%p) = false := by
    split
    · apply addRoot_sound
      · simpa using hr ‹p ≤ c›
      · simp
    · simp
  have aux (l : List (ℕ × ℕ)) (bits : ℕ) (off inv : ℕ)
      (hl : ∀ u v : ℕ, (u,v) ∈ l → (u*(base+2*j)+v)%p ≠ 0)
      (hb : bits.testBit (j%p) = false) :
      (l.foldl (fun bits (u,v) => addRoot p base u v (((p-(off+v*v)%p)*inv)%p) bits)
        bits).testBit (j%p) = false := by
    induction l generalizing bits with
    | nil => exact hb
    | cons hd l ih =>
      obtain ⟨u,v⟩ := hd
      simp only [List.foldl_cons]
      apply ih _ (fun u' v' hp' => hl _ _ (List.mem_cons_of_mem _ hp'))
      exact addRoot_sound (hl u v (by simp)) hb
  unfold rowMask
  dsimp only
  rw [Nat.testBit_xor]
  have hb : (if T % p == 0 then
    (if p ≤ c then addRoot p base 1 0 (((p-base%p)*((p+1)/2))%p) 0 else 0)
    else pairs.foldl
      (fun bits (u,v) => addRoot p base u v (((p-((T*base)%p+v*v)%p)*(((2*T)%p)^(p-2)%p))%p) bits)
      (if p ≤ c then addRoot p base 1 0 (((p-base%p)*((p+1)/2))%p) 0 else 0)).testBit (j%p) = false := by
    split
    · exact hstart
    · exact aux pairs _ _ _ h hstart
  rw [hb]
  simp [Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, Nat.mod_lt _ hp]

def repFactor (p q : ℕ) : ℕ :=
  ((1 <<< (p*q))-1) / ((1 <<< p)-1)

lemma repFactor_mul {p : ℕ} (h : 0 < p) (q : ℕ) :
    repFactor p q * (2^p-1) = 2^(p*q)-1 := by
  unfold repFactor
  simp only [Nat.shiftLeft_eq, one_mul]
  have hpos : 0 < (2:ℕ)^p := by positivity
  have he : (2:ℕ)^p = 1 + (2^p-1) := by omega
  have hc : (2:ℕ)^p ≡ 1 [MOD 2^p-1] := by
    conv_lhs => rw [he]
    simp [Nat.ModEq, Nat.add_mod]
  have hd : ((2:ℕ)^p)^q ≡ 1 [MOD 2^p-1] := by simpa using hc.pow q
  rw [← pow_mul] at hd
  exact Nat.div_mul_cancel hd.symm.dvd'

lemma repFactor_succ {p : ℕ} (hp : 0 < p) (q : ℕ) :
    repFactor p (q+1) = 2^p * repFactor p q + 1 := by
  have htwo : 2 ≤ (2:ℕ)^p := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ p from hp)
  have h : 0 < (2:ℕ)^p-1 := by omega
  apply Nat.eq_of_mul_eq_mul_left h
  rw [mul_comm (2^p-1) (repFactor p (q+1)), repFactor_mul hp]
  have he : (2^p-1)*(2^p*repFactor p q+1) =
      2^p*(2^(p*q)-1)+(2^p-1) := calc
    _ = 2^p*(repFactor p q*(2^p-1))+(2^p-1) := by ring
    _ = _ := by rw [repFactor_mul hp]
  rw [he, Nat.mul_succ, pow_add, mul_comm (2^(p*q))]
  have h₁ : 0 < (2:ℕ)^(p*q) := by positivity
  have hh : 2^p * (2^(p*q)-1) + 2^p = (2:ℕ)^p * 2^(p*q) := by
    calc
      _ = 2^p * ((2^(p*q)-1)+1) := by rw [Nat.mul_add, mul_one]
      _ = _ := by rw [Nat.sub_add_cancel h₁]
  omega

def repeatMask (p mask len : ℕ) : ℕ := repFactor p len * (mask % (1 <<< p))

lemma repeatMask_sound {p mask q j : ℕ} (hp : 0 < p) (hj : j < p*q)
    (h : mask.testBit (j%p) = true) : (repeatMask p mask q).testBit j = true := by
  induction q generalizing j with
  | zero => simp at hj
  | succ q ih =>
    have hm : mask % 2^p < 2^p := Nat.mod_lt _ (by positivity)
    have he : repeatMask p mask (q+1) =
        2^p * repeatMask p mask q + mask % 2^p := by
      simp only [repeatMask, Nat.shiftLeft_eq, one_mul, repFactor_succ hp]
      ring
    rw [he, Nat.testBit_two_pow_mul_add _ hm]
    by_cases hjp : j < p
    · simpa [hjp, Nat.testBit_mod_two_pow, Nat.mod_eq_of_lt hjp] using h
    · rw [if_neg hjp]
      apply ih
      · rw [Nat.mul_succ] at hj
        omega
      · rwa [show (j-p)%p = j%p from by
          have he : j = (j-p)+1*p := by omega
          conv_rhs => rw [he]
          simp [Nat.add_mul_mod_self_left]]

def sieve (base len c T : ℕ) (pairs : List (ℕ × ℕ)) (bits : ℕ) : List ℕ → ℕ
  | [] => bits
  | p :: ps =>
    match bits with
    | 0 => 0
    | n+1 =>
      sieve base len c T pairs ((n+1) &&& repeatMask p (rowMask p base c T pairs) (len/p+1)) ps

lemma sieve_sound {base len c T : ℕ} {pairs : List (ℕ × ℕ)}
    {ps : List ℕ} (hpt : ∀ p ∈ ps, 0 < p)
    {j bits : ℕ} (hj : j < len) (hb : bits.testBit j = true)
    (hr : ∀ p ∈ ps, p ≤ c → (base+2*j)%p ≠ 0)
    (h : ∀ p ∈ ps, ∀ u v : ℕ, (u,v) ∈ pairs → (u*(base+2*j)+v)%p ≠ 0) :
    (sieve base len c T pairs bits ps).testBit j = true := by
  induction ps generalizing bits with
  | nil => exact hb
  | cons p tl ih =>
    have hp := hpt p (by simp)
    have hbits : bits ≠ 0 := by rintro rfl; simp at hb
    obtain ⟨bits, rfl⟩ : ∃ n, bits = n+1 := ⟨bits-1, by omega⟩
    simp only [sieve]
    apply ih (fun q hq => hpt q (List.mem_cons_of_mem _ hq)) _
      (fun q hq => hr q (List.mem_cons_of_mem _ hq))
      (fun q hq => h q (List.mem_cons_of_mem _ hq))
    rw [Nat.testBit_and, hb, Bool.true_and]
    have hh : len/p < len/p+1 := by omega
    have hh' : len < (len/p+1)*p := (Nat.div_lt_iff_lt_mul hp).mp hh
    exact repeatMask_sound hp (by rw [mul_comm]; omega)
      (rowMask_sound hp (hr p (by simp)) (h p (by simp)))

def highBit (bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let m := 1 <<< k
    match bits >>> m with
    | 0 => highBit bits k
    | t+1 => m + highBit (t+1) k

def finishBits (f : ℕ → Bool) (k : ℕ) : ℕ → ℕ → Bool
  | 0, bits => bits != 0
  | fuel+1, bits =>
    match bits with
    | 0 => false
    | n+1 =>
      let i := highBit (n+1) k
      f i || finishBits f k fuel ((n+1) ^^^ (1 <<< i))

lemma finish_sound {f : ℕ → Bool} {k j bits : ℕ}
    (hb : bits.testBit j = true) (h : f j = true) (fuel : ℕ) :
    finishBits f k fuel bits = true := by
  induction fuel generalizing bits with
  | zero =>
    have hne : bits ≠ 0 := by rintro rfl; simp at hb
    simp [finishBits, hne]
  | succ fuel ih =>
    have hne : bits ≠ 0 := by rintro rfl; simp at hb
    obtain ⟨bits, rfl⟩ : ∃ n, bits = n+1 := ⟨bits-1, by omega⟩
    simp only [finishBits]
    by_cases he : j = highBit (bits+1) k
    · subst j
      simp [h]
    · have h' : ((bits+1) ^^^ (1 <<< highBit (bits+1) k)).testBit j = true := by
        simp [Nat.testBit_xor, hb, Nat.shiftLeft_eq, Ne.symm he]
      simp [ih h']

def smalls : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
   181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283,
   293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
   421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547,
   557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661,
   673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811,
   821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947,
   953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087,
   1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229,
   1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381,
   1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523,
   1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663,
   1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823,
   1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993,
   1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131,
   2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293,
   2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437,
   2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621,
   2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749,
   2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909,
   2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083,
   3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259,
   3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433,
   3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581,
   3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733,
   3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911,
   3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073,
   4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241,
   4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363]

def goodMod (t p : ℕ) : Bool := t ≤ p || t % p != 0

def smallsSpec : List ℕ :=
  (List.range' 3 2181 2).filter (fun x =>
    ([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61] : List ℕ).all (goodMod x))

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma smalls_eq : smalls = smallsSpec := by decide +kernel

lemma smalls_complete {p : ℕ} (hp : p.Prime) (ho : Odd p) (h : p ≤ 4364) : p ∈ smalls := by
  rw [smalls_eq, smallsSpec, List.mem_filter]
  refine ⟨List.mem_range'.mpr ?_, ?_⟩
  · have hh := hp.two_le
    obtain ⟨k,hk⟩ := ho
    exact ⟨k-1, by omega, by omega⟩
  · apply List.all_eq_true.mpr
    intro q hq
    have hq' : 1 < q := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      omega
    by_cases h : p ≤ q
    · simp [goodMod, h]
    · simp [goodMod, h, prime_mod_nonzero hp hq' (by omega)]

lemma smalls_sorted : smalls.Pairwise (· ≤ ·) := by
  rw [smalls_eq, smallsSpec]
  apply List.Pairwise.filter
  apply List.pairwise_iff_get.mpr
  intro i j hij
  simp only [List.get_eq_getElem, List.getElem_range']
  omega

lemma take_complete {l : List ℕ} (hs : l.Pairwise (· ≤ ·)) {f : ℕ → Bool}
    (hf : ∀ a b, a ≤ b → f b = true → f a = true) {x : ℕ} (hx : x ∈ l)
    (h : f x = true) : x ∈ l.takeWhile f := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [h]
    · have h' := hf _ _ (ha _ hx) h
      simp [h', ih hl hx]

lemma drop_complete {l : List ℕ} {f : ℕ → Bool} {x : ℕ} (hx : x ∈ l)
    (h : f x = false) : x ∈ l.dropWhile f := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    by_cases ha : f a = true
    · have hx' : x ∈ l := (List.mem_cons.mp hx).resolve_left (by rintro rfl; simp [h] at ha)
      simpa [List.dropWhile_cons, ha] using ih hx'
    · simpa [List.dropWhile_cons, ha] using hx

def select (z : ℕ) (f : ℕ → Bool) : List ℕ :=
  (smalls.takeWhile f).dropWhile (fun t => decide (t ≤ z))

lemma select_complete {z x : ℕ} {f : ℕ → Bool} (hx : x ∈ smalls) (hz : z < x)
    (hf : ∀ a b, a ≤ b → f b = true → f a = true) (h : f x = true) :
    x ∈ select z f := by
  exact drop_complete (take_complete smalls_sorted hf hx h) (by simp [Nat.not_le.mpr hz])

def tailTest (c r : ℕ) (pairs : List (ℕ × ℕ)) : Bool :=
  (select c (fun d => decide (d*d < r))).any (fun d =>
    if r % d != 0 then false else
      let x := r/d
      (smalls.takeWhile (fun p => decide (p*p ≤ x))).all
        (fun p => p ≤ 1 || goodMod x p) && screen.all (fun p =>
        pairs.all (fun (u,v) => (u*x+v*d)%p != 0)))

def checkTriple (a b c : ℕ) : Bool :=
  let pairs := splits [2,a,b,c]
  let base := (c+2)*(c+2)
  let hi := cap/(a*b*c)
  if base > hi then false else
  let len := (hi-base)/2+1
  finishBits (fun j => tailTest c (base+2*j) pairs) (len.log2+1) 100
    (sieve base len c (2*a*b*c) pairs ((1 <<< len)-1) screen)

def loopC (a b : ℕ) : Bool :=
  (select b (fun c => decide (a*b*c*c*c ≤ cap))).any (checkTriple a b)

def loopB (a : ℕ) : Bool :=
  (select a (fun b => decide (a*b*b*b*b ≤ cap))).any (loopC a)

set_option maxRecDepth 20000 in
lemma screen_prime {p : ℕ} (h : p ∈ screen) : p.Prime := by
  have e : screen.all (fun q => decide q.Prime) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp e p h)

lemma large_sum {m u v : ℕ} (hm : 15015 ≤ m) (h : u*v = 2*m) :
    337 < u+v := by
  have hsq : 4*(u*v) ≤ (u+v)*(u+v) := by
    zify
    nlinarith only [sq_nonneg ((u : ℤ) - (v : ℤ))]
  by_contra! hle
  have hh := Nat.mul_le_mul hle hle
  omega

lemma triple_complete {a b c d x : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (pd : d.Prime) (px : x.Prime) (hcd : c < d) (hdx : d < x)
    (oc : Odd c) (od : Odd d) (ox : Odd x) (hdS : d ∈ smalls)
    (hmin : 15015 ≤ a*b*c*d*x) (hcap : a*b*c*d*x ≤ cap)
    (hg : Good (a*b*c*d*x)) :
    checkTriple a b c = true := by
  let pairs := splits [2,a,b,c]
  let base := (c+2)*(c+2)
  let hi := cap/(a*b*c)
  have he (u v : ℕ) (hm : (u,v) ∈ pairs) : u*v = 2*a*b*c := by
    have e := splits_sound hm
    change u*v = 2*(a*(b*(c*1))) at e
    simpa [mul_assoc] using e
  have hmod (p : ℕ) (hp : p ∈ screen) (hpc : p ≤ c) : (d*x)%p ≠ 0 := by
    intro hz
    rcases (screen_prime hp).dvd_mul.mp (Nat.dvd_of_mod_eq_zero hz) with hd | hx
    · exact prime_mod_nonzero pd (screen_bounds hp).1 (by omega) (Nat.mod_eq_zero_of_dvd hd)
    · exact prime_mod_nonzero px (screen_bounds hp).1 (by omega) (Nat.mod_eq_zero_of_dvd hx)
  have ht1 (p : ℕ) (hp : p ∈ screen) (u v : ℕ) (hm : (u,v) ∈ pairs) :
      (u*(d*x)+v)%p ≠ 0 := by
    have hprod : (u*(d*x))*v = 2*(a*b*c*d*x) := calc
      _ = (u*v)*(d*x) := by ring
      _ = _ := by rw [he u v hm]; ring
    have hpos : 0 < u*(d*x) := by
      by_contra! hn
      rw [Nat.eq_zero_of_le_zero hn, zero_mul] at hprod
      have hh : 0 < 2*(a*b*c*d*x) := by positivity
      omega
    exact prime_mod_nonzero (good_sum hg hpos hprod) (screen_bounds hp).1
      (lt_of_le_of_lt (screen_bounds hp).2 (large_sum hmin hprod))
  have ht2 (p : ℕ) (hp : p ∈ screen) (u v : ℕ) (hm : (u,v) ∈ pairs) :
      (u*x+v*d)%p ≠ 0 := by
    have hprod : (u*x)*(v*d) = 2*(a*b*c*d*x) := calc
      _ = (u*v)*(d*x) := by ring
      _ = _ := by rw [he u v hm]; ring
    have hpos : 0 < u*x := by
      by_contra! hn
      rw [Nat.eq_zero_of_le_zero hn, zero_mul] at hprod
      have hh : 0 < 2*(a*b*c*d*x) := by positivity
      omega
    exact prime_mod_nonzero (good_sum hg hpos hprod) (screen_bounds hp).1
      (lt_of_le_of_lt (screen_bounds hp).2 (large_sum hmin hprod))
  have hupper : d*x ≤ hi := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    simpa [mul_comm, mul_left_comm, mul_assoc] using hcap
  have hlow : base ≤ d*x := by
    have hcd' : c+2 ≤ d := by obtain ⟨i,hi⟩ := oc; obtain ⟨j,hj⟩ := od; omega
    exact Nat.mul_le_mul hcd' (by omega)
  have hbase : Odd base := by
    have h : Odd (c+2) := by obtain ⟨i,hi⟩ := oc; exact ⟨i+1, by omega⟩
    exact h.mul h
  obtain ⟨i, hi'⟩ := hbase
  obtain ⟨k, hk⟩ := od.mul ox
  let j := k-i
  have hj : d*x = base+2*j := by dsimp [j]; omega
  change (if base > hi then false else
    finishBits (fun j => tailTest c (base+2*j) pairs) (((hi-base)/2+1).log2+1) 100
      (sieve base ((hi-base)/2+1) c (2*a*b*c) pairs ((1 <<< ((hi-base)/2+1))-1) screen)) = true
  rw [if_neg (by omega)]
  have hj' : j < (hi-base)/2+1 := by omega
  have hb' : (sieve base ((hi-base)/2+1) c (2*a*b*c) pairs
      ((1 <<< ((hi-base)/2+1))-1) screen).testBit j = true := by
    apply sieve_sound (fun p hp => by have := (screen_bounds hp).1; omega) hj'
    · simpa [Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one] using hj'
    · simpa only [← hj] using hmod
    · simpa only [← hj] using ht1
  apply finish_sound hb' _ 100
  rw [← hj, tailTest, List.any_eq_true]
  refine ⟨d, ?_, ?_⟩
  · apply select_complete hdS hcd
    · intro i j hij h
      simp only [decide_eq_true_eq] at h ⊢
      exact lt_of_le_of_lt (Nat.mul_le_mul hij hij) h
    · exact decide_eq_true (Nat.mul_lt_mul_of_pos_left hdx pd.pos)
  · have hh : (d*x)%d = 0 := Nat.mod_eq_zero_of_dvd ⟨x,rfl⟩
    simp only [hh, bne_self_eq_false, Bool.false_eq_true, if_false,
      Nat.mul_div_cancel_left _ pd.pos, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · apply List.all_eq_true.mpr
      intro p hp
      by_cases hp' : p ≤ 1
      · simp [hp']
      · by_cases hpx : x ≤ p
        · simp [goodMod, hpx]
        · have hh' : x % p ≠ 0 := prime_mod_nonzero px (by omega) (by omega)
          simp [goodMod, hp', hpx, hh']
    · apply List.all_eq_true.mpr
      intro p hp
      apply List.all_eq_true.mpr
      intro z hz
      rcases z with ⟨u,v⟩
      simpa using ht2 p hp u v hz

lemma good_squarefree {m : ℕ} (hm : 0 < m) (hg : Good m) : Squarefree m := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp h
  obtain ⟨t,ht⟩ := h
  have he : p * (2*p*t) = 2*m := by rw [ht]; ring
  have hv : 0 < 2*p*t := by
    by_contra! h₀
    have hz : 2*p*t = 0 := Nat.eq_zero_of_le_zero h₀
    simp [hz, hm.ne'] at he
  have hc : p.Coprime (2*p*t) := coprime_of_prime_sum hp.pos hv (good_sum hg hp.pos he)
  have hd : p ∣ 2*p*t := by exact ⟨2*t, by ring⟩
  have hh : p ∣ p.gcd (2*p*t) := Nat.dvd_gcd (dvd_refl p) hd
  rw [show p.gcd (2*p*t) = 1 from hc] at hh
  exact hp.not_dvd_one hh

lemma length_five (l : List ℕ) (h : l.length = 5) : ∃ a b c d x, l = [a,b,c,d,x] := by
  obtain ⟨a,l,rfl,ha⟩ := List.length_eq_succ_iff.mp h
  obtain ⟨b,l,rfl,hb⟩ := List.length_eq_succ_iff.mp ha
  obtain ⟨c,l,rfl,hc⟩ := List.length_eq_succ_iff.mp hb
  obtain ⟨d,l,rfl,hd⟩ := List.length_eq_succ_iff.mp hc
  obtain ⟨x,l,rfl,he⟩ := List.length_eq_succ_iff.mp hd
  have : l = [] := List.length_eq_zero_iff.mp he
  subst l
  exact ⟨a,b,c,d,x,rfl⟩

def firsts : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71]

lemma bounded_reduce (m : ℕ) (hcap : m ≤ cap) (hoddprod : OddPrimeProduct 5 m)
    (hg : Good m) : ∃ a ∈ firsts, loopB a = true := by
  obtain ⟨ho,hl⟩ := hoddprod
  have hm : 0 < m := by obtain ⟨k,hk⟩ := ho; omega
  have htwo : ¬ 2 ∣ m := by
    obtain ⟨k,hk⟩ := ho
    rintro ⟨t,ht⟩
    omega
  have hnodup := (Nat.squarefree_iff_nodup_primeFactorsList hm.ne').mp (good_squarefree hm hg)
  have hpm := (Nat.primeFactorsList_sorted m).pairwise
  have hlt : m.primeFactorsList.Pairwise (· < ·) := by
    change List.Pairwise (· ≠ ·) _ at hnodup
    rw [List.pairwise_iff_get] at hpm hnodup ⊢
    exact fun i j h => lt_of_le_of_ne (hpm i j h) (hnodup i j h)
  obtain ⟨a,b,c,d,x,he⟩ := length_five _ hl
  have primeOdd (p : ℕ) (hp : p ∈ [a,b,c,d,x]) : p.Prime ∧ Odd p := by
    rw [← he] at hp
    obtain ⟨hprime,hdvd⟩ := (Nat.mem_primeFactorsList hm.ne').mp hp
    refine ⟨hprime, hprime.odd_of_ne_two ?_⟩
    rintro rfl
    exact htwo hdvd
  have ⟨pa,oa⟩ := primeOdd a (by simp)
  have ⟨pb,ob⟩ := primeOdd b (by simp)
  have ⟨pc,oc⟩ := primeOdd c (by simp)
  have ⟨pd,od⟩ := primeOdd d (by simp)
  have ⟨px,ox⟩ := primeOdd x (by simp)
  rw [he, List.pairwise_iff_get] at hlt
  have hab : a < b := hlt ⟨0,by simp⟩ ⟨1,by simp⟩ (by change (0 : ℕ) < 1; decide)
  have hbc : b < c := hlt ⟨1,by simp⟩ ⟨2,by simp⟩ (by change (1 : ℕ) < 2; decide)
  have hcd : c < d := hlt ⟨2,by simp⟩ ⟨3,by simp⟩ (by change (2 : ℕ) < 3; decide)
  have hdx : d < x := hlt ⟨3,by simp⟩ ⟨4,by simp⟩ (by change (3 : ℕ) < 4; decide)
  have heq : m = a*b*c*d*x := by
    rw [← Nat.prod_primeFactorsList hm.ne', he]
    simp [mul_assoc]
  have hcap' : a*b*c*d*x ≤ cap := heq ▸ hcap
  have ha0 : 3 ≤ a := by
    have := pa.two_le
    obtain ⟨i,hi⟩ := oa
    omega
  have hb0 : 5 ≤ b := by obtain ⟨i,hi⟩ := ob; omega
  have hc0 : 7 ≤ c := by obtain ⟨i,hi⟩ := oc; omega
  have hd0 : 11 ≤ d := by
    have h : d ≠ 9 := by
      intro hh
      rw [hh] at pd
      exact (by decide : ¬ Nat.Prime 9) pd
    obtain ⟨i,hi⟩ := od
    omega
  have hx0 : 13 ≤ x := by obtain ⟨i,hi⟩ := ox; omega
  have hmin : 15015 ≤ a*b*c*d*x :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha0 hb0) hc0) hd0) hx0
  have haLim : a ≤ 72 := by
    by_contra! h
    have h₁ : 73*73*73*73*73 ≤ a*b*c*d*x :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)) (by omega)
    simp only [cap] at hcap'
    omega
  have hdLim : d ≤ 4364 := by
    by_contra! h
    have h₁ : 3*5*7*4365*4365 ≤ a*b*c*d*x :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha0 hb0) hc0) (by omega)) (by omega)
    simp only [cap] at hcap'
    omega
  have haS := smalls_complete pa oa (by omega)
  have hbS := smalls_complete pb ob (by omega)
  have hcS := smalls_complete pc oc (by omega)
  have hdS := smalls_complete pd od hdLim
  have hsmall : smalls.takeWhile (fun t => decide (t ≤ 72)) = firsts := by decide
  refine ⟨a, ?_, ?_⟩
  · rw [← hsmall]
    exact take_complete smalls_sorted (by intro i j h h'; simp_all; omega) haS (by simpa using haLim)
  · unfold loopB
    apply List.any_eq_true.mpr
    refine ⟨b, ?_, ?_⟩
    · apply select_complete hbS hab
      · intro i j hij h
        simp only [decide_eq_true_eq] at h ⊢
        exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl a) hij) hij) hij) hij) h
      · simp only [decide_eq_true_eq]
        exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (a*b)) (by omega)) (by omega)) (by omega)) hcap'
    · unfold loopC
      apply List.any_eq_true.mpr
      refine ⟨c, ?_, ?_⟩
      · apply select_complete hcS hbc
        · intro i j hij h
          simp only [decide_eq_true_eq] at h ⊢
          exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (a*b)) hij) hij) hij) h
        · simp only [decide_eq_true_eq]
          exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (a*b*c)) (by omega)) (by omega)) hcap'
      · exact triple_complete pa.pos pb.pos pc.pos pd px hcd hdx oc od ox hdS hmin hcap' (heq ▸ hg)

def checkBlock (a b low high : ℕ) : Bool :=
  ((select b (fun c => decide (a*b*c*c*c ≤ cap))).filter
    (fun c => decide (low ≤ c ∧ c < high))).any (checkTriple a b)

lemma checkBlock_sound {a b k : ℕ}
    (h : ∀ i < k, checkBlock a b (i*8) ((i+1)*8) = false)
    (hc : (select b (fun c => decide (a*b*c*c*c ≤ cap))).all (fun c => decide (c < k*8)) = true) :
    loopC a b = false := by
  apply Bool.eq_false_iff.mpr
  intro hh
  obtain ⟨c, hc', hh'⟩ := List.any_eq_true.mp hh
  have hh'' : c < k*8 := of_decide_eq_true (List.all_eq_true.mp hc c hc')
  have he := h (c/8) (by omega)
  have he' : checkBlock a b (c/8*8) ((c/8+1)*8) = true := by
    exact List.any_eq_true.mpr ⟨c, List.mem_filter.mpr ⟨hc', by simp; omega⟩, hh'⟩
  rw [he] at he'
  contradiction

def bs : ℕ → List ℕ
  | 3 => [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157]
  | 5 => [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139]
  | 7 => [11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127]
  | 11 => [13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113]
  | 13 => [17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109]
  | 17 => [19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103]
  | 19 => [23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101]
  | 23 => [29,31,37,41,43,47,53,59,61,67,71,73,79,83,89]
  | 29 => [31,37,41,43,47,53,59,61,67,71,73,79,83,89]
  | 31 => [37,41,43,47,53,59,61,67,71,73,79,83,89]
  | 37 => [41,43,47,53,59,61,67,71,73,79,83]
  | 41 => [43,47,53,59,61,67,71,73,79,83]
  | 43 => [47,53,59,61,67,71,73,79]
  | 47 => [53,59,61,67,71,73,79]
  | 53 => [59,61,67,71,73]
  | 59 => [61,67,71,73]
  | 61 => [67,71,73]
  | 67 => [71,73]
  | 71 => []
  | _ => []

set_option maxRecDepth 20000 in
lemma bs_eq {a : ℕ} (h : a ∈ firsts) :
    select a (fun b => decide (a*b*b*b*b ≤ cap)) = bs a := by
  have he : firsts.all (fun a =>
      decide (select a (fun b => decide (a*b*b*b*b ≤ cap)) = bs a)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp he a h)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma all_closed {a : ℕ} (h : a ∈ firsts) : loopB a = false := by
  have hb := bs_eq h
  simp only [firsts, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [loopB, hb, bs, List.any_cons, List.any_nil, Bool.or_eq_false_iff, and_true]
  all_goals
    repeat' apply And.intro
  all_goals
    first
    | refine checkBlock_sound (k := 8) ?_ ?_
      rotate_left
      decide +kernel
    | refine checkBlock_sound (k := 16) ?_ ?_
      rotate_left
      decide +kernel
    | refine checkBlock_sound (k := 32) ?_ ?_
      rotate_left
      decide +kernel
    | refine checkBlock_sound (k := 64) ?_ ?_
      rotate_left
      decide +kernel
  all_goals
    intro i hi
    interval_cases i <;> decide +kernel

end A128276

theorem OMA.solution : type_of% @OMA.S_oeis_a128276.main := by
  constructor
  · intro m hm hp hg
    obtain ⟨a,ha,hh⟩ := A128276.bounded_reduce m hm hp hg
    rw [A128276.all_closed ha] at hh
    contradiction
  · intro hd n hn
    obtain ⟨m,_,hp,hg⟩ := A128276.dickson_infinite hd (n-1) 0
    have he : n-1+1 = n := by omega
    rw [he] at hp
    exact ⟨m,hp,hg⟩
