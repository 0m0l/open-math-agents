import OMAStatements.S_oeis_a256224

/-!
# A256224 covers every integer with at most two distinct prime divisors

Credit: @jh005479-sudo. Registry statement by @max-otc. The initial list
invariants adapt @perturbedmuffin’s R1 (#149298). The argument introducing new
primes adapts steps (ii)–(v) of Applegate, Havermann, Selcoe, Shevelev, Sloane
and Zumkeller, *The Yellowstone Permutation* (2015), arXiv:1501.01669, to the
stricter requirement that the common gcd be a prime power.

A missed product of powers of p and q would force an infinite tail to alternate
between terms divisible by p alone and q alone, starting at a sufficiently late
pure power of p. Arbitrarily late powers of a third prime contradict this.
For a general missing target there must instead be arbitrarily late transitions
from a prime-power gcd to a gcd with two or more prime factors. The remaining
surjectivity question starts at three distinct prime factors.
-/

namespace ParallelA256224

open OMA.S_oeis_a256224

theorem yellowstone_facts :
    (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = a j → i = j) ∧
    (∀ p : ℕ, p.Prime → ∀ B : ℕ, ∃ n > B,p ∣ a n) ∧
    (∀ p : ℕ, p.Prime → ∀ e : ℕ, ∃ n : ℕ, 1 ≤ n ∧ a n = p^e) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → ∀ e d : ℕ, ∃ n : ℕ, 1 ≤ n ∧ a n = p^e*q^d) ∧
    (∀ m : ℕ, 0 < m → m.primeFactors.card ≤ 2 → ∃ n : ℕ, 1 ≤ n ∧ a n = m) ∧
    (∀ m : ℕ, 1 < m → (∀ n ≥ 1,a n ≠ m) → ∀ B : ℕ, ∃ n > B,
        IsPrimePow (Nat.gcd (a n) m) ∧ ¬(a (n+1)).Coprime m ∧ ¬IsPrimePow (Nat.gcd (a (n+1)) m)) := by
  classical
  have adm_nonempty (L : List ℕ) (hy : 2 ≤ L.getD 1 0)
      (hxy : Nat.gcd (L.getD 0 0) (L.getD 1 0) = 1) :
      {m : ℕ | m ∉ L ∧ IsPrimePow (Nat.gcd (L.getD 1 0) m) ∧
        Nat.gcd (L.getD 0 0) m = 1}.Nonempty := by
    set x := L.getD 0 0
    set y := L.getD 1 0
    obtain ⟨q, hq, hqy⟩ := Nat.exists_prime_and_dvd (show y ≠ 1 by omega)
    have hqx : ¬ q ∣ x := by
      intro hqx
      have := Nat.dvd_gcd hqx hqy
      rw [hxy] at this
      exact hq.not_dvd_one this
    set E := L.sum + 1 with hE
    refine ⟨q ^ E, ?_, ?_, ?_⟩
    · intro hmem
      have h1 := List.le_sum_of_mem hmem
      have h2 : E < q ^ E := Nat.lt_pow_self hq.one_lt
      omega
    · obtain ⟨j, hj, hjd⟩ := (Nat.dvd_prime_pow hq).mp (Nat.gcd_dvd_right y (q ^ E))
      have hj0 : 0 < j := by
        rcases Nat.eq_zero_or_pos j with h | h
        · exfalso
          rw [h, pow_zero] at hjd
          have := Nat.dvd_gcd hqy (dvd_pow_self q (show E ≠ 0 by omega))
          rw [hjd] at this
          exact hq.not_dvd_one this
        · exact h
      rw [hjd]
      exact ⟨q, j, hq.prime, hj0, rfl⟩
    · exact Nat.Coprime.pow_right E ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqx).symm

  have f_succ (k : ℕ) : f (k + 1) =
      sInf {m : ℕ | m ∉ f k ∧ IsPrimePow (Nat.gcd ((f k).getD 1 0) m) ∧
        Nat.gcd ((f k).getD 0 0) m = 1} :: f k := rfl

  have inv (k : ℕ) : (f k).Nodup ∧ (∀ z ∈ f k, 1 ≤ z) ∧ 1 ∈ f k ∧ (f k).length = k + 3 ∧
      2 ≤ (f k).getD 0 0 ∧ 2 ≤ (f k).getD 1 0 ∧ Nat.gcd ((f k).getD 0 0) ((f k).getD 1 0) = 1 := by
    induction k with
    | zero => refine ⟨by decide, by decide, by decide, rfl, by decide, by decide, by decide⟩
    | succ k ih =>
      obtain ⟨hnd, hpos, h1, hlen, hx, hy, hxy⟩ := ih
      have hs := Nat.sInf_mem (adm_nonempty (f k) hy hxy)
      rw [f_succ]
      set m := sInf {m : ℕ | m ∉ f k ∧ IsPrimePow (Nat.gcd ((f k).getD 1 0) m) ∧
        Nat.gcd ((f k).getD 0 0) m = 1} with hm
      obtain ⟨hmL, _, hmx⟩ := hs
      have hm2 : 2 ≤ m := by
        rcases Nat.lt_or_ge m 2 with h | h
        · exfalso
          interval_cases m
          · rw [Nat.gcd_zero_right] at hmx
            omega
          · exact hmL h1
        · exact h
      refine ⟨List.nodup_cons.mpr ⟨hmL, hnd⟩, ?_, List.mem_cons_of_mem _ h1, ?_, ?_, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · omega
        · exact hpos z hz
      · rw [List.length_cons, hlen]
      · simpa using hm2
      · simpa using hx
      · simp only [List.getD_cons_zero, List.getD_cons_succ]
        rw [Nat.gcd_comm]
        exact hmx

  let v (i : ℕ) : ℕ := match i with
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | k+3 => (f (k+1)).headD 0

  let rule (x y m : ℕ) : Prop := IsPrimePow (Nat.gcd x m) ∧ y.Coprime m

  let unused (n m : ℕ) : Prop := ∀ i < n, v i ≠ m

  have history (k : ℕ) : (f k).reverse=(List.range (k+3)).map v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [f_succ,List.reverse_cons,ih,show k+1+3=(k+3)+1 by omega,(List.range_succ : List.range (k+3+1) = _),List.map_append]
      rfl

  have original (i : ℕ) : a (i+1)=v i := by
    unfold a
    rw [history,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp;omega)]
    simp

  have earlier (k m : ℕ) : m ∉ f k ↔ unused (k+3) m := by
    have eq : m ∈ f k ↔ ∃ i < k+3,v i=m := by
      rw [←List.mem_reverse,history,List.mem_map];simp only [List.mem_range]
    unfold unused
    rw [eq];push Not;rfl

  have shape (k : ℕ) : ∃ l,f k=v (k+2)::v (k+1)::l := by
    induction k with
    | zero => exact ⟨[1],rfl⟩
    | succ k ih =>
      obtain ⟨l,hl⟩:=ih
      exact ⟨v (k+1)::l,by change v (k+3)::f k = v (k+3)::v (k+2)::v (k+1)::l;rw [hl]⟩

  have greedy (k : ℕ) : (rule (v (k+1)) (v (k+2)) (v (k+3)) ∧ unused (k+3) (v (k+3))) ∧
      ∀ m,rule (v (k+1)) (v (k+2)) m → unused (k+3) m → v (k+3) ≤ m := by
    let S := {m : ℕ | m ∉ f k ∧ IsPrimePow (Nat.gcd ((f k).getD 1 0) m) ∧ Nat.gcd ((f k).getD 0 0) m=1}
    have h : S.Nonempty:=adm_nonempty _ (inv k).2.2.2.2.2.1 (inv k).2.2.2.2.2.2
    have eq : v (k+3)=sInf S := rfl
    have ef (m : ℕ) : m ∈ S ↔ unused (k+3) m ∧ rule (v (k+1)) (v (k+2)) m := by
      change (_ ∧ _ ∧ _) ↔ _
      rw [earlier]
      obtain ⟨l,hl⟩:=shape k
      rw [hl];rfl
    have hx := (ef _).mp (Nat.sInf_mem h)
    rw [eq]
    exact ⟨⟨hx.2,hx.1⟩,fun m r u => Nat.sInf_le ((ef _).mpr ⟨u,r⟩)⟩

  have positive (i : ℕ) : 0<v i := by
    have h : v i ∈ f i := by rw [←List.mem_reverse,history,List.mem_map];exact ⟨i,List.mem_range.mpr (by omega),rfl⟩
    exact (inv i).2.1 _ h

  have adjacent (i : ℕ) : (v i).Coprime (v (i+1)) := by
    rcases i with _|i
    · decide
    rcases i with _|i
    · decide
    exact (greedy i).1.1.2

  have v_inj : Function.Injective v := by
    intro i j h
    let k:=max i j
    have nd := List.nodup_reverse.mpr (inv k).1
    rw [history,List.nodup_map_iff_inj_on List.nodup_range] at nd
    exact nd i (List.mem_range.mpr (by dsimp [k];omega)) j (List.mem_range.mpr (by dsimp [k];omega)) h

  have large (B : ℕ) : ∃ K, ∀ n ≥ K, B < v n := by
    induction B with
    | zero => exact ⟨0,fun i _ => positive i⟩
    | succ B ih =>
      obtain ⟨K,hK⟩ := ih
      rcases Classical.em (∃ j ≥ K,v j=B+1) with h|h
      · obtain ⟨j,hj,eq⟩ := h
        refine ⟨j+1,?_⟩
        intro i hi
        have ne : v i ≠ v j := fun e => (by omega : i ≠ j) (v_inj e)
        have := hK i (by omega)
        omega
      · refine ⟨K,fun i hi => ?_⟩
        have ne : v i ≠ B+1 := fun e => h ⟨i,hi,e⟩
        have := hK i hi
        omega

  have multiple_rule {r x y z : ℕ} (hr : r.Prime) (hd : r ∣ x)
      (xy : x.Coprime y) (zx : z.Coprime x) (zy : z.Coprime y) : rule x y (z*r) := by
    refine ⟨?_,zy.symm.mul_right ((xy.coprime_dvd_left hd).symm)⟩
    rw [Nat.gcd_comm,Nat.gcd_mul_of_coprime_of_dvd zx hd];exact hr.isPrimePow

  have common (k : ℕ) : ∃ r : ℕ,r.Prime ∧ r ∣ v (k+1) ∧ r ∣ v (k+3) :=
    Nat.Prime.not_coprime_iff_dvd.mp (greedy k).1.1.1.ne_one

  have large_prime_divisor (B : ℕ) : ∃ p ≥ B,p.Prime ∧ ∃ i,p ∣ v i := by
    by_contra! h
    obtain ⟨q,hq,primeq⟩:=Nat.exists_infinite_primes B
    have never (i) := h q hq primeq i
    obtain ⟨k,hk⟩:=large (q*q)
    obtain ⟨r,hr,rx,rz⟩:=common k
    have lt : r<q := by by_contra! hn; exact h r (by omega) hr _ rx
    have elig:=multiple_rule hr rx (adjacent (k+1)) (primeq.coprime_iff_not_dvd.mpr (never _))
      (primeq.coprime_iff_not_dvd.mpr (never _))
    have b:=(greedy k).2 _ elig (fun i _ eq => never i (eq ▸ dvd_mul_right q r))
    have b' := Nat.mul_le_mul_left q lt.le
    have z:=hk (k+3) (by omega)
    omega

  have first_birth {q k : ℕ} (hq : q.Prime) (first : ∀ i < k+3,¬q ∣ v i) (born : q ∣ v (k+3)) :
      ∃ r,r.Prime ∧ r ∣ v (k+1) ∧ v (k+3)=q*r := by
    obtain ⟨r,hr,rx,rz⟩:=common k
    have qx := first (k+1) (by omega)
    have qy := first (k+2) (by omega)
    have b := (greedy k).2 _ (multiple_rule hr rx (adjacent (k+1))
      (hq.coprime_iff_not_dvd.mpr qx) (hq.coprime_iff_not_dvd.mpr qy))
      (fun i hi eq => first i hi (eq ▸ dvd_mul_right q r))
    have co : q.Coprime r := hq.coprime_iff_not_dvd.mpr (fun d => qx (d.trans rx))
    exact ⟨r,hr,rx,le_antisymm b (Nat.le_of_dvd (positive (k+3)) (co.mul_dvd_of_dvd_of_dvd born rz))⟩

  have recurs {p : ℕ} (hp : p.Prime) (u : ℕ) : ∃ n ≥ u,p ∣ v n := by
    classical
    by_contra! late
    let M:=(Finset.range (u+3)).sup v
    let d:=p^(M+1)
    have big : M<d := by dsimp [d];exact Nat.lt_trans (by omega : M<M+1) (Nat.lt_pow_self hp.one_lt)
    have pd : p ∣ d := dvd_pow_self _ (by omega : M+1≠0)
    obtain ⟨q,hq,primeq,hit⟩:=large_prime_divisor (d+1)
    let j:=Nat.find hit
    have hj : q ∣ v j:=Nat.find_spec hit
    have earlierq : ∀ i < j,¬q ∣ v i:=fun i hi => Nat.find_min hit hi
    have range : u+3 ≤ j := by
      by_contra! lo
      have b : v j ≤ M := Finset.le_sup (Finset.mem_range.mpr lo)
      have c:=Nat.le_of_dvd (positive j) hj
      omega
    obtain ⟨k,hk⟩ : ∃ k,j=k+3 := ⟨j-3,by omega⟩
    rw [hk] at hj earlierq range
    obtain ⟨r,hr,rx,eq⟩:=first_birth primeq earlierq hj
    have dc (i : ℕ) (hi : u ≤ i) : d.Coprime (v i) := (hp.coprime_iff_not_dvd.mpr (late i hi)).pow_left _
    have elig:=multiple_rule hr rx (adjacent (k+1)) (dc _ (by omega)) (dc _ (by omega))
    have un : unused (k+3) (d*r) := by
      intro i _ e
      by_cases lo : i<u
      · have b : v i ≤ M := Finset.le_sup (Finset.mem_range.mpr (by omega))
        have c:=Nat.le_mul_of_pos_right d hr.pos
        omega
      · exact late i (by omega) (e ▸ pd.trans (dvd_mul_right d r))
    have bound := (greedy k).2 _ elig un
    rw [eq] at bound
    have c:=Nat.le_of_mul_le_mul_right bound hr.pos
    omega

  have prime_power_hit {p : ℕ} (hp : p.Prime) (e : ℕ) : ∃ n,v n=p^e := by
    by_cases e0 : e=0
    · exact ⟨0,by simp [e0,v]⟩
    by_contra! missing
    obtain ⟨K,hK⟩:=large (p^e)
    obtain ⟨i,hi,hpdiv⟩:=recurs hp (K+1)
    obtain ⟨k,rfl⟩ : ∃ k,i=k+1:=⟨i-1,by omega⟩
    have xy:=adjacent (k+1)
    have py := xy.coprime_dvd_left hpdiv
    have dd := Nat.dvd_gcd hpdiv (dvd_pow_self p e0)
    have nz : Nat.gcd (v (k+1)) (p^e) ≠ 1 := fun h => hp.not_dvd_one (h ▸ dd)
    have pp:= (hp.isPrimePow.pow e0).dvd (Nat.gcd_dvd_right (v (k+1)) (p^e)) nz
    have b:=(greedy k).2 (p^e) ⟨pp,py.symm.pow_right e⟩ (fun i _ => missing i)
    exact (hK (k+3) (by omega)).not_ge b

  have pure_late (p : ℕ) (hp : p.Prime) (K : ℕ) : ∃ n ≥ K,∃ e>0,v n=p^e := by
    let M:=(Finset.range K).sup v
    obtain ⟨i,hi⟩:=prime_power_hit hp (M+1)
    refine ⟨i,?_,M+1,by omega,hi⟩
    by_contra! lo
    have b : v i ≤ M:=Finset.le_sup (Finset.mem_range.mpr lo)
    have g:=Nat.lt_pow_self (n:=M+1) hp.one_lt
    omega

  have pure_gcd {p q x e d : ℕ} (hp : p.Prime) (hq : q.Prime)
      (he : e≠0) (hit : p ∣ x) (miss : ¬q ∣ x) : IsPrimePow (Nat.gcd x (p^e*q^d)) := by
    let g:=Nat.gcd x (p^e*q^d)
    have gx : g ∣ x:=Nat.gcd_dvd_left _ _
    have gm : g ∣ p^e*q^d:=Nat.gcd_dvd_right _ _
    have pg : p ∣ g:=Nat.dvd_gcd hit ((dvd_pow_self p he).trans (dvd_mul_right _ _))
    have cg : g.Coprime (q^d) := ((hq.coprime_iff_not_dvd.mpr miss).symm.coprime_dvd_left gx).pow_right _
    exact (hp.isPrimePow.pow he).dvd (cg.dvd_of_dvd_mul_right gm) (fun h => hp.not_dvd_one (h ▸ pg))

  have two_prime_hit {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (e d : ℕ) : ∃ n,v n=p^e*q^d := by
    by_cases same : p=q
    · subst q;rw [←pow_add];exact prime_power_hit hp _
    by_cases he : e=0
    · simpa [he] using prime_power_hit hq d
    by_cases hd : d=0
    · simpa [hd] using prime_power_hit hp e
    by_contra! absent
    obtain ⟨K,hK⟩:=large (p^e*q^d)
    let single (i : ℕ):= (p ∣ v i ∧ ¬q ∣ v i) ∨ (q ∣ v i ∧ ¬p ∣ v i)
    have propagate (i : ℕ) (hi : K+1 ≤ i) (h : single i) : single (i+1) := by
      obtain ⟨k,rfl⟩ : ∃ k,i=k+1:=⟨i-1,by omega⟩
      have xy:=adjacent (k+1)
      have gm : IsPrimePow (Nat.gcd (v (k+1)) (p^e*q^d)) := by
        rcases h with h|h
        · exact pure_gcd hp hq he h.1 h.2
        · rw [Nat.mul_comm];exact pure_gcd hq hp hd h.1 h.2
      have cover : p ∣ v (k+2) ∨ q ∣ v (k+2) := by
        by_contra! no
        have co:=((hp.coprime_iff_not_dvd.mpr no.1).symm.pow_right e).mul_right
          ((hq.coprime_iff_not_dvd.mpr no.2).symm.pow_right d)
        have a:=(greedy k).2 _ ⟨gm,co⟩ (fun i _ => absent i)
        exact (hK (k+3) (by omega)).not_ge a
      rcases h with h|h
      · have py:= hp.coprime_iff_not_dvd.mp (xy.coprime_dvd_left h.1)
        exact Or.inr ⟨cover.resolve_left py,py⟩
      · have qy:= hq.coprime_iff_not_dvd.mp (xy.coprime_dvd_left h.1)
        exact Or.inl ⟨cover.resolve_right qy,qy⟩
    obtain ⟨i,hi,k,hk,eq⟩:=pure_late p hp (K+1)
    have seed : single i := Or.inl ⟨eq ▸ dvd_pow_self p hk.ne',fun z => same ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow (eq ▸ z))).symm⟩
    have stays (j : ℕ) (le : i ≤ j) : single j := by
      induction j,le using Nat.le_induction with
      | base => exact seed
      | succ j hj ih => exact propagate j (by omega) ih
    obtain ⟨r,hr,prime⟩:=Nat.exists_infinite_primes (max p q+1)
    obtain ⟨j,hj,l,hl,eqr⟩:=pure_late r prime i
    rcases stays j hj with a|a
    · have same' := (Nat.prime_dvd_prime_iff_eq hp prime).mp (hp.dvd_of_dvd_pow (eqr ▸ a.1))
      omega
    · have same' := (Nat.prime_dvd_prime_iff_eq hq prime).mp (hq.dvd_of_dvd_pow (eqr ▸ a.1))
      omega

  have two_support (m : ℕ) (hm : 0 < m) (small : m.primeFactors.card ≤ 2) : ∃ n,v n=m := by
    have product := Nat.prod_primeFactors_pow_factorization hm.ne'
    rcases Nat.eq_zero_or_pos m.primeFactors.card with z|z
    · rw [Finset.card_eq_zero.mp z] at product
      exact ⟨0,by simpa [v] using product.symm⟩
    by_cases one : m.primeFactors.card=1
    · obtain ⟨p,sp⟩:=Finset.card_eq_one.mp one
      have hp:=Nat.prime_of_mem_primeFactors (show p∈m.primeFactors by simp [sp])
      rw [sp,Finset.prod_singleton] at product
      simpa only [←product] using prime_power_hit hp (m.factorization p)
    · obtain ⟨p,q,pq,sp⟩:=Finset.card_eq_two.mp (show m.primeFactors.card=2 by omega)
      have hp:=Nat.prime_of_mem_primeFactors (show p∈m.primeFactors by simp [sp])
      have hq:=Nat.prime_of_mem_primeFactors (show q∈m.primeFactors by simp [sp])
      rw [sp,Finset.prod_pair pq] at product
      simpa only [←product] using two_prime_hit hp hq (m.factorization p) (m.factorization q)

  have transitions {m : ℕ} (hm : 1 < m) (miss : ∀ n,v n≠m) (u : ℕ) :
      ∃ n ≥ u,IsPrimePow (Nat.gcd (v n) m) ∧ ¬(v (n+1)).Coprime m ∧ ¬IsPrimePow (Nat.gcd (v (n+1)) m) := by
    classical
    obtain ⟨K,late⟩:=large m
    obtain ⟨p,hp,pm⟩:=Nat.exists_prime_and_dvd (show m≠1 by omega)
    obtain ⟨i,hi,e,he,eq⟩:=pure_late p hp (max u K+1)
    have seed : IsPrimePow (Nat.gcd (v i) m) := by
      rw [eq]
      have d:=Nat.dvd_gcd (dvd_pow_self p he.ne') pm
      exact (hp.isPrimePow.pow he.ne').dvd (Nat.gcd_dvd_left _ _) (fun h => hp.not_dvd_one (h ▸ d))
    let P := fun j => IsPrimePow (Nat.gcd (v j) m)
    have stops : ∃ j ≥ i,¬P j := by
      obtain ⟨r,hr,prime⟩:=Nat.exists_infinite_primes (m+1)
      obtain ⟨j,hj,e,_,z⟩:=pure_late r prime i
      have co:= (prime.coprime_iff_not_dvd.mpr (fun d => (Nat.le_of_dvd (by omega : 0 < m) d).not_gt (by omega : m < r))).pow_left e
      refine ⟨j,hj,?_⟩
      dsimp [P];rw [z,co.gcd_eq_one];exact not_isPrimePow_one
    let j:=Nat.find stops
    have stop:=Nat.find_spec stops
    change i ≤ j ∧ ¬P j at stop
    have gt : i<j := by
      by_contra! h
      have e : i=j := by omega
      exact stop.2 (e ▸ seed)
    obtain ⟨k,hk⟩ : ∃ k,j=k+2:=⟨j-2,by omega⟩
    have active : P (k+1) := by
      by_contra hn
      exact Nat.find_min stops (show k+1<j by omega) ⟨by omega,hn⟩
    refine ⟨k+1,by omega,active,?_,by simpa [hk] using stop.2⟩
    intro co
    have b:=(greedy k).2 _ ⟨active,co⟩ (fun i _ => miss i)
    exact (late (k+3) (by omega)).not_ge b
  exact ⟨by
    intro i j hi hj e
    obtain ⟨k,rfl⟩ : ∃ k,i=k+1:=⟨i-1,by omega⟩
    obtain ⟨l,rfl⟩ : ∃ l,j=l+1:=⟨j-1,by omega⟩
    rw [original,original] at e
    have := v_inj e
    omega,
    by
    intro p hp B
    obtain ⟨n,hn,d⟩:=recurs hp B
    exact ⟨n+1,by omega,(original n) ▸ d⟩,
    by
    intro p hp e
    obtain ⟨n,h⟩:=prime_power_hit hp e
    exact ⟨n+1,by omega,(original n).trans h⟩,
    by
    intro p q hp hq e d
    obtain ⟨n,h⟩:=two_prime_hit hp hq e d
    exact ⟨n+1,by omega,(original n).trans h⟩,
    by
    intro m hm h
    obtain ⟨n,e⟩:=two_support m hm h
    exact ⟨n+1,by omega,(original n).trans e⟩,
    by
    intro m hm missing B
    obtain ⟨n,hn,h⟩:=transitions hm (fun i hi => missing (i+1) (by omega) ((original i).trans hi)) B
    exact ⟨n+1,by omega,by rw [original,original];exact h⟩⟩

theorem construction_injective : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = a j → i = j :=
  yellowstone_facts.1

theorem recurring_prime_divisors : ∀ p : ℕ, p.Prime → ∀ B : ℕ, ∃ n > B,p ∣ a n :=
  yellowstone_facts.2.1

theorem all_prime_powers : ∀ p : ℕ, p.Prime → ∀ e : ℕ, ∃ n : ℕ, 1 ≤ n ∧ a n = p^e :=
  yellowstone_facts.2.2.1

theorem all_two_prime_products : ∀ p q : ℕ, p.Prime → q.Prime → ∀ e d : ℕ, ∃ n : ℕ, 1 ≤ n ∧ a n = p^e*q^d :=
  yellowstone_facts.2.2.2.1

theorem two_prime_coverage : ∀ m : ℕ, 0 < m → m.primeFactors.card ≤ 2 → ∃ n : ℕ, 1 ≤ n ∧ a n = m :=
  yellowstone_facts.2.2.2.2.1

theorem obstruction_transitions : ∀ m : ℕ, 1 < m → (∀ n ≥ 1,a n ≠ m) → ∀ B : ℕ, ∃ n > B,
    IsPrimePow (Nat.gcd (a n) m) ∧ ¬(a (n+1)).Coprime m ∧ ¬IsPrimePow (Nat.gcd (a (n+1)) m) :=
  yellowstone_facts.2.2.2.2.2

end ParallelA256224

namespace OMA.R_oeis_a256224_R2

open OMA.S_oeis_a256224 ParallelA256224

/-- Every positive integer with exactly three distinct prime factors occurs. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m.primeFactors.card = 3 → ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- Every positive integer with at least four distinct prime factors occurs. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → 4 ≤ m.primeFactors.card → ∃ n : ℕ, 1 ≤ n ∧ a n = m

theorem necessary (h : type_of% @OMA.S_oeis_a256224.main) : H1 ∧ H2 :=
  ⟨fun m hm _ => h.1 m hm, fun m hm _ => h.1 m hm⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256224.main := by
  intro triples four
  refine ⟨?_,construction_injective⟩
  intro m hm
  by_cases small : m.primeFactors.card ≤ 2
  · exact two_prime_coverage m hm small
  by_cases three : m.primeFactors.card = 3
  · exact triples m hm three
  exact four m hm (by omega)

end OMA.R_oeis_a256224_R2
