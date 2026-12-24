import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R1_H1_R1


/-! An odd repeated receiver of size r carries a large factor of its unitary
sum away from both 2 and 3. In a chain of repeated receivers, every edge
with a unique supplier strictly decreases the whole prime power. The first
hypothesis packages the resulting finite descent with an explicit iterated
bound. The remaining cases concern a simple exit outside the occupied
prefix, or a repeated exit with two distinct suppliers. Both exits are
reached from the specified base-three Wieferich receiver along unique-source
edges, possibly with a path of length zero before the final edge. This
strengthens the isolated/additional-donor split in our earlier note.
Credit: @sarrazola. The component identity and the uniqueness of simple
suppliers come from the merged reductions imported by the target. -/
namespace Gap69942

theorem rank_lift {r e : ℕ} (hr : r.Prime) (hr3 : 3<r) (he : 0<e)
    (horder : 2*e ∣ r-1) (hdiv : r ∣ 3^e+1) :
    emultiplicity r (3^(r-1)-1) = emultiplicity r (3^e+1) := by
  obtain ⟨k,hk⟩ := horder
  have hk0 : 0<k := by
    by_contra! h
    have hz : k=0 := by omega
    rw [hz,mul_zero] at hk
    omega
  have hkD : k ∣ r-1 := ⟨2*e,by simpa only [mul_comm k] using hk⟩
  have hklt : k<r := by
    have h := Nat.le_of_dvd (show 0<r-1 by omega) hkD
    omega
  have hkr : ¬r∣k := Nat.not_dvd_of_pos_of_lt hk0 hklt
  let x := 3^e
  have hxpos : 0<x := pow_pos (by decide : 0<(3:ℕ)) e
  have hxplus : r ∣ x+1 := hdiv
  have hminus : ¬r ∣ x-1 := by
    intro h
    have h2 := Nat.dvd_sub hxplus h
    rw [show x+1-(x-1)=2 by omega] at h2
    have := Nat.le_of_dvd (by decide : 0<2) h2
    omega
  have hsplit : x^2-1=(x+1)*(x-1) := by
    change x^2 - (1:ℕ)^2 = (x+1)*(x-1)
    rw [Nat.sq_sub_sq]
  have hd : r ∣ x^2-1 := hsplit.symm ▸ hxplus.mul_right (x-1)
  have hx : ¬r∣x^2 := by
    intro h
    have h3 := hr.dvd_of_dvd_pow (hr.dvd_of_dvd_pow h : r ∣ 3^e)
    have := Nat.le_of_dvd (by decide : 0<3) h3
    omega
  have hLTE := Nat.emultiplicity_pow_sub_pow hr (hr.odd_of_ne_two (by omega))
    (x:=x^2) (y:=1) hd hx k
  rw [one_pow,emultiplicity_eq_zero.mpr hkr,add_zero,hsplit,
    emultiplicity_mul hr.prime,emultiplicity_eq_zero.mpr hminus,add_zero] at hLTE
  have hexp : r-1=e*2*k := by simpa only [Nat.mul_comm 2 e] using hk
  have hpow : 3^(r-1)=(x^2)^k := by rw [hexp,pow_mul,pow_mul]
  rw [hpow]
  exact hLTE

end Gap69942

namespace RankLedger
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem exact_ledger {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (hr3 : 3 < r) (h3 : 3 ∈ n.primeFactors)
    (lifted : emultiplicity r (3^(r-1)-1) =
      emultiplicity r (3^n.factorization 3+1)) :
    emultiplicity r n = emultiplicity r (3^(r-1)-1) +
      emultiplicity r (∏ p ∈ n.primeFactors.erase 3, (1+p^n.factorization p)) := by
  classical
  have nr : ¬r∣2 := fun hd => (by omega : ¬r≤2) (Nat.le_of_dvd (by decide) hd)
  have eq := prod_eq_two_mul hn
  rw [← Finset.mul_prod_erase _ _ h3] at eq
  have eh := congrArg (emultiplicity r) eq
  rw [emultiplicity_mul hr.prime,emultiplicity_mul hr.prime,
    emultiplicity_eq_zero.mpr nr,zero_add] at eh
  rw [lifted,add_comm (3^n.factorization 3) 1]
  exact eh.symm
end RankLedger

namespace AllDonorValuations
/-- At an odd receiver, the valuation contributed by each active donor is the
Fermat valuation of its base plus the valuation of its exponent. Compare the
two LTE evaluations at the common exponent 2a(r-1). -/
theorem donor_lift {s a r : ℕ} (hs : 2 ≤ s) (ha : 0<a) (pr : r.Prime) (hr : 2<r)
    (hit : r ∣ 1+s^a) :
    emultiplicity r (1+s^a) = emultiplicity r (s^(r-1)-1) + emultiplicity r a := by
  let _ : Fact r.Prime := ⟨pr⟩
  let x := s^a
  have hx : 0 < x := pow_pos (by omega : 0 < s) a
  have plus : r ∣ x+1 := by simpa only [x,add_comm] using hit
  have notx : ¬ r ∣ x := by
    intro h
    exact pr.not_dvd_one ((Nat.dvd_add_iff_right h).mpr plus)
  have nots : ¬ r ∣ s := fun h => notx (dvd_pow h ha.ne')
  have minus : ¬r ∣ x-1 := by
    intro h
    have two := Nat.dvd_sub plus h
    rw [show x+1-(x-1)=2 by omega] at two
    exact (not_le_of_gt hr) (Nat.le_of_dvd (by decide) two)
  have split : x^2-1=(x+1)*(x-1) := by
    change x^2-(1:ℕ)^2=_; rw [Nat.sq_sub_sq]
  have nz : (s : ZMod r) ≠ 0 := fun h => nots ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have fer : r ∣ s^(r-1)-1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega : 0 < s)),Nat.cast_pow,Nat.cast_one,
      ZMod.pow_card_sub_one_eq_one nz,sub_self]
  have odd := pr.odd_of_ne_two (by omega)
  have n2 : ¬r ∣ 2 := fun h => (not_le_of_gt hr) (Nat.le_of_dvd (by decide) h)
  have nr : ¬r ∣ r-1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have h1 := Nat.emultiplicity_pow_sub_pow pr odd (x:=x^2) (y:=1)
    (split.symm ▸ plus.mul_right (x-1)) (fun h => notx (pr.dvd_of_dvd_pow h)) (r-1)
  have h2 := Nat.emultiplicity_pow_sub_pow pr odd (x:=s^(r-1)) (y:=1) fer
    (fun h => nots (pr.dvd_of_dvd_pow h)) (2*a)
  rw [one_pow,emultiplicity_eq_zero.mpr nr,add_zero,split,emultiplicity_mul pr.prime,
    emultiplicity_eq_zero.mpr minus,add_zero] at h1
  rw [one_pow,emultiplicity_mul pr.prime,emultiplicity_eq_zero.mpr n2,zero_add] at h2
  have eq : (x^2)^(r-1) = (s^(r-1))^(2*a) := by
    dsimp [x]; simp only [← pow_mul]; congr 1; ring
  rw [eq] at h1
  simpa only [x, Nat.add_comm 1] using h1.symm.trans h2

end AllDonorValuations

namespace AllDonorValuations
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem sum_at_receiver {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pr : r.Prime) (hr : 2<r) :
    emultiplicity r n = ∑ s ∈ n.primeFactors.filter (fun s => r ∣ 1+s^n.factorization s),
      (emultiplicity r (s^(r-1)-1) + emultiplicity r (n.factorization s)) := by
  classical
  have h := congrArg (emultiplicity r) (prod_eq_two_mul hn)
  rw [Finset.emultiplicity_prod pr.prime,emultiplicity_mul pr.prime,
    emultiplicity_eq_zero.mpr (show ¬r ∣ 2 from fun hd => (not_le_of_gt hr) (Nat.le_of_dvd (by decide) hd)),zero_add] at h
  rw [← h,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s hs
  have p := Nat.mem_primeFactors.mp hs
  by_cases hd : r ∣ 1+s^n.factorization s
  · rw [if_pos hd]
    exact donor_lift p.1.two_le (p.1.factorization_pos_of_dvd hn.2.ne' p.2.1) pr hr hd
  · rw [if_neg hd]
    exact emultiplicity_eq_zero.mpr hd

theorem sum_at_terminal {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pr : r.Prime) (hr : 2<r) (endpt : ∀ s ∈ n.primeFactors, ¬r ∣ n.factorization s) :
    emultiplicity r n = ∑ s ∈ n.primeFactors.filter (fun s => r ∣ 1+s^n.factorization s),
      emultiplicity r (s^(r-1)-1) := by
  rw [sum_at_receiver hn pr hr]
  apply Finset.sum_congr rfl
  intro s hs
  rw [emultiplicity_eq_zero.mpr (endpt s (Finset.mem_filter.mp hs).1),add_zero]

end AllDonorValuations
namespace AllDonorValuations
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

/-- A simple odd receiver forces a non-Wieferich base and an exponent
coprime to its receiving prime. -/
theorem simple_constraints {n c t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (cn : c∈n.primeFactors) (tn : t∈n.primeFactors) (gt : 2<t)
    (hit : t∣1+c^n.factorization c) (one : n.factorization t=1) :
    ¬t^2∣c^(t-1)-1 ∧ ¬t∣n.factorization c := by
  have pt := Nat.prime_of_mem_primeFactors tn
  have pc := Nat.prime_of_mem_primeFactors cn
  have pos := pc.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors cn)
  have comp : 1+c^n.factorization c ∣ 2*n := by
    rw [←prod_eq_two_mul hn]; exact Finset.dvd_prod_of_mem _ cn
  have sq : ¬t^2∣1+c^n.factorization c := by
    intro hd
    have cop := Nat.coprime_two_right.mpr (pt.odd_of_ne_two (by omega))
    have dd := (cop.pow_left 2).dvd_of_dvd_mul_left (hd.trans comp)
    have := (pt.pow_dvd_iff_le_factorization hn.2.ne').mp dd
    omega
  have low := emultiplicity_lt_iff_not_dvd.mpr sq
  have ledger := donor_lift pc.two_le pos pt gt hit
  rw [ledger] at low
  have notc : ¬t∣c := fun d => pt.not_dvd_one
    ((Nat.dvd_add_iff_left (dvd_pow d pos.ne')).mpr hit)
  let _ : Fact t.Prime := ⟨pt⟩
  have nz : (c:ZMod t)≠0 := fun h => notc ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have fer : t∣c^(t-1)-1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (Nat.one_le_pow _ _ pc.pos),Nat.cast_pow,Nat.cast_one,
      ZMod.pow_card_sub_one_eq_one nz,sub_self]
  have unit (a : ℕ) (ha : t∣a) : (1:ℕ∞) ≤ emultiplicity t a := by
    simpa using (pow_dvd_iff_le_emultiplicity (a:=t) (b:=a) (k:=1)).mp (by simpa using ha)
  constructor
  · intro ww
    have bound := le_emultiplicity_of_pow_dvd ww
    exact (not_le_of_gt low) (bound.trans le_self_add)
  · intro d
    have bound := add_le_add (unit _ fer) (unit _ d)
    rw [one_add_one_eq_two] at bound
    exact (not_le_of_gt low) bound
end AllDonorValuations

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R1_H1_R1_H1_R1

/-- A repeated component leads along unique-source edges to a simple or multiply supplied exit, with an explicit bound on the starting power. -/
def H1 : Prop :=
  ∀ n r B W : ℕ, Erdos1052.IsUnitaryPerfect n → r∈n.primeFactors →
    3<r → 2≤n.factorization r →
    (n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)).card≤B →
    ((n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)).filter (fun z => ∀ c∈n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1), ¬c∣z+1)).card≤W →
    ∃ c∈n.primeFactors, 3<c ∧ 2≤n.factorization c ∧ Relation.ReflTransGen (fun x y : ℕ => y∈n.primeFactors ∧ 3<y ∧ 2≤n.factorization y ∧ y∣1+x^n.factorization x ∧ (∀ s∈n.primeFactors, s≠x → ¬y∣1+s^n.factorization s)) r c ∧
      ∃ t∈n.primeFactors, 3<t ∧ t∣1+c^n.factorization c ∧
        r^n.factorization r ≤ (fun y : ℕ => (4*y^(B+W+1))^2)^[B] (t^n.factorization t+5) ∧ (n.factorization t=1 ∨ ∃ s∈n.primeFactors, s≠c ∧ t∣1+s^n.factorization s)

/-- Bound the cofactor at an extremal simple exit. The terminal prime cannot occur in the occupied prefix. -/
def H2 : Prop :=
  ∀ (q B W : ℕ) (f m : ℕ → ℕ) (M : ℕ), StrictMono f → (∀ j, (f j).Prime) →
    (∀ j, f (j+1)+1 = m j*f j) → (∀ j, m j ≤ M) →
    (∀ i j, f i ∣ f (j+1)+1 → i=j) →
    (∀ N : ℕ, ∃ j ≥ N, 8 ≤ m j) →
    (∀ N : ℕ, ∃ j ≥ N, 3 ∣ m j) →
    ∃ k A T : ℕ, ∀ n : ℕ,
      let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
      let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
      let L := P.filter (fun z => ∀ c∈P, ¬c∣z+1)
      let U := L.filter (fun z => z≤10000*(W+1))
      Erdos1052.IsUnitaryPerfect n → 3∈S → q∈S → q≠3 → S.card≤B →
      L.card ≤ W → (5≤U.card ∧ (5∈U ∨ 7≤U.card) ∧ (7∈U ∨ 6≤U.card)) → A < n.factorization 2 → (∀ j≤k, f j∈P) →
      ∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), ∀ u r : ℕ, Odd u → n.factorization 3=d*u →
      r.Prime → max (10001*(W+1)) (max M q) < r → orderOf (3:ZMod r) = 2*n.factorization 3 →
      r∣1+3^n.factorization 3 →
      (u.divisors.erase 1).card + (3^d+1).primeFactors.card ≤ B+W+1 → 3≤S.card → r∈S → r^2∣3^(r-1)-1 → emultiplicity r n = emultiplicity r (3^(r-1)-1) + emultiplicity r (∏ s ∈ n.primeFactors.erase 3, (1+s^n.factorization s)) →
    (∃ c∈n.primeFactors, 3<c ∧ 2≤n.factorization c ∧ Relation.ReflTransGen (fun x y : ℕ => y∈n.primeFactors ∧ 3<y ∧ 2≤n.factorization y ∧ y∣1+x^n.factorization x ∧ (∀ s∈n.primeFactors, s≠x → ¬y∣1+s^n.factorization s)) r c ∧
      ∃ t∈n.primeFactors, 3<t ∧ t∣1+c^n.factorization c ∧
        r^n.factorization r ≤ (fun y : ℕ => (4*y^(B+W+1))^2)^[B] (t^n.factorization t+5) ∧ n.factorization t=1 ∧ ¬t^2∣c^(t-1)-1 ∧ ¬t∣n.factorization c ∧
        (∀ s∈n.primeFactors, t∣1+s^n.factorization s → s=c) ∧
        (∀ j<k, t≠f j)) → ∀ p∈u.primeFactors, p≤T

/-- Bound the cofactor at an extremal collision. The valuation is the sum of the exact contributions of its active donors. -/
def H3 : Prop :=
  ∀ (q B W : ℕ) (f m : ℕ → ℕ) (M : ℕ), StrictMono f → (∀ j, (f j).Prime) →
    (∀ j, f (j+1)+1 = m j*f j) → (∀ j, m j ≤ M) →
    (∀ i j, f i ∣ f (j+1)+1 → i=j) →
    (∀ N : ℕ, ∃ j ≥ N, 8 ≤ m j) →
    (∀ N : ℕ, ∃ j ≥ N, 3 ∣ m j) →
    ∃ k A T : ℕ, ∀ n : ℕ,
      let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
      let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
      let L := P.filter (fun z => ∀ c∈P, ¬c∣z+1)
      let U := L.filter (fun z => z≤10000*(W+1))
      Erdos1052.IsUnitaryPerfect n → 3∈S → q∈S → q≠3 → S.card≤B →
      L.card ≤ W → (5≤U.card ∧ (5∈U ∨ 7≤U.card) ∧ (7∈U ∨ 6≤U.card)) → A < n.factorization 2 → (∀ j≤k, f j∈P) →
      ∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), ∀ u r : ℕ, Odd u → n.factorization 3=d*u →
      r.Prime → max (10001*(W+1)) (max M q) < r → orderOf (3:ZMod r) = 2*n.factorization 3 →
      r∣1+3^n.factorization 3 →
      (u.divisors.erase 1).card + (3^d+1).primeFactors.card ≤ B+W+1 → 3≤S.card → r∈S → r^2∣3^(r-1)-1 → emultiplicity r n = emultiplicity r (3^(r-1)-1) + emultiplicity r (∏ s ∈ n.primeFactors.erase 3, (1+s^n.factorization s)) →
    (∃ c∈n.primeFactors, 3<c ∧ 2≤n.factorization c ∧ Relation.ReflTransGen (fun x y : ℕ => y∈n.primeFactors ∧ 3<y ∧ 2≤n.factorization y ∧ y∣1+x^n.factorization x ∧ (∀ s∈n.primeFactors, s≠x → ¬y∣1+s^n.factorization s)) r c ∧
      ∃ t∈n.primeFactors, 3<t ∧ t∣1+c^n.factorization c ∧
        r^n.factorization r ≤ (fun y : ℕ => (4*y^(B+W+1))^2)^[B] (t^n.factorization t+5) ∧ 2≤n.factorization t ∧
        (∃ s∈n.primeFactors, s≠c ∧ t∣1+s^n.factorization s) ∧
        emultiplicity t n = ∑ s ∈ n.primeFactors.filter (fun s => t∣1+s^n.factorization s),
          (emultiplicity t (s^(t-1)-1) + emultiplicity t (n.factorization s))) → ∀ p∈u.primeFactors, p≤T

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R1_H1_R1.H1 := by
  intro descent simple multiple q B W f m M inc primes edge mult unique large often
  obtain ⟨k,A,T,hi⟩ := simple q B W f m M inc primes edge mult unique large often
  obtain ⟨l,C,V,hx⟩ := multiple q B W f m M inc primes edge mult unique large often
  refine ⟨max k l,max A C,max T V,?_⟩
  intro n
  dsimp only
  intro hn three qin qne cb cw runs ha hp d ds u r odd decomp pr big ord divides budget ssz rin wf p pin
  have h3 := (Finset.mem_filter.mp three).1
  have he := Nat.prime_three.factorization_pos_of_dvd hn.2.ne' (Nat.mem_primeFactors.mp h3).2.1
  have hr : 3<r := by have h := lt_of_le_of_lt (le_max_left _ _) big; omega
  haveI : Fact r.Prime := ⟨pr⟩
  have nz : (3:ZMod r) ≠ 0 := fun h => (by omega : ¬r≤3)
    (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 r).mp h))
  have rank := ord ▸ ZMod.orderOf_dvd_card_sub_one nz
  have lift := Gap69942.rank_lift pr hr he rank (by simpa only [add_comm] using divides)
  have ledger := RankLedger.exact_ledger hn pr hr h3 lift
  obtain ⟨rn,_,many⟩ := Finset.mem_filter.mp rin
  have er : 2≤n.factorization r := by
    have := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors rn); omega
  obtain ⟨c,cn,cg,ce,path,t,tn,tg,td,bd,last⟩ := descent n r B W hn rn hr er cb cw
  rcases last with one | more
  · have supplier (s : ℕ) (sn : s∈n.primeFactors) (sd : t∣1+s^n.factorization s) : s=c :=
      PrimePrefixForest.unique_component hn tn (by omega) one sn cn sd td
    have off (j : ℕ) (hj : j<k) : t≠f j := by
      intro eq
      have hf := Finset.mem_filter.mp (hp (j+1) ((Nat.succ_le_of_lt hj).trans (le_max_left k l)))
      have sdiv : t∣1+f (j+1)^n.factorization (f (j+1)) := by
        rw [hf.2.2,pow_one,add_comm,edge,eq]; exact dvd_mul_left _ _
      have same := supplier (f (j+1)) hf.1 sdiv
      have onej := hf.2.2
      rw [same] at onej
      omega
    obtain ⟨nonwf,notexp⟩ := AllDonorValuations.simple_constraints hn cn tn (by omega) td one
    have endp := hi n hn three qin qne cb cw runs (lt_of_le_of_lt (le_max_left _ _) ha)
      (fun j hj => hp j (le_trans hj (le_max_left _ _))) d ds u r odd decomp pr big ord divides budget ssz
      (Finset.mem_filter.mpr ⟨rn,by omega,many⟩) wf ledger
      ⟨c,cn,cg,ce,path,t,tn,tg,td,bd,one,nonwf,notexp,supplier,off⟩ p pin
    exact endp.trans (le_max_left T V)
  · obtain ⟨s,sn,ne,sd⟩ := more
    have rep : 2≤n.factorization t := by
      have hpos := (Nat.prime_of_mem_primeFactors tn).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors tn)
      by_contra! h
      exact ne (PrimePrefixForest.unique_component hn tn (by omega) (by omega) sn cn sd td)
    have total := AllDonorValuations.sum_at_receiver hn (Nat.prime_of_mem_primeFactors tn) (by omega : 2<t)
    have endp := hx n hn three qin qne cb cw runs (lt_of_le_of_lt (le_max_right _ _) ha)
      (fun j hj => hp j (le_trans hj (le_max_right _ _))) d ds u r odd decomp pr big ord divides budget ssz
      (Finset.mem_filter.mpr ⟨rn,by omega,many⟩) wf ledger
      ⟨c,cn,cg,ce,path,t,tn,tg,td,bd,rep,⟨s,sn,ne,sd⟩,total⟩ p pin
    exact endp.trans (le_max_right T V)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R1_H1_R1_H1_R1
