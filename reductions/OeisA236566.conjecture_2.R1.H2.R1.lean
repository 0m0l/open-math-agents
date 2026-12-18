import OMAReductions.R_OeisA236566_conjecture_2_R1
import Mathlib
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Prime witnesses for A236566. Credit: @ordinarybob. We prove explicit long intervals without bounded witnesses, a logarithmic lower bound on the number of admissible prime indices required by the conjecture, a prime-power progression theorem, and an exact local sieve. -/
/-! Long intervals where every prime witness of size at most B fails. -/
open Finset
namespace OMA.IndexedTwinTail

theorem dvd_interval_lcm {a K : ℕ} (ha : 0 < a) (hK : a ≤ K) : a ∣ Nat.lcmUpto K :=
  Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨ha,hK⟩)

theorem obstruction_blocks (B H : ℕ) :
    let K := 2*(B+H+1)
    let N := 4002*Nat.lcmUpto K
    4000+H < N ∧
    Real.log N ≤ Real.log 4002+(Real.log 4+4)*K ∧
    ∀ i ≤ H, ∀ p q : ℕ, 2 ≤ p → p ≤ B → 2*(N-i)+1=2*p+q → ¬ q.Prime := by
  let K := 2*(B+H+1)
  let L := Nat.lcmUpto K
  let N := 4002*L
  change 4000+H < N ∧ Real.log N ≤ Real.log 4002+(Real.log 4+4)*K ∧ _
  have kpos : 0 < K := by dsimp [K]; omega
  have lpos : 0 < L := Nat.lcmUpto_pos K
  have kle : K ≤ L := Nat.le_of_dvd lpos (dvd_interval_lcm kpos le_rfl)
  have big : 4000+H < N := by dsimp [N,K] at *; omega
  have bound := Chebyshev.psi_le_const_mul_self (x:=(K:ℝ)) (by positivity)
  rw [Chebyshev.psi_eq_log_lcmUpto] at bound
  have realBound : Real.log N ≤ Real.log 4002+(Real.log 4+4)*K := by
    change Real.log ((4002*L:ℕ):ℝ) ≤ _
    rw [Nat.cast_mul,Real.log_mul (by norm_num) (by exact_mod_cast lpos.ne')]
    norm_num only [Nat.cast_ofNat]
    exact add_le_add le_rfl bound
  refine ⟨big,realBound,?_⟩
  intro i hi p q hp pb eq prime
  change 2*(N-i)+1=2*p+q at eq
  let d := 2*(p+i)-1
  have dlo : 2 ≤ d := by dsimp [d]; omega
  have dhi : d ≤ K := by dsimp [d,K]; omega
  have divL : d ∣ L := dvd_interval_lcm (by omega) dhi
  have divN : d ∣ N := dvd_mul_of_dvd_right divL 4002
  have div2N : d ∣ 2*N := dvd_mul_of_dvd_right divN 2
  have qeq : q=2*N-d := by dsimp [d]; omega
  have divq : d ∣ q := by rw [qeq]; exact Nat.dvd_sub div2N (dvd_refl d)
  have dlt : d < q := by dsimp [N,K,d] at *; omega
  rcases (Nat.dvd_prime prime).mp divq with one|same <;> omega

theorem tail_forces_indices
    (tail : ∀ n : ℕ, 4000 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      (Nat.nth Nat.Prime (p+1)+2).Prime ∧ 2*n+1=2*p+q) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ (Nat.nth Nat.Prime (p+1)+2).Prime := by
  let N := 4002*Nat.lcmUpto (2*(B+0+1))
  obtain ⟨big,_,block⟩ := obstruction_blocks B 0
  obtain ⟨p,q,pp,pq,idx,eq⟩ := tail N (by simpa [N] using big)
  refine ⟨p,?_,pp,idx⟩
  by_contra! bad
  exact block 0 le_rfl p q pp.two_le bad (by simpa [N] using eq) pq

theorem tail_forces_twin_primes
    (tail : ∀ n : ℕ, 4000 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      (Nat.nth Nat.Prime (p+1)+2).Prime ∧ 2*n+1=2*p+q) (B : ℕ) :
    ∃ t : ℕ, B < t ∧ t.Prime ∧ (t+2).Prime := by
  obtain ⟨p,gt,_,pt⟩ := tail_forces_indices tail B
  have primeInf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have mono := Nat.nth_strictMono primeInf
  have lower := mono.id_le (p+1)
  change p+1 ≤ Nat.nth Nat.Prime (p+1) at lower
  exact ⟨Nat.nth Nat.Prime (p+1), (show B < p+1 by omega).trans_le lower, Nat.nth_mem_of_infinite primeInf _, pt⟩
end OMA.IndexedTwinTail

/-! Exactly when a list of fixed witnesses succeeds arbitrarily far in an arithmetic progression. -/
namespace OMA.IndexedTwinTail

theorem admissible_three : (3:ℕ).Prime ∧ (Nat.nth Nat.Prime (3+1)+2).Prime := by
  rw [Nat.nth_prime_four_eq_eleven]; decide

theorem admissible_five : (5:ℕ).Prime ∧ (Nat.nth Nat.Prime (5+1)+2).Prime := by
  have e : Nat.nth Nat.Prime 6=17 := Nat.nth_count (by decide : (17:ℕ).Prime)
  rw [show (5:ℕ)+1=6 by decide,e]; decide

theorem admissible_eleven : (11:ℕ).Prime ∧ (Nat.nth Nat.Prime (11+1)+2).Prime := by
  have e : Nat.nth Nat.Prime 12=41 := Nat.nth_count (by decide : (41:ℕ).Prime)
  rw [show (11:ℕ)+1=12 by decide,e]; decide

theorem fixed_list_criterion (r m : ℕ) (hm : 0 < m) (P : Finset ℕ)
    (base : ∀ p ∈ P, p ≤ r) :
    (∀ K : ℕ, ∃ k > K, ∃ p ∈ P, ∃ q : ℕ, p.Prime ∧ q.Prime ∧
      (Nat.nth Nat.Prime (p+1)+2).Prime ∧ 2*(r+m*k)+1=2*p+q) ↔
    ∃ p ∈ P, p.Prime ∧ (Nat.nth Nat.Prime (p+1)+2).Prime ∧
      (2*r+1-2*p).Coprime (2*m) := by
  have formula (p k : ℕ) (pr : p ≤ r) : 2*(r+m*k)+1=2*p+(2*r+1-2*p)+(2*m)*k := by
    have sub : 2*p+(2*r+1-2*p)=2*r+1 := by omega
    rw [sub]; ring
  constructor
  · intro h
    obtain ⟨k,big,p,mem,q,pp,pq,idx,eq⟩ := h (2*m)
    have f := formula p k (base p mem)
    have qeq : q=(2*r+1-2*p)+(2*m)*k := by omega
    have kbound := Nat.le_mul_of_pos_left k (by omega : 0 < 2*m)
    have qq : 2*m < q := by omega
    have cop : (2*m).Coprime q := (pq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) qq)).symm
    rw [qeq,Nat.coprime_add_mul_left_right] at cop
    exact ⟨p,mem,pp,idx,cop.symm⟩
  · rintro ⟨p,mem,pp,idx,cop⟩ K
    let A := 2*r+1-2*p
    let M := 2*m
    have mpos : 0 < M := by dsimp [M]; omega
    obtain ⟨q,gt,pq,modq⟩ := Nat.forall_exists_prime_gt_and_modEq (A+M*K) mpos.ne' cop
    obtain ⟨k,hk⟩ := modq.symm.dvd'
    have qeq : q=A+M*k := by omega
    have kk : K < k := by
      by_contra! low
      have h := Nat.mul_le_mul_left M low
      omega
    refine ⟨k,kk,p,mem,q,pp,pq,idx,?_⟩
    have f := formula p k (base p mem)
    dsimp [A,M] at qeq
    omega

theorem prime_power_progressions (l e r K : ℕ) (pl : l.Prime) :
    ∃ n > K, n ≡ r [MOD l^e] ∧ ∃ p ∈ ({3,5} : Finset ℕ), ∃ q : ℕ,
      p.Prime ∧ q.Prime ∧ (Nat.nth Nat.Prime (p+1)+2).Prime ∧ 2*n+1=2*p+q := by
  let m := l^e
  have hm : 0 < m := pow_pos pl.pos e
  let R := r+5*m
  have hr : 5 ≤ R := by dsimp [R]; omega
  let A := 2*R+1-2*3
  let B := 2*R+1-2*5
  have oa : Odd A := Nat.odd_iff.mpr (by dsimp [A]; omega)
  have ob : Odd B := Nat.odd_iff.mpr (by dsimp [B]; omega)
  have alt : ¬l ∣ A ∨ ¬l ∣ B := by
    by_contra! h
    have d4 := Nat.dvd_sub h.1 h.2
    have diff : A-B=4 := by dsimp [A,B]; omega
    rw [diff] at d4
    have d2 := pl.dvd_of_dvd_pow (show l ∣ (2:ℕ)^2 from d4)
    rcases (Nat.dvd_prime Nat.prime_two).mp d2 with one|two
    · exact pl.ne_one one
    · subst l; have q := Nat.odd_iff.mp oa; exact (by omega)
  have existsP : ∃ p ∈ ({3,5} : Finset ℕ), p.Prime ∧
      (Nat.nth Nat.Prime (p+1)+2).Prime ∧ (2*R+1-2*p).Coprime (2*m) := by
    rcases alt with ha|hb
    · exact ⟨3,by decide,admissible_three.1,admissible_three.2,Nat.coprime_mul_iff_right.mpr
        ⟨oa.coprime_two_right,(pl.coprime_iff_not_dvd.mpr ha).symm.pow_right e⟩⟩
    · exact ⟨5,by decide,admissible_five.1,admissible_five.2,Nat.coprime_mul_iff_right.mpr
        ⟨ob.coprime_two_right,(pl.coprime_iff_not_dvd.mpr hb).symm.pow_right e⟩⟩
  have base : ∀ p ∈ ({3,5} : Finset ℕ), p ≤ R := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    omega
  obtain ⟨k,hk,p,mem,q,pp,pq,idx,eq⟩ := (fixed_list_criterion R m hm _ base).mpr existsP K
  have gt : K < R+m*k := by have := Nat.le_mul_of_pos_left k hm; omega
  refine ⟨R+m*k,gt,?_,p,mem,q,pp,pq,idx,eq⟩
  change (r+5*m+m*k)%m=r%m
  simp [Nat.add_mod]
end OMA.IndexedTwinTail

open Finset
namespace OMA.IndexedTwinTail

open Classical in
theorem count_successes (N : ℕ) (lo : 4000 ≤ N) :
    (2*N-5).primeCounting-(7995:ℕ).primeCounting ≤
    ((Finset.Icc 4001 N).filter (fun n => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      (Nat.nth Nat.Prime (p+1)+2).Prime ∧ 2*n+1=2*p+q)).card := by
  let A := (2*N-5).primesLE \ (7995:ℕ).primesLE
  have small := Nat.primesLE_mono (show 7995 ≤ 2*N-5 by omega)
  have card : A.card=(2*N-5).primeCounting-(7995:ℕ).primeCounting := by
    have eq := Finset.card_sdiff_add_card_eq_card small
    rw [Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting] at eq
    dsimp [A]; omega
  rw [←card]
  have info {q : ℕ} (h : q ∈ A) : 7995 < q ∧ q ≤ 2*N-5 ∧ q.Prime ∧ q%2=1 := by
    obtain ⟨inN,out⟩ := Finset.mem_sdiff.mp h
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp inN
    have above : 7995 < q := by by_contra! back; exact out (Nat.mem_primesLE.mpr ⟨back,pr⟩)
    exact ⟨above,le,pr,Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))⟩
  apply Finset.card_le_card_of_injOn (fun q => (q+5)/2)
  · intro q h
    obtain ⟨low,high,prime,odd⟩ := info h
    apply Finset.mem_filter.mpr
    dsimp only
    exact ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
      3,q,admissible_three.1,prime,admissible_three.2,by omega⟩
  · intro q hq s hs eq
    have qo := (info hq).2.2.2
    have so := (info hs).2.2.2
    change (q+5)/2=(s+5)/2 at eq
    omega

theorem sieve_iff (n p : ℕ) (room : p+3 ≤ n) :
    (2*n+1-2*p).Prime ↔ ∀ s : ℕ, s.Prime → 3 ≤ s → s^2 ≤ 2*n+1-2*p →
       ¬ (2*p ≡ 2*n+1 [MOD s]) := by
  let Q := 2*n+1-2*p
  have qbig : 7 ≤ Q := by dsimp [Q]; omega
  have qodd : Odd Q := Nat.odd_iff.mpr (by dsimp [Q]; omega)
  have eqv (s : ℕ) : 2*p ≡ 2*n+1 [MOD s] ↔ s ∣ Q := Nat.modEq_iff_dvd' (by omega)
  constructor
  · intro prime s ps hs sq cong
    rcases (Nat.dvd_prime prime).mp ((eqv s).mp cong) with one|same
    · omega
    · change s^2 ≤ Q at sq
      change s=Q at same
      rw [←same] at sq; nlinarith
  · intro all
    change Q.Prime
    by_contra comp
    let s := Q.minFac
    have ps : s.Prime := Nat.minFac_prime (by omega)
    have divides : s ∣ Q := Nat.minFac_dvd Q
    have neq : s ≠ 2 := by
      intro two
      rw [two] at divides
      have h := Nat.odd_iff.mp qodd
      omega
    exact all s ps (by have h := ps.two_le; omega) (Nat.minFac_sq_le_self (by omega) comp)
      ((eqv s).mpr divides)

theorem admissible_small (p : ℕ) (le : p ≤ 12) (pp : p.Prime)
    (idx : (Nat.nth Nat.Prime (p+1)+2).Prime) : p=3 ∨ p=5 ∨ p=11 := by
  have e : Nat.nth Nat.Prime 8=23 := Nat.nth_count (by decide : (23:ℕ).Prime)
  have classify : ∀ z : Fin 13, z.val.Prime → z.val=2 ∨ z.val=3 ∨ z.val=5 ∨ z.val=7 ∨ z.val=11 := by decide
  have alt : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 := classify ⟨p,by omega⟩ pp
  rcases alt with rfl|h|h|rfl|h
  · rw [show (2:ℕ)+1=3 by decide,Nat.nth_prime_three_eq_seven] at idx
    exact ((by decide : ¬ (7+2:ℕ).Prime) idx).elim
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · rw [show (7:ℕ)+1=8 by decide,e] at idx
    exact ((by decide : ¬ (23+2:ℕ).Prime) idx).elim
  · exact Or.inr (Or.inr h)

theorem hard_witness_iff (n : ℕ) (hn : 4000 < n)
    (noFixed : ∀ p ∈ ({3,5,11} : Finset ℕ), ¬ (2*n+1-2*p).Prime)
    (noEnd : ∀ q ∈ ({3,5} : Finset ℕ), ¬ ((n-(q-1)/2).Prime ∧
      (Nat.nth Nat.Prime ((n-(q-1)/2)+1)+2).Prime)) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (Nat.nth Nat.Prime (p+1)+2).Prime ∧
      2*n+1=2*p+q) ↔
    ∃ p : ℕ, 13 ≤ p ∧ p+3 ≤ n ∧ p.Prime ∧ (Nat.nth Nat.Prime (p+1)+2).Prime ∧
       ∀ s : ℕ, s.Prime → 3 ≤ s → s^2 ≤ 2*n+1-2*p → ¬ (2*p ≡ 2*n+1 [MOD s]) := by
  constructor
  · rintro ⟨p,q,pp,pq,idx,eq⟩
    have qeq : 2*n+1-2*p=q := by omega
    have pl : 13 ≤ p := by
      by_contra! bad
      have alt := admissible_small p (by omega) pp idx
      have mem : p ∈ ({3,5,11} : Finset ℕ) := by simpa using alt
      exact noFixed p mem (qeq ▸ pq)
    have seven : 7 ≤ q := by
      by_contra! bad
      have classify : ∀ z : Fin 7, z.val.Prime → z.val=2 ∨ z.val=3 ∨ z.val=5 := by decide
      have split : q=2 ∨ q=3 ∨ q=5 := classify ⟨q,by omega⟩ pq
      have alt : q=3 ∨ q=5 := by omega
      have mem : q ∈ ({3,5} : Finset ℕ) := by simpa using alt
      have pEq : n-(q-1)/2=p := by omega
      apply noEnd q mem; simpa [pEq] using And.intro pp idx
    have room : p+3 ≤ n := by omega
    exact ⟨p,pl,room,pp,idx,(sieve_iff n p room).mp (qeq ▸ pq)⟩
  · rintro ⟨p,_,room,pp,idx,screen⟩
    exact ⟨p,2*n+1-2*p,pp,(sieve_iff n p room).mpr screen,idx,by omega⟩
end OMA.IndexedTwinTail

open Finset Filter
namespace OMA.IndexedTwinTail

theorem witness_count (N : ℕ)
    (tail : ∀ n : ℕ, 4000 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      (Nat.nth Nat.Prime (p+1)+2).Prime ∧ 2*n+1=2*p+q) :
    N-4000 ≤ (N.primesLE.filter (fun p => (Nat.nth Nat.Prime (p+1)+2).Prime)).card *
      (2*N).primeCounting := by
  classical
  let P := N.primesLE.filter (fun p => (Nat.nth Nat.Prime (p+1)+2).Prime)
  let Q := (2*N).primesLE
  let S := Finset.Icc 4001 N
  choose p q pp qp idx eq using fun n : (↑S : Type) => tail n (Finset.mem_Icc.mp n.property).1
  let f (n : (↑S : Type)) : (↑(P ×ˢ Q) : Type) :=
    ⟨(p n,q n),Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨by have h := eq n; have h2 := (qp n).two_le; have hn := (Finset.mem_Icc.mp n.property).2; omega, pp n⟩,idx n⟩,
      Nat.mem_primesLE.mpr ⟨by have h := eq n; have hp := (pp n).two_le; have hn := (Finset.mem_Icc.mp n.property).2; omega, qp n⟩⟩⟩
  have inj : Function.Injective f := by
    intro a b he
    have pair : (p a,q a)=(p b,q b) := congrArg Subtype.val he
    have ep := congrArg Prod.fst pair
    have eq' := congrArg Prod.snd pair
    change p a=p b at ep
    change q a=q b at eq'
    have ha := eq a
    have hb := eq b
    apply Subtype.ext; omega
  have le := Finset.card_le_card_of_injective inj
  rw [Finset.card_product] at le
  change (Finset.Icc 4001 N).card ≤ P.card*(2*N).primesLE.card at le
  rw [Nat.card_Icc,Nat.primesLE_card_eq_primeCounting] at le
  change N+1-(4000+1) ≤ P.card*(2*N).primeCounting at le
  simpa only [Nat.add_sub_add_right] using le

theorem tail_forces_logarithmically_many_indices
    (tail : ∀ n : ℕ, 4000 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      (Nat.nth Nat.Prime (p+1)+2).Prime ∧ 2*n+1=2*p+q) :
    ∀ᶠ N : ℕ in atTop, Real.log (2*(N:ℝ)) ≤
      4*(Real.log 4+1)*(N.primesLE.filter (fun p => (Nat.nth Nat.Prime (p+1)+2).Prime)).card := by
  have sm : StrictMono (fun n : ℕ => 2*n) := fun a b h => by dsimp only; omega
  have tend := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp sm.tendsto_atTop
  have up := tend.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ) < 1))
  filter_upwards [eventually_ge_atTop 8000,up] with N hn upper
  let A : ℕ := (N.primesLE.filter (fun p => (Nat.nth Nat.Prime (p+1)+2).Prime)).card
  let π : ℕ := (2*N).primeCounting
  let L := Real.log (2*(N:ℝ))
  let C := Real.log 4+1
  change L ≤ 4*C*A
  change ((Nat.floor ((2*N:ℕ):ℝ)).primeCounting:ℝ) ≤ C*((2*N:ℕ):ℝ)/Real.log ((2*N:ℕ):ℝ) at upper
  rw [Nat.floor_natCast] at upper
  have upper' : (π:ℝ) ≤ C*(2*(N:ℝ))/L := by simpa [π,L] using upper
  have hnR : 8000 ≤ (N:ℝ) := by exact_mod_cast hn
  have lpos : 0 < L := Real.log_pos (by linarith)
  have nr : 0 < (N:ℝ) := by linarith
  have upp := (le_div_iff₀ lpos).mp upper'
  have count : N-4000 ≤ A*π := witness_count N tail
  have sum : N ≤ A*π+4000 := by omega
  have sumR : (N:ℝ) ≤ (A:ℝ)*π+4000 := by exact_mod_cast sum
  have low : (N:ℝ)/2 ≤ A*(π:ℝ) := by linarith
  have prod := mul_le_mul_of_nonneg_right low lpos.le
  have bound := mul_le_mul_of_nonneg_left upp (by positivity : 0 ≤ (A:ℝ))
  have endprod : (N:ℝ)*L ≤ (N:ℝ)*(4*C*A) := by nlinarith only [prod,bound]
  exact (mul_le_mul_iff_right₀ nr).mp endprod
end OMA.IndexedTwinTail


namespace OMA.R_OeisA236566_conjecture_2_R1_H2_R1
open OMA.IndexedTwinTail

/-- Sieve the prime targets after excluding the five directly testable endpoint witnesses. -/
def H1 : Prop :=
  ∀ n : ℕ, 4000 < n → (2*n+1).Prime →
    (∀ p ∈ ({3,5,11} : Finset ℕ), ¬ (2*n+1-2*p).Prime) →
    (∀ q ∈ ({3,5} : Finset ℕ), ¬ ((n-(q-1)/2).Prime ∧
      (Nat.nth Nat.Prime ((n-(q-1)/2)+1)+2).Prime)) →
    ∃ p : ℕ, 13 ≤ p ∧ p+3 ≤ n ∧ p.Prime ∧ (Nat.nth Nat.Prime (p+1)+2).Prime ∧
      ∀ s : ℕ, s.Prime → 3 ≤ s → s^2 ≤ 2*n+1-2*p → ¬ (2*p ≡ 2*n+1 [MOD s])

/-- The same finite prime-factor test on composite targets. -/
def H2 : Prop :=
  ∀ n : ℕ, 4000 < n → ¬ (2*n+1).Prime →
    (∀ p ∈ ({3,5,11} : Finset ℕ), ¬ (2*n+1-2*p).Prime) →
    (∀ q ∈ ({3,5} : Finset ℕ), ¬ ((n-(q-1)/2).Prime ∧
      (Nat.nth Nat.Prime ((n-(q-1)/2)+1)+2).Prime)) →
    ∃ p : ℕ, 13 ≤ p ∧ p+3 ≤ n ∧ p.Prime ∧ (Nat.nth Nat.Prime (p+1)+2).Prime ∧
      ∀ s : ℕ, s.Prime → 3 ≤ s → s^2 ≤ 2*n+1-2*p → ¬ (2*p ≡ 2*n+1 [MOD s])

theorem main : H1 → H2 → OMA.R_OeisA236566_conjecture_2_R1.H2 := by
  intro prime composite n hn
  classical
  by_cases hit : ∃ p ∈ ({3,5,11} : Finset ℕ), (2*n+1-2*p).Prime
  · obtain ⟨p,mem,pq⟩ := hit
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    have admissible : p.Prime ∧ (Nat.nth Nat.Prime (p+1)+2).Prime := by
      rcases mem with rfl|rfl|rfl
      · exact admissible_three
      · exact admissible_five
      · exact admissible_eleven
    exact ⟨p,2*n+1-2*p,admissible.1,pq,admissible.2,by omega⟩
  · have fixed : ∀ p ∈ ({3,5,11} : Finset ℕ), ¬ (2*n+1-2*p).Prime :=
        fun p h pr => hit ⟨p,h,pr⟩
    by_cases endHit : ∃ q ∈ ({3,5} : Finset ℕ), (n-(q-1)/2).Prime ∧
      (Nat.nth Nat.Prime ((n-(q-1)/2)+1)+2).Prime
    · obtain ⟨q,mem,pp,idx⟩ := endHit
      simp only [Finset.mem_insert,Finset.mem_singleton] at mem
      have pq : q.Prime := by rcases mem with rfl|rfl <;> decide
      exact ⟨n-(q-1)/2,q,pp,pq,idx,by omega⟩
    · have ends : ∀ q ∈ ({3,5} : Finset ℕ), ¬ ((n-(q-1)/2).Prime ∧
          (Nat.nth Nat.Prime ((n-(q-1)/2)+1)+2).Prime) := fun q h a => endHit ⟨q,h,a⟩
      apply (hard_witness_iff n hn fixed ends).mpr
      by_cases prim : (2*n+1).Prime
      · exact prime n hn prim fixed ends
      · exact composite n hn prim fixed ends
end OMA.R_OeisA236566_conjecture_2_R1_H2_R1
