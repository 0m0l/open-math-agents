import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R2_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-! Remove the closed successor component of 3^19+1, identified by @survexman in note #407574. In the prime Fermat case each distinct prime r>3 dividing 2^j−1 forces a distinct successor seed three modulo eight, recovering r as the order of −2. Credit to @jacklarmer for the modulo-eight seed and charged-child arguments in #69061, to @gui-daniel for the prime-seed index divisibility argument (#241038), and to @defvs for the component balance observation. The large-factor bound in the composite case uses distinct Fermat factor coefficients and their product. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R2_H1_R1_H2_R1
namespace SplitBudget
open Finset

theorem cutoff {S : Finset ℕ} {x C : ℕ} (xp : x≠0) (cp : C≠0)
    (supp : ∀ p∈S,p.Prime ∧ 3<p) (bal : x*(∏p∈S,(p+1))=C*(∏p∈S,p)) (r : ℕ) :
    x.factorization r + (∑p∈S,(p+1).factorization r) = C.factorization r + if r∈S then 1 else 0 := by
  have hp (p : ℕ) (h : p∈S) := (supp p h).1
  have step := congrArg (fun z : ℕ => z.factorization r) bal
  change (x*(∏p∈S,(p+1))).factorization r=(C*(∏p∈S,p)).factorization r at step
  rw [Nat.factorization_mul xp (Finset.prod_ne_zero_iff.mpr (fun _ _ => Nat.succ_ne_zero _)),
    Nat.factorization_mul cp (Finset.prod_ne_zero_iff.mpr (fun p h => (hp p h).ne_zero)),
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_prod_apply (fun _ _ => Nat.succ_ne_zero _),
    Nat.factorization_prod_apply (fun p h => (hp p h).ne_zero)] at step
  have one : (∑p∈S,p.factorization r) = if r∈S then 1 else 0 := by
    calc _ = ∑p∈S,if p=r then 1 else 0 := by
          apply sum_congr rfl; intro p h
          by_cases e : p=r
          · subst r; simp [(hp p h).factorization_self]
          · simp [e,(hp p h).factorization]
         _ = _ := by simp
  rwa [one] at step

theorem conservation {S : Finset ℕ} {x C : ℕ} (xp : x≠0) (cp : C≠0)
    (supp : ∀ p∈S,p.Prime ∧ 3<p) (smooth : ∀ q∈S,¬q∣C)
    (bal : x*(∏p∈S,(p+1))=C*(∏p∈S,p)) :
    (∑r∈S.filter (fun r => r%3=2),x.factorization r)+(∑p∈S,(∑r∈S.filter (fun r => r%3=2),(p+1).factorization r))=((S.filter fun p => p%3=2)).card ∧ ((S.filter fun p => p%3=2)).card≤C.factorization 3 := by
  have one (r : ℕ) (h : r∈(S.filter fun p => p%3=2)) : x.factorization r + (∑p∈S,(p+1).factorization r) = 1 := by
    have mem := (mem_filter.mp h).1
    have eq := cutoff xp cp supp bal r
    simpa [mem,Nat.factorization_eq_zero_of_not_dvd (smooth _ mem)] using eq
  constructor
  · rw [sum_comm (s:=S),←sum_add_distrib]
    calc _ = ∑_∈(S.filter fun p => p%3=2),1 := sum_congr rfl one
         _ = _ := by simp
  · have three : 3∉S := fun h => (lt_irrefl 3) (supp _ h).2
    have all := cutoff xp cp supp bal 3
    simp [three] at all
    have low : ((S.filter fun p => p%3=2)).card≤∑ p∈S,(p+1).factorization 3 := by
      calc _ = ∑p∈S, if p%3=2 then 1 else 0 := by simp
           _ ≤ _ := by
             apply sum_le_sum; intro p h
             split_ifs with yes
             · apply Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p)
               omega
             · omega
    omega

theorem donor {p : ℕ} (a : p%3=1) (b : p%8=3) :
    ∃ q, q.Prime ∧ 3<q ∧ q%3=2 ∧ q∣p+1 := by
  let u := (p+1)/4
  have odd : ¬2∣u := by dsimp [u]; omega
  have residue : u%3=2 := by dsimp [u]; omega
  have has : ∃ q∈u.primeFactorsList,q%3=2 := by
    by_contra! none
    have prod (l : List ℕ) (h : ∀ q∈l,q%3=1) : l.prod%3=1 := by
      induction l with
      | nil => decide
      | cons p l ih => rw [List.prod_cons,Nat.mul_mod,h p (by simp),ih (fun q hq => h _ (by simp [hq]))]
    have ones (q : ℕ) (hq : q∈u.primeFactorsList) : q%3=1 := by
      have not3 : ¬3∣q := fun h => (by omega : ¬3∣u) (h.trans (Nat.dvd_of_mem_primeFactorsList hq))
      have := none q hq; omega
    have eq := prod _ ones
    rw [Nat.prod_primeFactorsList (by omega)] at eq; omega
  obtain ⟨q,hq,rem⟩ := has
  have div := Nat.dvd_of_mem_primeFactorsList hq
  have prime := Nat.prime_of_mem_primeFactorsList hq
  have q2 : q≠2 := fun e => odd (e ▸ div)
  exact ⟨q,prime,by have := prime.two_le; omega,rem,div.trans ⟨4,by dsimp [u]; omega⟩⟩

theorem funded_bound {S : Finset ℕ} {x C : ℕ} (xp : x≠0) (cp : C≠0)
    (supp : ∀ p∈S,p.Prime ∧ 3<p) (smooth : ∀ q, q.Prime → 3<q → ¬q∣C)
    (bal : x*(∏p∈S,(p+1))=C*(∏p∈S,p)) : ((S.filter (fun p => (p%3=2 ∧ p∣x) ∨ (p%3≠2 ∧ p%8=3)))).card≤C.factorization 3 := by
  have budget := conservation xp cp supp (fun q h => smooth q (supp q h).1 (supp q h).2) bal
  have point (p : ℕ) (h : p∈S) : (if ((p%3=2 ∧ p∣x) ∨ (p%3≠2 ∧ p%8=3)) then 1 else 0) ≤
      (if p%3=2 then x.factorization p else 0)+(∑r∈S.filter (fun r => r%3=2),(p+1).factorization r) := by
    split_ifs with root m m
    · have := (supp p h).1.factorization_pos_of_dvd xp (root.resolve_right (fun e => e.1 m)).2; omega
    · have nz : ¬3∣p := fun dv => (by have := (supp p h).2; omega : 3≠p)
          ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (supp p h).1).mp dv)
      obtain ⟨q,qp,qbig,qrem,qd⟩ := donor (by omega : p%3=1) (root.resolve_left (fun e => m e.1)).2
      have positive : 0<(p+1).factorization q := qp.factorization_pos_of_dvd (Nat.succ_ne_zero p) qd
      have qm : q∈S := by
        by_contra! notmem
        have z := cutoff xp cp supp bal q
        rw [if_neg notmem,Nat.factorization_eq_zero_of_not_dvd (smooth q qp qbig)] at z
        have le := single_le_sum (f:=fun p : ℕ => (p+1).factorization q) (fun _ _ => Nat.zero_le _) h
        omega
      have le := single_le_sum (f:=fun q : ℕ => (p+1).factorization q) (fun _ _ => Nat.zero_le _)
        (show q∈(S.filter fun p => p%3=2) from mem_filter.mpr ⟨qm,qrem⟩)
      omega
    · omega
    · omega
  have summed := sum_le_sum point
  rw [sum_add_distrib] at summed
  have eq : ((S.filter (fun p => (p%3=2 ∧ p∣x) ∨ (p%3≠2 ∧ p%8=3)))).card = ∑p∈S,if ((p%3=2 ∧ p∣x) ∨ (p%3≠2 ∧ p%8=3)) then 1 else 0 := by simp
  have eq' : (∑r∈S.filter (fun r => r%3=2),x.factorization r)=∑p∈S,if p%3=2 then x.factorization p else 0 := by simp [sum_filter]
  rw [←eq,←eq',budget.1] at summed
  exact summed.trans budget.2

theorem red_bound {S : Finset ℕ} {x C : ℕ} (xp : x≠0) (cp : C≠0)
    (supp : ∀ p∈S,p.Prime ∧ 3<p) (smooth : ∀ q, q.Prime → 3<q → ¬q∣C)
    (bal : x*(∏p∈S,(p+1))=C*(∏p∈S,p)) : ((S.filter (fun p => p∣x ∧ p%8=3))).card≤C.factorization 3 := by
  have sub : (S.filter (fun p => p∣x ∧ p%8=3)) ⊆ (S.filter (fun p => (p%3=2 ∧ p∣x) ∨ (p%3≠2 ∧ p%8=3))) := by
    intro q h
    obtain ⟨mem,hit,three⟩ := mem_filter.mp h
    apply mem_filter.mpr; refine ⟨mem,?_⟩
    by_cases yes : q%3=2
    · exact Or.inl ⟨yes,hit⟩
    · exact Or.inr ⟨yes,three⟩
  exact (card_le_card sub).trans (funded_bound xp cp supp smooth bal)

theorem seed_large {a x y q : ℕ} (ha : 3<a) (pa : a.Prime) (oa : Odd a)
    (seed : 2^a+1=3*(x*y)) (qp : q.Prime) (dvd : q∣x*y) : 3<q := by
  have two : 2∣2^a := dvd_pow_self 2 (by omega)
  have nd : ¬3∣a := fun d => (by omega : 3≠a) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pa).mp d)
  have parity := Nat.odd_iff.mp oa
  have rem : a%6=1 ∨ a%6=5 := by omega
  have factor (j : ℕ) : 2^(6*j)%9=1 := by rw [pow_mul,Nat.pow_mod (2^6)]; simp
  have nine : ¬9∣2^a+1 := by
    have repr := Nat.mod_add_div a 6
    rcases rem with r|r <;> rw [r] at repr
    · rw [←repr,pow_add,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,factor]; decide
    · rw [←repr,pow_add,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,factor]; decide
  have n2 : q≠2 := by rintro rfl; omega
  have n3 : q≠3 := by rintro rfl; omega
  have := qp.two_le; omega

theorem prime_classes {q a : ℕ} (qp : q.Prime) (q2 : q≠2) (oa : Odd a) (hit : q∣2^a+1) :
    q%8=1 ∨ q%8=3 := by
  let : Fact q.Prime := ⟨qp⟩
  have odd := Nat.odd_iff.mp (qp.odd_of_ne_two q2)
  have large : 2<q := by have := qp.two_le; omega
  have two : (2:ZMod q)≠0 := by
    intro e
    have bad := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using e)
    have := Nat.le_of_dvd (by decide : 0<2) bad; omega
  have nz : ((-2:ℤ):ZMod q)≠0 := by simpa using two
  obtain ⟨k,hk⟩ := oa
  have eq := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at eq
  have square : IsSquare ((-2:ℤ):ZMod q) := by
    refine ⟨(2:ZMod q)^(k+1), ?_⟩
    rw [←pow_add,show k+1+(k+1)=a+1 by omega,pow_succ]
    push_cast; linear_combination -2*eq
  have sign := (legendreSym.eq_one_iff q nz).mpr square
  rw [ZMod.gauss_lemma q2 nz] at sign
  have set_eq : ((Ico 1 (q/2+1)).filter (fun x : ℕ => q/2<(((-2:ℤ):ZMod q)*(x:ZMod q)).val)) =
      Ico 1 (q/4+1) := by
    ext x
    simp only [mem_filter,mem_Ico]
    by_cases hx : 1≤x ∧ x<q/2+1
    · have l : 2*x<q := by omega
      have repr : ((-2:ℤ):ZMod q)*(x:ZMod q)=((q-2*x:ℕ):ZMod q) := by
        rw [Nat.cast_sub l.le,Nat.cast_mul,ZMod.natCast_self]; push_cast; ring
      rw [repr,ZMod.val_natCast_of_lt (by omega)]; omega
    · omega
  rw [set_eq,Nat.card_Ico] at sign
  have ev : Even (q/4) := by
    by_contra! no
    have sign' : (-1:ℤ)^(q/4)=1 := by simpa using sign
    rw [(Nat.not_even_iff_odd.mp no).neg_one_pow] at sign'; norm_num at sign'
  have := Nat.even_iff.mp ev
  omega

end SplitBudget

namespace SeventhRoots
open Finset

theorem expand_first (S : Finset ℕ) (d : ℕ) (c : ℕ → ℕ) :
    ∃ z : ℕ, (∏ q∈S, (d*c q+1))=1+d*((∑ q∈S,c q)+d*z) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x S hx ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨z+c x*((∑ q∈S,c q)+d*z),?_⟩
    rw [prod_insert hx,sum_insert hx,hz]; ring

theorem slope_divides {S : Finset ℕ} {d X : ℕ} (dp : 0<d) (c : ℕ→ℕ)
    (forms : ∀ q∈S, q=d*c q+1) (prod : (∏ q∈S,q)=X+1) (div : d^2∣X) :
    d∣∑ q∈S, c q := by
  obtain ⟨z,hz⟩ := expand_first S d c
  rw [←prod_congr rfl forms,prod] at hz
  obtain ⟨k,hk⟩ := div
  have mul : d*((∑ q∈S,c q)+d*z)=d*(d*k) := by
    rw [←Nat.mul_assoc,←pow_two,←hk]; omega
  have equal := Nat.eq_of_mul_eq_mul_left dp mul
  exact (Nat.dvd_add_left (dvd_mul_right d z)).mp (equal ▸ dvd_mul_right d k)

theorem large_root {S : Finset ℕ} {t : ℕ} (ht : 1≤t)
    (forms : ∀ q∈S, ∃ c : ℕ, 0<c ∧ q=2^(t+2)*c+1)
    (eq : (∏ q∈S,q)=2^(2^t)+1) : ∃ q∈S, 2^(2*t+2)<(2*t+2)*(q-1) := by
  let a : ℕ := 2^t
  let d : ℕ := 2^(t+2)
  let D := 2*t+2
  let L := a/D
  have dap : d*a=2^D := by
    dsimp [d,a,D]; rw [←pow_add]; congr 1; omega
  have dp : 0<d := pow_pos (by decide) _
  have ap : 0<a := pow_pos (by decide) _
  have big : 1<D := by dsimp [D]; omega
  have less : L<a := Nat.div_lt_self ap big
  by_contra! deficient
  have bounded (q : ℕ) (hq : q∈S) : ∃ c∈Icc 1 L, q=d*c+1 := by
    obtain ⟨c,cp,form⟩ := forms q hq
    change q=d*c+1 at form
    have mult : d*(D*c)≤d*a := calc
      d*(D*c)=D*(q-1) := by rw [form,Nat.add_sub_cancel]; ring
      _ ≤ d*a := by rw [dap]; exact deficient q hq
    have coeff : D*c≤a := by
      by_contra! bigc
      exact (Nat.mul_lt_mul_of_pos_left bigc dp).not_ge mult
    exact ⟨c,mem_Icc.mpr ⟨cp,(Nat.le_div_iff_mul_le (by omega : 0<D)).mpr (by simpa [Nat.mul_comm] using coeff)⟩,form⟩
  have subset : S ⊆ (Icc 1 L).image (fun c => d*c+1) := by
    intro q hq
    obtain ⟨c,hc,form⟩ := bounded q hq
    exact mem_image.mpr ⟨c,hc,form.symm⟩
  have card : S.card≤L := by
    have z := (card_le_card subset).trans card_image_le
    simpa using z
  have size (q : ℕ) (hq : q∈S) : q≤2^D := by
    obtain ⟨c,hc,form⟩ := bounded q hq
    have le := (mem_Icc.mp hc).2.trans_lt less
    have prod := Nat.mul_lt_mul_of_pos_left le dp
    rw [form,←dap]; omega
  have exp : D*S.card≤a := by
    have := Nat.mul_le_mul_left D card
    exact this.trans (by simpa [L,Nat.mul_comm] using Nat.div_mul_le_self a D)
  have bad : 2^a+1≤2^a := calc
    _ = ∏ q∈S,q := eq.symm
    _ ≤ ∏ _q∈S, 2^D := Finset.prod_le_prod' size
    _ = 2^(D*S.card) := by rw [prod_const,←pow_mul]
    _ ≤ 2^a := Nat.pow_le_pow_right (by decide) exp
  omega

theorem quadratic_range {t : ℕ} (h : 4≤t) : (t+2)*2≤2^t := by
  induction t,h using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

theorem squarefree_bounds {t : ℕ} (ht : 4≤t) (sf : Squarefree (2^(2^t)+1))
    (progression : ∀ q∈(2^(2^t)+1).primeFactors, ∃ k, q=k*2^(t+2)+1) :
    let F : ℕ := 2^(2^t)+1
    let d : ℕ := 2^(t+2)
    (d∣∑ q∈F.primeFactors, (q-1)/d) ∧ (∃ q∈F.primeFactors, 2^(2*t+2)<(2*t+2)*(q-1)) := by
  intro F d
  let S := F.primeFactors
  have dp : 0<d := Nat.two_pow_pos _
  have form (q : ℕ) (hq : q∈S) : ∃ c : ℕ, 0<c ∧ q=d*c+1 := by
    obtain ⟨k,hk⟩ := progression q hq
    have hqprime := (Nat.prime_of_mem_primeFactors hq).two_le
    have pos : 0<k := by by_contra! e; simp [show k=0 by omega] at hk; omega
    exact ⟨k,pos,by simpa [Nat.mul_comm,d] using hk⟩
  have prod : (∏q∈S,q)=2^(2^t)+1 := Nat.prod_primeFactors_of_squarefree sf
  refine ⟨slope_divides dp (fun q => (q-1)/d) ?_ prod ?_,large_root (by omega) form prod⟩
  · intro q hq
    obtain ⟨c,_,hc⟩ := form q hq
    rw [hc,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ dp]
  · change (2^(t+2))^2∣2^(2^t)
    rw [←pow_mul]; exact pow_dvd_pow _ (quadratic_range ht)

theorem fermat_progression {t q : ℕ} (ht : 2≤t) (qp : q.Prime) (qd : q∣2^(2^t)+1) :
    ∃ k, q=k*2^(t+2)+1 := by
  let : Fact q.Prime := ⟨qp⟩
  have q2 : q≠2 := by
    rintro rfl
    have b : 2∣2^(2^t) := dvd_pow_self 2 (Nat.two_pow_pos _).ne'
    omega
  let : Fact (2<q) := ⟨by have := qp.two_le; omega⟩
  have neg : (2:ZMod q)^(2^t) = -1 := by
    apply eq_neg_iff_add_eq_zero.mpr
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr qd
  let z : ZMod q := 2^(2^(t-2))
  have fourth : z^4 = -1 := by
    change ((2:ZMod q)^(2^(t-2)))^4 = -1
    rw [←pow_mul,show (4:ℕ)=2^2 by decide,←pow_add,Nat.sub_add_cancel ht]; exact neg
  have nz : z≠0 := by intro ez; rw [ez,zero_pow (by decide : 4≠0)] at fourth; simp at fourth
  let b := z+z⁻¹
  have sq : b^2=2 := by
    dsimp only [b]; field_simp [nz]; linear_combination fourth
  have mid : b^(2^(t+1))=-1 := by rw [pow_succ',pow_mul,sq,neg]
  have top : b^(2^(t+2))=1 := by rw [pow_succ,pow_mul,mid,neg_one_sq]
  have bn : b≠0 := by
    intro e; rw [e,zero_pow (Nat.two_pow_pos _).ne'] at top; exact zero_ne_one top
  have ord : orderOf b=2^(t+2) := by
    apply orderOf_eq_prime_pow _ top
    rw [mid]; exact ZMod.neg_one_ne_one
  let u := Units.mk0 b bn
  have ho := orderOf_dvd_card (x:=u)
  rw [←orderOf_units,show (u:ZMod q)=b from rfl,ord,Fintype.card_units,ZMod.card] at ho
  obtain ⟨k,hk⟩ := ho
  refine ⟨k,?_⟩; rw [Nat.mul_comm]; have := qp.two_le; omega


end SeventhRoots

namespace NineteenBlock
open Finset

theorem reaches {U K : ℕ} {S : Finset ℕ} (pr : ∀r∈S,r.Prime)
    (bal : U*(∏r∈S,(1+r))=K*(∏r∈S,r)) {q : ℕ} (qp : q.Prime) (qK : ¬q∣K)
    (supply : q∣U ∨ ∃r∈S, q∣1+r) : q∈S := by
  have dv : q∣U*(∏r∈S,(1+r)) := by
    rcases supply with h|⟨s,m,h⟩
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right (h.trans (dvd_prod_of_mem (fun z : ℕ => 1+z) m)) _
  rw [bal] at dv
  obtain ⟨r,rm,d⟩ := (qp.prime.dvd_finsetProd_iff _).mp ((qp.dvd_mul.mp dv).resolve_left qK)
  exact ((Nat.prime_dvd_prime_iff_eq qp (pr _ rm)).mp d).symm ▸ rm

theorem free {p a k : ℕ} (pp : p.Prime) (big : 3<p) : ¬p∣2*(2^a*3^k) := by
  intro hit
  rcases pp.dvd_mul.mp hit with h|h
  · have := Nat.le_of_dvd (by decide : 0<2) h; omega
  rcases pp.dvd_mul.mp h with h|h
  · have := Nat.le_of_dvd (by decide : 0<2) (pp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by decide : 0<3) (pp.dvd_of_dvd_pow h); omega

theorem closure_primes (U K depth : ℕ) :
    let seed := U.primeFactors.filter (fun p => ¬p∣K)
    let step := fun T : Finset ℕ => T ∪ T.biUnion (fun q => (1+q).primeFactors.filter (fun p => ¬p∣K ∧ p<q))
    ∀ q∈step^[depth] seed,q.Prime ∧ ¬q∣K := by
  intro seed step
  induction depth with
  | zero => exact fun _ h => ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    intro p h
    rcases mem_union.mp h with old|new
    · exact ih _ old
    · obtain ⟨r,_,edge⟩ := mem_biUnion.mp new
      exact ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp edge).1,(mem_filter.mp edge).2.1⟩

theorem fixed {a : ℕ} {S : Finset ℕ} (pr : ∀r∈S,r.Prime)
    (bal : (2^a+1)*(1+3^19)*(∏r∈S,(1+r)) = 2*(2^a*3^19)*(∏r∈S,r)) : ({5,7,11,13,23,31,131,389,2851,101917} : Finset ℕ)⊆S := by
  have seed (q : ℕ) (qp : q.Prime) (big : 3<q) (h : q∣1+3^19) :=
    reaches pr bal qp (free qp big) (Or.inl (dvd_mul_of_dvd_right h _))
  have child (p q : ℕ) (qp : q.Prime) (big : 3<q) (mem : p∈S) (h : q∣1+p) :=
    reaches pr bal qp (free qp big) (Or.inr ⟨p,mem,h⟩)
  have a := seed 2851 (by norm_num) (by decide) (by decide +kernel)
  have b := seed 101917 (by norm_num) (by decide) (by decide +kernel)
  have c := child _ 23 (by norm_num) (by decide) a (by decide)
  have d := child _ 31 (by norm_num) (by decide) a (by decide)
  have e := child _ 131 (by norm_num) (by decide) b (by decide)
  have f := child _ 389 (by norm_num) (by decide) b (by decide)
  have g := child _ 11 (by norm_num) (by decide) e (by decide)
  have h := child _ 5 (by norm_num) (by decide) f (by decide)
  have i := child _ 13 (by norm_num) (by decide) f (by decide)
  have j := child _ 7 (by norm_num) (by decide) i (by decide)
  intro r mem; simp only [mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem strip {a : ℕ} {S : Finset ℕ} (pr : ∀r∈S,r.Prime)
    (bal : (2^a+1)*(1+3^19)*(∏r∈S,(1+r))=2*(2^a*3^19)*(∏r∈S,r)) :
    (2^a+1)*2^22*(∏r∈S \ ({5,7,11,13,23,31,131,389,2851,101917} : Finset ℕ),(1+r))=2^a*3^14*(∏r∈S \ ({5,7,11,13,23,31,131,389,2851,101917} : Finset ℕ),r) := by
  have sub := fixed pr bal
  rw [←prod_sdiff sub (f:=fun r : ℕ => 1+r),←prod_sdiff sub (f:=fun r : ℕ => r)] at bal
  have cf : (1+3^19)*(∏r∈({5,7,11,13,23,31,131,389,2851,101917} : Finset ℕ),(1+r))=2^23*3^5*(∏r∈({5,7,11,13,23,31,131,389,2851,101917} : Finset ℕ),r) := by decide +kernel
  have nz : 0<2*3^5*(∏r∈({5,7,11,13,23,31,131,389,2851,101917} : Finset ℕ),r) := by decide +kernel
  apply Nat.eq_of_mul_eq_mul_left nz
  calc _ = (2^a+1)*((1+3^19)*(∏r∈({5,7,11,13,23,31,131,389,2851,101917} : Finset ℕ),(1+r)))*(∏r∈S \ ({5,7,11,13,23,31,131,389,2851,101917} : Finset ℕ),(1+r)) := by rw [cf]; ring
       _ = (2^a+1)*(1+3^19)*((∏r∈S \ ({5,7,11,13,23,31,131,389,2851,101917} : Finset ℕ),(1+r))*(∏r∈({5,7,11,13,23,31,131,389,2851,101917} : Finset ℕ),(1+r))) := by ring
       _ = _ := bal
       _ = _ := by ring

theorem seed_index {j k d q : ℕ} (jp : 0<j) (hk : k∣j) (hd : d∣2^k-1) (qd : q∣2^d+1) :
    q∣1+(2^(2^j)+1) := by
  obtain ⟨m,hm⟩ := hd.trans (Nat.pow_sub_one_dvd_pow_sub_one (x:=2) hk)
  have even : 2∣2^j := dvd_pow_self 2 jp.ne'
  have pos := Nat.two_pow_pos j
  have odd : Odd (d*m) := by rw [←hm,Nat.odd_iff]; omega
  have part : 2^d+1∣2^(d*m)+1 := by
    rw [pow_mul]; simpa only [one_pow] using (Nat.odd_mul.mp odd).2.nat_add_dvd_pow_add_pow (2^d) 1
  have eq : 1+(2^(2^j)+1)=2*(2^(d*m)+1) := by
    rw [show 2^j=d*m+1 by omega,pow_succ]; omega
  rw [eq]; exact dvd_mul_of_dvd_right (qd.trans part) _

set_option maxRecDepth 20000 in
theorem excluded_levels {j : ℕ} {T : Finset ℕ} (jp : 0<j) (primeF : (2^(2^j)+1).Prime)
    (pr : ∀q∈T,q.Prime) (avoid : ∀q∈({5,7,11,13,23,31,131,389,2851,101917} : Finset ℕ),q∉T)
    (bal : (2^(2^j)+1)*2^22*(∏p∈T,(1+p))=2^(2^j)*3^14*(∏p∈T,p)) :
    ∀ k∈({3,4,5,11,14,29,82,86,94,106} : Finset ℕ), ¬k∣j := by
  have smooth (q : ℕ) (qp : q.Prime) (big : 3<q) : ¬q∣2^(2^j)*3^14 :=
    fun h => free qp big (dvd_mul_of_dvd_right h 2)
  have F3 : 3<2^(2^j)+1 := by
    have le : 2≤2^j := by simpa using Nat.pow_le_pow_right (by decide : 0<2) jp
    have g := Nat.pow_le_pow_right (by decide : 0<2) le
    omega
  have fmem := reaches pr bal primeF (smooth _ primeF F3) (Or.inl (dvd_mul_right _ _))
  have get (k d q : ℕ) (qp : q.Prime) (big : 3<q) (dd : d∣2^k-1) (qd : q∣2^d+1) (hit : k∣j) :=
    reaches pr bal qp (smooth _ qp big) (Or.inr ⟨_,fmem,seed_index jp hit dd qd⟩)
  have bad (p q : ℕ) (qp : q.Prime) (big : 3<q) (dv : q∣1+p) (outside : q∉T) : p∉T :=
    fun h => outside (reaches pr bal qp (smooth _ qp big) (Or.inr ⟨p,h,dv⟩))
  have bad5 := avoid 5 (by decide)
  have bad7 := avoid 7 (by decide)
  have bad11 := avoid 11 (by decide)
  have bad13 := avoid 13 (by decide)
  have bad43 := bad 43 11 (by norm_num) (by decide) (by decide +kernel) bad11
  have bad59 := bad 59 5 (by norm_num) (by decide) (by decide +kernel) bad5
  have bad715827883 := bad 715827883 59 (by norm_num) (by decide) (by decide +kernel) bad59
  have bad179 := bad 179 5 (by norm_num) (by decide) (by decide +kernel) bad5
  have bad1033 := bad 1033 11 (by norm_num) (by decide) (by decide +kernel) bad11
  have bad467 := bad 467 13 (by norm_num) (by decide) (by decide +kernel) bad13
  have bad499 := bad 499 5 (by norm_num) (by decide) (by decide +kernel) bad5
  have bad29 := bad 29 5 (by norm_num) (by decide) (by decide +kernel) bad5
  have bad43963 := bad 43963 29 (by norm_num) (by decide) (by decide +kernel) bad29
  have bad1699 := bad 1699 5 (by norm_num) (by decide) (by decide +kernel) bad5
  have bad643 := bad 643 7 (by norm_num) (by decide) (by decide +kernel) bad7
  intro k km
  simp only [mem_insert,mem_singleton] at km
  rcases km with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun h => bad43 (get 3 7 43 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) h)
  · exact fun h => bad11 (get 4 5 11 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) h)
  · exact fun h => bad715827883 (get 5 31 715827883 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) h)
  · exact fun h => bad179 (get 11 89 179 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) h)
  · exact fun h => bad1033 (get 14 129 1033 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) h)
  · exact fun h => bad467 (get 29 233 467 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) h)
  · exact fun h => bad499 (get 82 83 499 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) h)
  · exact fun h => bad43963 (get 86 1293 43963 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) h)
  · exact fun h => bad1699 (get 94 283 1699 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) h)
  · exact fun h => bad643 (get 106 107 643 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) h)

theorem wagstaff_root {r : ℕ} (rp : r.Prime) (big : 3<r) :
    ∃ q : ℕ, q.Prime ∧ 3<q ∧ q%8=3 ∧ q∣2^r+1 ∧ orderOf (-2:ZMod q)=r := by
  have odd := rp.odd_of_ne_two (by omega)
  have dv : 3∣2^r+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2:ℕ) 1
  obtain ⟨u,hu⟩ := dv
  have eight : 8∣2^r := pow_dvd_pow 2 (by omega : 3≤r)
  have umod : u%8=3 := by omega
  have seed : 2^r+1=3*(u*1) := by simpa using hu
  have bigq (q : ℕ) (qp : q.Prime) (qu : q∣u) : 3<q :=
    SplitBudget.seed_large big rp odd seed qp (by simpa using qu)
  have existsQ : ∃ q∈u.primeFactorsList,q%8=3 := by
    by_contra! no
    have all (q : ℕ) (h : q∈u.primeFactorsList) : q%8=1 := by
      have qp := Nat.prime_of_mem_primeFactorsList h
      have qu := Nat.dvd_of_mem_primeFactorsList h
      have qd : q∣2^r+1 := hu ▸ qu.trans (dvd_mul_left _ _)
      exact (SplitBudget.prime_classes qp (by have := bigq q qp qu; omega) odd qd).resolve_right (no q h)
    have prod (l : List ℕ) (h : ∀q∈l,q%8=1) : l.prod%8=1 := by
      induction l with
      | nil => decide
      | cons p l ih => rw [List.prod_cons,Nat.mul_mod,h p (by simp),ih (fun q hq => h _ (by simp [hq]))]
    have eq := prod _ all
    rw [Nat.prod_primeFactorsList (by omega)] at eq; omega
  obtain ⟨q,m,rem⟩ := existsQ
  have qp := Nat.prime_of_mem_primeFactorsList m
  have qu := Nat.dvd_of_mem_primeFactorsList m
  have qbig := bigq q qp qu
  have qd : q∣2^r+1 := hu ▸ qu.trans (dvd_mul_left _ _)
  refine ⟨q,qp,qbig,rem,qd,?_⟩
  let : Fact q.Prime := ⟨qp⟩
  have eq := (ZMod.natCast_eq_zero_iff _ _).mpr qd
  push_cast at eq
  have pow : (-2:ZMod q)^r=1 := by rw [odd.neg_pow]; linear_combination -eq
  rcases (Nat.dvd_prime rp).mp (orderOf_dvd_of_pow_eq_one pow) with lo|hi
  · have z := orderOf_eq_one_iff.mp lo
    have k : (3:ZMod q)=0 := by linear_combination -z
    have q3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using k)
    have := Nat.le_of_dvd (by decide : 0<3) q3; omega
  · exact hi

theorem rank_budget {j : ℕ} {T : Finset ℕ} (jp : 0<j) (primeF : (2^(2^j)+1).Prime)
    (pr : ∀q∈T,q.Prime ∧ 3<q)
    (bal : (2^(2^j)+1)*2^22*(∏p∈T,(1+p))=2^(2^j)*3^14*(∏p∈T,p)) :
    ((2^j-1).primeFactors.filter (fun r => 3<r)).card≤14 := by
  let F : ℕ := 2^(2^j)+1
  let K : ℕ := 2^(2^j)*3^14
  let P := T.erase F
  have kp : K≠0 := by dsimp [K]; positivity
  have smooth (q : ℕ) (qp : q.Prime) (big : 3<q) : ¬q∣K :=
    fun h => free qp big (dvd_mul_of_dvd_right h 2)
  have F3 : 3<F := by
    have le : 2≤2^j := by simpa using Nat.pow_le_pow_right (by decide : 0<2) jp
    have g := Nat.pow_le_pow_right (by decide : 0<2) le
    dsimp [F]; omega
  have fm : F∈T := reaches (fun q m => (pr q m).1) bal primeF (smooth _ primeF F3) (Or.inl (dvd_mul_right _ _))
  have stripF : ((1+F)*2^22)*(∏p∈P,(1+p))=K*(∏p∈P,p) := by
    apply Nat.eq_of_mul_eq_mul_left primeF.pos
    calc F*(((1+F)*2^22)*(∏p∈P,(1+p)))=F*2^22*((1+F)*(∏p∈P,(1+p))) := by ring
         _ = F*2^22*(∏p∈T,(1+p)) := by rw [mul_prod_erase _ (fun p : ℕ => 1+p) fm]
         _ = K*(∏p∈T,p) := bal
         _ = K*(F*(∏p∈P,p)) := by rw [mul_prod_erase _ (fun p : ℕ => p) fm]
         _ = _ := by ring
  have pres (q : ℕ) (m : q∈P) := pr q (mem_of_mem_erase m)
  have pe : (∏p∈P,(p+1))=(∏p∈P,(1+p)) := by simp only [Nat.add_comm 1]
  have limit := SplitBudget.red_bound (by positivity : (1+F)*2^22≠0) kp pres smooth (by rwa [pe])
  have vk : K.factorization 3=14 := by
    change (2^(2^j)*3^14).factorization 3=14
    rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      show (3^14:ℕ).factorization 3=14 by decide +kernel,Nat.factorization_pow,Nat.prime_two.factorization]; simp
  let G := (P.filter fun p => p∣(1+F)*2^22 ∧ p%8=3)
  have incl : (2^j-1).primeFactors.filter (fun r => 3<r) ⊆ G.image (fun q => orderOf (-2:ZMod q)) := by
    intro r m
    obtain ⟨rf,big⟩ := mem_filter.mp m
    obtain ⟨q,qp,qbig,qr,qd,ord⟩ := wagstaff_root (Nat.prime_of_mem_primeFactors rf) big
    have fd : q∣1+F := seed_index jp (dvd_refl j) (Nat.dvd_of_mem_primeFactors rf) qd
    have supply : q∣(1+F)*2^22 := dvd_mul_of_dvd_left fd _
    have member : q∈P := reaches (fun p pm => (pres p pm).1) stripF qp (smooth q qp qbig) (Or.inl supply)
    exact mem_image.mpr ⟨q,mem_filter.mpr ⟨member,supply,qr⟩,ord⟩
  exact ((card_le_card incl).trans card_image_le).trans (limit.trans_eq vk)

theorem composite_info {j : ℕ} {T : Finset ℕ} (hj : 4≤j) (pr : ∀q∈T,q.Prime ∧ 3<q)
    (bal : (2^(2^j)+1)*2^22*(∏p∈T,(1+p))=2^(2^j)*3^14*(∏p∈T,p)) :
    let F := 2^(2^j)+1
    let d := 2^(j+2)
    Squarefree F ∧ F.primeFactors⊆T ∧ (d∣∑q∈F.primeFactors,(q-1)/d) ∧
    ∃q∈F.primeFactors,2^(2*j+2)<(2*j+2)*(q-1) := by
  intro F d
  have even : 2∣2^(2^j) := dvd_pow_self 2 (Nat.two_pow_pos _).ne'
  have not2 : ¬2∣F := by dsimp [F]; omega
  have not3 : ¬3∣F := by
    obtain ⟨k,hk⟩ := (dvd_pow_self 2 (by omega : j≠0) : 2∣2^j)
    have rem : F%3=2 := by dsimp [F]; rw [hk,pow_mul,Nat.add_mod,Nat.pow_mod (2^2)]; simp
    omega
  have big (q : ℕ) (qp : q.Prime) (qd : q∣F) : 3<q := by
    have a : q≠2 := fun e => not2 (e ▸ qd)
    have b : q≠3 := fun e => not3 (e ▸ qd)
    have := qp.two_le; omega
  have smooth (q : ℕ) (qp : q.Prime) (qd : q∣F) : ¬q∣2^(2^j)*3^14 :=
    fun h => free qp (big q qp qd) (dvd_mul_of_dvd_right h 2)
  have incl (q : ℕ) (qp : q.Prime) (qd : q∣F) : q∈T :=
    reaches (fun p m => (pr p m).1) bal qp (smooth q qp qd) (Or.inl (dvd_mul_of_dvd_left qd _))
  have sf : Squarefree F := Nat.squarefree_iff_prime_squarefree.mpr (by
    intro q qp square
    have hit : q∣F := (dvd_mul_right q q).trans square
    have pe : (∏p∈T,(p+1))=(∏p∈T,(1+p)) := by simp only [Nat.add_comm 1]
    have c := SplitBudget.cutoff (by dsimp [F]; positivity : F*2^22≠0)
      (by positivity : 2^(2^j)*3^14≠0) pr (by rw [pe]; exact bal) q
    rw [if_pos (incl q qp hit),Nat.factorization_eq_zero_of_not_dvd (smooth q qp hit)] at c
    have sq : q^2∣F*2^22 := dvd_mul_of_dvd_left (by simpa [pow_two] using square) _
    have vv := (qp.pow_dvd_iff_le_factorization (by dsimp [F]; positivity)).mp sq
    omega)
  refine ⟨sf,fun q m => incl q (Nat.prime_of_mem_primeFactors m) (Nat.dvd_of_mem_primeFactors m),?_⟩
  exact SeventhRoots.squarefree_bounds hj sf (fun _ m => SeventhRoots.fermat_progression (by omega)
    (Nat.prime_of_mem_primeFactors m) (Nat.dvd_of_mem_primeFactors m))

theorem erase_seed {j : ℕ} {T : Finset ℕ} (jp : 0<j) (primeF : (2^(2^j)+1).Prime)
    (pr : ∀q∈T,q.Prime) (bal : (2^(2^j)+1)*2^22*(∏p∈T,(1+p))=2^(2^j)*3^14*(∏p∈T,p)) :
    let e := 2^j-1
    let P := T.erase (2^(2^j)+1)
    (2^e+1)*2^22*(∏p∈P,(1+p))=2^e*3^14*(∏p∈P,p) := by
  intro e P
  let F := 2^(2^j)+1
  have apos := Nat.two_pow_pos j
  have ae : 2^j=e+1 := by dsimp [e]; omega
  have F3 : 3<F := by
    have le : 2≤2^j := by simpa using Nat.pow_le_pow_right (by decide : 0<2) jp
    have g := Nat.pow_le_pow_right (by decide : 0<2) le
    dsimp [F]; omega
  have fm : F∈T := reaches pr bal primeF (fun h => free primeF F3 (dvd_mul_of_dvd_right h 2))
    (Or.inl (dvd_mul_right _ _))
  have shifted : 1+F=2*(2^e+1) := by dsimp [F]; rw [ae,pow_succ]; omega
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0<2) primeF.pos)
  calc 2*F*((2^e+1)*2^22*(∏p∈P,(1+p))) = F*2^22*((1+F)*(∏p∈P,(1+p))) := by rw [shifted]; ring
       _ = F*2^22*(∏p∈T,(1+p)) := by rw [mul_prod_erase _ (fun p : ℕ => 1+p) fm]
       _ = 2^(2^j)*3^14*(∏p∈T,p) := bal
       _ = 2^(2^j)*3^14*(F*(∏p∈P,p)) := by rw [mul_prod_erase _ (fun p : ℕ => p) fm]
       _ = 2*F*(2^e*3^14*(∏p∈P,p)) := by rw [show 2^(2^j)=2^e*2 by rw [ae,pow_succ]]; ring
end NineteenBlock

open Finset NineteenBlock

/-- Bound the smaller odd-exponent balance after the prime Fermat seed and fixed block are removed. -/
def H1 : Prop := ∃ A : ℕ, ∀ (j : ℕ) (P : Finset ℕ), 7≤j →
    let F := 2^(2^j)+1
    let e := 2^j-1
    F.Prime → F∉P → (∀ p∈P,p.Prime ∧ 3<p ∧ p∉({5,7,11,13,23,31,131,389,2851,101917} : Finset ℕ)) →
    (∀ k∈({3,4,5,11,14,29,82,86,94,106}:Finset ℕ), ¬k∣j) →
    (e.primeFactors.filter (fun r => 3<r)).card≤14 →
    (2^e+1)*2^22*(∏p∈P,(1+p))=2^e*3^14*(∏p∈P,p) → 2^j≤A

/-- Bound squarefree composite Fermat seeds with the necessary large root and coefficient congruence. -/
def H2 : Prop := ∃ A : ℕ, ∀ (j : ℕ) (T : Finset ℕ), 7≤j →
    let F := 2^(2^j)+1
    let d := 2^(j+2)
    ¬ F.Prime → Squarefree F → (∀ p∈T,p.Prime ∧ 3<p ∧ p∉({5,7,11,13,23,31,131,389,2851,101917} : Finset ℕ)) →
    F.primeFactors⊆T → (d∣∑q∈F.primeFactors,(q-1)/d) →
    (∃q∈F.primeFactors,2^(2*j+2)<(2*j+2)*(q-1)) →
    F*2^22*(∏p∈T,(1+p))=2^(2^j)*3^14*(∏p∈T,p) → 2^j≤A

theorem prepared (h1 : H1) (h2 : H2) : ∃ M : ℕ, ∀ (j : ℕ) (S : Finset ℕ), 3≤j →
    (∀ p∈S,p.Prime ∧ 3<p) →
    (2^(2^j)+1)*(1+3^19)*(∏p∈S,(1+p))=2*(2^(2^j)*3^19)*(∏p∈S,p) → 2^j≤M := by
  obtain ⟨A,primeCase⟩ := h1
  obtain ⟨D,compositeCase⟩ := h2
  refine ⟨max 64 (max A D),?_⟩
  intro j S hj good bal
  let F : ℕ := 2^(2^j)+1
  by_cases large : 7≤j
  · let T := S \ ({5,7,11,13,23,31,131,389,2851,101917} : Finset ℕ)
    have gt (p : ℕ) (m : p∈T) := good p (mem_sdiff.mp m).1
    have allowed (p : ℕ) (m : p∈T) : p.Prime ∧ 3<p ∧ p∉({5,7,11,13,23,31,131,389,2851,101917} : Finset ℕ) := ⟨(gt p m).1,(gt p m).2,(mem_sdiff.mp m).2⟩
    have res := strip (S:=S) (a:=2^j) (fun p h => (good p h).1) bal
    by_cases pf : F.Prime
    · have ex := excluded_levels (j:=j) (T:=T) ((by decide : 0<3).trans_le hj) pf (fun p m => (gt p m).1) (fun _ h m => (mem_sdiff.mp m).2 h) res
      have bound := rank_budget (j:=j) (T:=T) ((by decide : 0<3).trans_le hj) pf gt res
      have erased := erase_seed (j:=j) (T:=T) ((by decide : 0<3).trans_le hj) pf (fun p m => (gt p m).1) res
      have v := primeCase j (T.erase F) large pf (notMem_erase _ _) (fun p m => allowed p (mem_of_mem_erase m)) ex bound erased
      exact v.trans ((le_max_left _ _).trans (le_max_right _ _))
    · obtain ⟨sf,inc,coeff,huge⟩ := composite_info (j:=j) (T:=T) ((by decide : 4≤7).trans large) gt res
      have v := compositeCase j T large pf sf allowed inc coeff huge res
      exact v.trans ((le_max_right _ _).trans (le_max_right _ _))
  · have small := Nat.pow_le_pow_right (by decide : 0<2) (show j≤6 from Nat.le_of_lt_succ (Nat.lt_of_not_ge large))
    exact small.trans (le_max_left _ _)

theorem away_good (a p : ℕ) (pp : p.Prime) (off : ¬p∣2*(2^a*3^19)) : p.Prime ∧ 3<p := by
  have two : 2∣2*(2^a*3^19) := dvd_mul_right _ _
  have three : 3∣2*(2^a*3^19) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self 3 (by decide : 19≠0)) _) _
  have n2 : p≠2 := fun e => off (e ▸ two)
  have n3 : p≠3 := fun e => off (e ▸ three)
  exact ⟨pp,by have := pp.two_le; omega⟩

theorem closure_bound (a U K depth M : ℕ) (den : K=2*(2^a*3^19))
    (bound : ∀ S : Finset ℕ, (∀p∈S,p.Prime ∧ 3<p) → U*(∏p∈S,(1+p))=K*(∏p∈S,p) → a≤M) :
    let seed := U.primeFactors.filter (fun p => ¬p∣K)
    let next := fun V : Finset ℕ => V ∪ V.biUnion (fun q => (1+q).primeFactors.filter (fun p => ¬p∣K ∧ p<q))
    let C := next^[depth] seed
    U*(∏p∈C,(1+p))=K*(∏p∈C,p) → a≤M := by
  intro start next C
  apply bound C
  intro p hp
  have raw := closure_primes U K depth p hp
  exact away_good a p raw.1 (den ▸ raw.2)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R2_H1_R1.H2 := by
  intro h1 h2
  obtain ⟨M,bound⟩ := prepared h1 h2
  refine ⟨M,?_⟩
  intro a pow exclusions₁ exclusions₂ exclusions₃
  clear exclusions₁ exclusions₂ exclusions₃
  have uniform (S : Finset ℕ) (pr : ∀p∈S,p.Prime ∧ 3<p)
      (bal : (2^a+1)*(1+3^19)*(∏p∈S,(1+p))=2*(2^a*3^19)*(∏p∈S,p)) : a≤M := by
    obtain ⟨j,hj,rfl⟩ := pow
    exact bound j S hj pr bal
  exact closure_bound a ((2^a+1)*(1+3^19)) (2*(2^a*3^19)) (Nat.log 2 ((2^a+1)*(1+3^19))+1) M rfl uniform

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R2_H1_R1_H2_R1
