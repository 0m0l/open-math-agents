import OMAReductions.R_erdos_169_R1

/-!
# A power lower bound for the reciprocal sum in Erdős problem 169

We prove the first step of Darby Bailey's reduction. The construction specializes
the digit unwrapping and quadratic norm methods in Bailey's manuscripts to the
exponent 3/2. Bailey's golden-bootstrap manuscript states a stronger exponent.
The cyclic lifting argument is also related to Fox and Hunter, Lemma 2.10.

For lengths k = 2r² with r = 4^t, we delete O(1/r) of the digits to make every
modular progression among the surviving digits an ordinary affine line.
A quadratic norm restriction then removes all k-term progressions from a box
of dimension proportional to r, while retaining at least one quarter of its
points. Averaging translates gives the reciprocal-sum bound. Monotonicity of
progression avoidance fills the gaps between successive lengths.

Statement credited to @shc261392 and reduction to @darbybailey.
https://github.com/lefttosolve2/open-math-agents/pull/169846
https://github.com/darbybailey/open-math-agents/blob/45fe72e259d501c2e3827b128f33651f6901907f/erdos169-reciprocal-bounds/asymptotic/Golden_bootstrap.md
https://arxiv.org/abs/2606.02541
-/

/-
The finite hitting argument used in Darby Bailey's construction for the power bound in
OMA erdos-169.R1.H1. Counting ordered samples works for both progression rows and
quadratic value sets. No independence assumptions about different rows are needed.
-/
namespace Erdos169Hitting
open Finset
theorem exists_of_count {α β:Type*}[Fintype α][Fintype β][DecidableEq α]
    (row:β→Finset α)(s L:ℕ)(size:∀i,s≤(row i).card)
    (budget:Fintype.card β*(Fintype.card α-s)^L<(Fintype.card α)^L):
    ∃H:Finset α,H.card≤L ∧ ∀i:β,∃x∈row i,x∈H:=by
  classical
  let misses (i:β):Finset (Fin L→α):=univ.filter (fun w=>∀j,w j∉row i)
  have localBound (i:β):(misses i).card≤(Fintype.card α-s)^L:=by
    let restrict (w:↥(misses i)) (j:Fin L):↥((row i)ᶜ):=⟨w.val j,Finset.mem_compl.mpr ((Finset.mem_filter.mp w.property).2 j)⟩
    have inj:Function.Injective restrict:=by
      intro w v eq
      apply Subtype.ext;funext j
      exact congrArg Subtype.val (congrFun eq j)
    have bound:=Fintype.card_le_of_injective restrict inj
    simp only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Finset.card_compl] at bound
    exact bound.trans (Nat.pow_le_pow_left (Nat.sub_le_sub_left (size i) _) _)
  let all:=univ.biUnion misses
  have small:all.card<(univ:Finset (Fin L→α)).card:=by
    calc
      _ ≤ ∑i:β,(misses i).card:=card_biUnion_le
      _ ≤ ∑_i:β,(Fintype.card α-s)^L:=sum_le_sum (fun i _=>localBound i)
      _ = Fintype.card β*(Fintype.card α-s)^L:=by simp
      _ < _:=by simpa using budget
  obtain ⟨w,_,good⟩:=Finset.exists_mem_notMem_of_card_lt_card small
  refine ⟨univ.image w,(card_image_le.trans_eq (by simp)),?_⟩
  intro i
  by_contra! fail
  apply good
  refine mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro j yes
  exact fail (w j) yes (mem_image_of_mem _ (mem_univ j))
theorem first_two_terms (a b j:ℕ):
    a^(j+1)+(j+1)*b*a^j≤(a+b)^(j+1):=by
  induction j with
  | zero=>simp
  | succ j ih=>
    calc
      a^(j+1+1)+(j+1+1)*b*a^(j+1)≤(a^(j+1)+(j+1)*b*a^j)*(a+b):=by
        rw [show (a^(j+1)+(j+1)*b*a^j)*(a+b)=a^(j+1+1)+(j+1+1)*b*a^(j+1)+(j+1)*b^2*a^j by ring]
        omega
      _≤(a+b)^(j+1)*(a+b):=Nat.mul_le_mul_right _ ih
      _=_:=(pow_succ ..).symm
theorem one_block {N s:ℕ}(sp:0<s)(fits:s≤N):
    2*(N-s)^(N/s+1)≤N^(N/s+1):=by
  have cap:N-s≤(N/s+1)*s:=by
    have d:=Nat.mod_add_div N s
    have r:=Nat.mod_lt N sp
    rw [Nat.succ_mul,Nat.mul_comm (N/s) s]
    omega
  calc
    2*(N-s)^(N/s+1)=(N-s)^(N/s+1)+(N-s)*(N-s)^(N/s):=by ring
    _≤(N-s)^(N/s+1)+(N/s+1)*s*(N-s)^(N/s):=Nat.add_le_add_left (Nat.mul_le_mul_right _ cap) _
    _≤_:=by simpa [Nat.sub_add_cancel fits] using first_two_terms (N-s) s (N/s)
theorem exists_small {α β:Type*}[Fintype α][Fintype β][DecidableEq α]
    (row:β→Finset α){s t:ℕ}(sp:0<s)(fits:s≤Fintype.card α)(size:∀i,s≤(row i).card)
    (logRows:Fintype.card β<2^t):
    ∃H:Finset α,H.card≤(Fintype.card α/s+1)*t ∧ ∀i:β,∃x∈row i,x∈H:=by
  apply exists_of_count row s _ size
  let N:=Fintype.card α
  let B:=N/s+1
  change Fintype.card β*(N-s)^(B*t)<N^(B*t)
  rw [pow_mul,pow_mul]
  by_cases zero:((N-s)^B)^t=0
  · rw [zero,Nat.mul_zero];have np:0<N:=sp.trans_le fits;positivity
  calc
    _<2^t*((N-s)^B)^t:=Nat.mul_lt_mul_of_pos_right logRows (Nat.pos_of_ne_zero zero)
    _=(2*(N-s)^B)^t:=(mul_pow ..).symm
    _≤_:=Nat.pow_le_pow_left (one_block sp fits) _
end Erdos169Hitting

/- A logarithmic hitting set for all nonconstant quadratic polynomials over a prime field. -/
namespace Erdos169Hitting
open Finset
def quadratic {p:ℕ} (a b c x:ZMod p):ZMod p:=a+b*x+c*x^2
def HitsQuadratics (p:ℕ)(H:Finset (ZMod p)):Prop:=
  ∀a b c:ZMod p,b≠0 ∨ c≠0 → ∃x:ZMod p,quadratic a b c x∈H
theorem quadratic_image {p:ℕ}[Fact p.Prime](a b c:ZMod p)(nc:b≠0 ∨ c≠0):
    p≤2*(univ.image (quadratic a b c)).card:=by
  classical
  have collision {x y:ZMod p}(same:quadratic a b c x=quadratic a b c y):
      x=y ∨ b+c*(x+y)=0:=by
    have prod:(x-y)*(b+c*(x+y))=0:=by unfold quadratic at same;linear_combination same
    exact (mul_eq_zero.mp prod).imp sub_eq_zero.mp id
  have bound:=Finset.card_le_mul_card_image (f:=quadratic a b c) univ 2 (by
    intro v hv
    obtain ⟨y,_,rfl⟩:=Finset.mem_image.mp hv
    let w:ZMod p:=-b/c-y
    have sub:univ.filter (fun x=>quadratic a b c x=quadratic a b c y)⊆{y,w}:=by
      intro x hx;rcases collision (mem_filter.mp hx).2 with eq|z
      · simp [eq]
      · have cn:c≠0:=by intro ez;rw [ez,zero_mul,add_zero] at z;exact nc.elim (fun hn=>hn z) (fun hn=>hn ez)
        have h:x+y=-b/c:=(eq_div_iff cn).mpr (by linear_combination z)
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (show x=w by dsimp [w];linear_combination h)))
    exact (card_le_card sub).trans (Finset.card_le_two))
  simpa using bound
theorem small_quadratic_hits (p:ℕ)[Fact p.Prime]:
    ∃H:Finset (ZMod p),H.card≤12*(Nat.log 2 p+1) ∧ HitsQuadratics p H:=by
  classical
  let Q:=ZMod p × ZMod p × ZMod p
  let row (t:Q):Finset (ZMod p):=if t.2.1=0 ∧ t.2.2=0 then univ else univ.image (quadratic t.1 t.2.1 t.2.2)
  have prime:Nat.Prime p:=Fact.out
  have pos:0<p/2:=by have v:=prime.two_le;omega
  have size(t:Q):p/2≤(row t).card:=by
    dsimp [row];split_ifs with same
    · simp;omega
    · have h:=quadratic_image t.1 t.2.1 t.2.2 (by tauto)
      omega
  let l:=Nat.log 2 p+1
  have hp:p<2^l:=Nat.lt_pow_succ_log_self (by decide) p
  have rooms:Fintype.card Q<2^(l*3):=by
    have cub:=Nat.pow_lt_pow_left hp (by decide:3≠0)
    simpa [Q,pow_mul,pow_succ,Nat.mul_assoc] using cub
  obtain ⟨H,cost,hit⟩:=exists_small row pos (by rw [ZMod.card];omega) size rooms
  have ratio:p/(p/2)<4:=(Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  refine ⟨H,?_,?_⟩
  · rw [ZMod.card] at cost
    exact cost.trans (by change _≤12*l;nlinarith [Nat.mul_le_mul_right (l*3) (show p/(p/2)+1≤4 by omega)])
  · intro a b c nc
    obtain ⟨v,hv,hH⟩:=hit (a,b,c)
    have neg:¬(b=0 ∧ c=0):=by tauto
    change v∈(if b=0 ∧ c=0 then univ else univ.image (quadratic a b c)) at hv
    rw [if_neg neg] at hv
    obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hv
    exact ⟨x,hH⟩
end Erdos169Hitting

/- Least nonconstant base-p digit of an integer quadratic along a grid line.
The digit restriction applies to every translate of the squared norm. -/
namespace Erdos169Hitting
open Finset
def clear {p:ℕ}(H:Finset (ZMod p)):ℕ→ℤ→Prop
  | 0,_=>True
  | h+1,n=>(n:ZMod p)∉H ∧ clear H h (n/p)
theorem divide_quadratic {p:ℕ}(pp:0<p)(A b c i:ℤ):
    (A+(p:ℤ)*b*i+p*c*i^2)/p=A/p+b*i+c*i^2:=by
  rw [show A+(p:ℤ)*b*i+p*c*i^2=A+(b*i+c*i^2)*p by ring,Int.add_mul_ediv_right _ _ (by exact_mod_cast pp.ne')]
  ring
theorem clear_quadratic {p:ℕ}[Fact p.Prime](H:Finset (ZMod p))(hit:HitsQuadratics p H)
    (h:ℕ)(A B C:ℤ)(ok:∀i:ℕ,i<p → clear H h (A+B*i+C*i^2)):
    (p:ℤ)^h∣B ∧ (p:ℤ)^h∣C:=by
  induction h generalizing A B C with
  | zero=>simp
  | succ h ih=>
    have base:(B:ZMod p)=0 ∧ (C:ZMod p)=0:=by
      by_contra! present
      have nonconstant:(B:ZMod p)≠0 ∨ (C:ZMod p)≠0:=by tauto
      obtain ⟨x,hx⟩:=hit A B C nonconstant
      have avoid:((A+B*(x.val:ℤ)+C*x.val^2:ℤ):ZMod p)∉H:=(ok x.val (ZMod.val_lt x)).1
      apply avoid
      simpa [quadratic] using hx
    obtain ⟨b,rb⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp base.1
    obtain ⟨c,rc⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp base.2
    have rest:∀i:ℕ,i<p→clear H h (A/p+b*i+c*i^2):=by
      intro i hi
      have go:=(ok i hi).2
      rw [rb,rc,divide_quadratic (Fact.out:p.Prime).pos] at go
      exact go
    obtain ⟨bf,cf⟩:=ih _ _ _ rest
    rw [pow_succ',rb,rc]
    exact ⟨mul_dvd_mul_left _ bf,mul_dvd_mul_left _ cf⟩
theorem clear_periodic {p:ℕ}(pp:0<p)(H:Finset (ZMod p))(h:ℕ)(n t:ℤ):
    clear H h (n+(p:ℤ)^h*t) ↔ clear H h n:=by
  induction h generalizing n t with
  | zero=>rfl
  | succ h ih=>
    have eq:n+(p:ℤ)^(h+1)*t=n+((p:ℤ)^h*t)*p:=by ring
    rw [eq]
    unfold clear
    rw [Int.add_mul_ediv_right _ _ (by exact_mod_cast pp.ne'),ih]
    simp
theorem no_grid_line {p:ℕ}[Fact p.Prime](H:Finset (ZMod p))(hit:HitsQuadratics p H)
    {ι:Type*}[Fintype ι](u v:ι→ℤ)(θ:ℤ){k h:ℕ}(enough:p≤k)(moves:∃j,v j≠0)
    (height:∑j,v j^2<(p:ℤ)^h):
    ¬∀i:ℕ,i<k→clear H h (θ+∑j,(u j+(i:ℤ)*v j)^2):=by
  intro all
  let A:=θ+∑j,u j^2
  let B:=∑j,2*u j*v j
  let C:=∑j,v j^2
  have expand (i:ℕ):θ+∑j,(u j+(i:ℤ)*v j)^2=A+B*i+C*i^2:=by
    rw [show ∑j,(u j+(i:ℤ)*v j)^2=∑j,(u j^2+2*u j*v j*i+v j^2*(i:ℤ)^2) from Finset.sum_congr rfl (fun _ _=>by ring)]
    simp only [Finset.sum_add_distrib,←Finset.sum_mul,A,B,C];ring
  have dv:=(clear_quadratic H hit h A B C (fun i hi=>expand i ▸ all i (hi.trans_le enough))).2
  obtain ⟨j,nz⟩:=moves
  have pos:0<C:=Finset.sum_pos' (fun j _=>sq_nonneg (v j)) ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero nz⟩
  exact height.not_ge (Int.le_of_dvd pos dv)
end Erdos169Hitting

/- Counting good base-p digits and choosing a translate by a finite average. -/
namespace Erdos169Hitting
open Finset
noncomputable def clearRange {p:ℕ}(H:Finset (ZMod p))(h:ℕ):Finset ℕ:=by
  classical exact (range (p^h)).filter (fun n=>clear H h (n:ℤ))
theorem mem_clearRange {p n:ℕ}{H:Finset (ZMod p)}{h:ℕ}:
    n∈clearRange H h ↔ n<p^h ∧ clear H h (n:ℤ):=by classical simp [clearRange]
theorem good_low_digit {p:ℕ}(pp:0<p)(H:Finset (ZMod p)):
    ((range p).filter (fun n:ℕ=>(n:ZMod p)∉H)).card=p-H.card:=by
  let _ : NeZero p:=⟨pp.ne'⟩
  suffices eq:((Hᶜ):Finset (ZMod p)).card=((range p).filter (fun n:ℕ=>(n:ZMod p)∉H)).card by rw [←eq,Finset.card_compl,ZMod.card]
  apply Finset.card_bij (fun x _=>x.val)
  · intro x hx;simp [ZMod.val_lt x,Finset.mem_compl.mp hx]
  · intro x hx y hy eq;exact ZMod.val_injective p eq
  · intro n hn;obtain ⟨lt,nH⟩:=Finset.mem_filter.mp hn
    exact ⟨(n:ZMod p),Finset.mem_compl.mpr nH,by simp [ZMod.val_natCast,Nat.mod_eq_of_lt (Finset.mem_range.mp lt)]⟩
theorem digit_step {p:ℕ}(pp:0<p)(H:Finset (ZMod p))(h r q:ℕ)(low:r<p):
    clear H (h+1) ((r:ℤ)+(q:ℤ)*p) ↔ (r:ZMod p)∉H ∧ clear H h q:=by
  change _∉H ∧ clear H h (((r:ℤ)+q*p)/p) ↔ _
  rw [Int.add_mul_ediv_right _ _ (by exact_mod_cast pp.ne'),Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast low),zero_add]
  simp
theorem count_clear {p:ℕ}(pp:0<p)(H:Finset (ZMod p))(h:ℕ):(clearRange H h).card=(p-H.card)^h:=by
  classical
  induction h with
  | zero=>simp [clearRange,clear]
  | succ h ih=>
    let L:=(range p).filter (fun n:ℕ=>(n:ZMod p)∉H)
    have eq:(L×ˢclearRange H h).card=(clearRange H (h+1)).card:=by
      apply Finset.card_bij (fun a _=>a.1+a.2*p)
      · rintro ⟨r,q⟩ mem
        obtain ⟨rl,rg⟩:=Finset.mem_filter.mp (Finset.mem_product.mp mem).1
        obtain ⟨ql,qg⟩:=mem_clearRange.mp (Finset.mem_product.mp mem).2
        have low:=Finset.mem_range.mp rl
        apply mem_clearRange.mpr
        refine ⟨?_,?_⟩
        · change r+q*p<p^(h+1);rw [pow_succ]
          have step: (q+1)*p≤p^h*p:=Nat.mul_le_mul_right _ ql
          nlinarith only [step,low]
        · push_cast;exact (digit_step pp H h r q low).mpr ⟨rg,qg⟩
      · rintro ⟨r,q⟩ mem ⟨s,t⟩ other eq
        have lr:=Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp mem).1).1
        have ls:=Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp other).1).1
        change r+q*p=s+t*p at eq
        have rr:=congrArg (·%p) eq
        simp [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lr,Nat.mod_eq_of_lt ls] at rr
        have mult:q*p=t*p:=by omega
        exact Prod.ext rr (Nat.eq_of_mul_eq_mul_right pp mult)
      · intro n hn
        obtain ⟨cap,ok⟩:=mem_clearRange.mp hn
        have low:=Nat.mod_lt n pp
        have id:n%p+n/p*p=n:=by rw [Nat.mul_comm (n/p) p,Nat.mod_add_div]
        have el:= (digit_step pp H h (n%p) (n/p) low).1 (by
          rw [←id] at ok
          simpa only [Nat.cast_add,Nat.cast_mul] using ok)
        refine ⟨(n%p,n/p),Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr low,el.1⟩,
          mem_clearRange.mpr ⟨(Nat.div_lt_iff_lt_mul pp).mpr (by simpa only [pow_succ] using cap),el.2⟩⟩,id⟩
    rw [←eq,Finset.card_product,ih,show L.card=p-H.card from good_low_digit pp H,pow_succ']
theorem shift_average {α G:Type*}[Fintype G][AddGroup G][DecidableEq G](S:Finset α)(φ:α→G)(B:Finset G):
    ∃θ:G,((S.filter (fun a=>θ+φ a∈B)).card)*Fintype.card G≤S.card*B.card:=by
  classical
  let cost(θ:G):ℕ:=(S.filter (fun a=>θ+φ a∈B)).card
  have row (a:α): (∑θ:G,if θ+φ a∈B then 1 else 0)=B.card:=by
    calc _ = ∑x:G,if x∈B then 1 else 0:=Fintype.sum_equiv (Equiv.addRight (φ a)) _ _ (fun _=>rfl)
         _ = _:=by simp
  have total:(∑θ:G,cost θ)=S.card*B.card:=by
    calc _ = ∑θ:G,∑a∈S,if θ+φ a∈B then 1 else 0:=by simp [cost]
         _ = ∑a∈S,∑θ:G,if θ+φ a∈B then 1 else 0:=Finset.sum_comm
         _ = _:=by simp_rw [row];simp
  by_contra! fail
  have strict:=Finset.sum_lt_sum_of_nonempty (s:=(univ:Finset G)) Finset.univ_nonempty
    (f:=fun _=>S.card*B.card) (g:=fun θ=>cost θ*Fintype.card G) (fun θ _=>fail θ)
  have rhs:(∑θ:G,cost θ*Fintype.card G)=(S.card*B.card)*Fintype.card G:=by rw [←Finset.sum_mul,total]
  rw [rhs] at strict
  simp [Nat.mul_comm] at strict
end Erdos169Hitting

/- A quantitative, non-probabilistic version of the wraparound hitting argument of
Fox and Hunter, Lemma 2.10 (arXiv:2606.02541). Here only a single hit is needed. -/
namespace Erdos169Cyclic

theorem small_lift {N M a b s:ℤ} (la:M≤a)(ua:a<N)(lb:M≤b)(ub:b<N)
    (small:|s|≤M)(h:b-a≡s [ZMOD N]):b-a=s:=by
  have mag:=abs_le.mp small
  have z:=Int.eq_zero_of_abs_lt_dvd h.dvd (abs_lt.mpr (by constructor <;> omega))
  omega

theorem unfold_path (N M:ℤ)(x:ℕ→ℤ)(J:ℕ)(s:ℤ)(small:|s|≤M)
    (bounds:∀j≤J,M≤x j ∧ x j<N)(steps:∀j<J,x (j+1)-x j≡s [ZMOD N]):
    ∀j≤J,x j=x 0+j*s:=by
  intro j
  induction j with
  | zero=>simp
  | succ j ih=>
    intro le
    have prev:=ih (by omega)
    have ⟨a,b⟩:=bounds j (by omega)
    have ⟨c,d⟩:=bounds _ le
    have gap:=small_lift a b c d small (steps j (by omega))
    push_cast
    linarith only [prev,gap]

end Erdos169Cyclic

/- A reduced rational approximation to the step of a cyclic progression gives a small
representative among its first q points. Integer form of the localization in Darby Bailey's
Golden_bootstrap, section B. -/
namespace Erdos169Localized
theorem choose_index {q:ℕ}(qp:0<q)(a t:ℤ)(cop:IsCoprime a (q:ℤ)):
    ∃j:ℕ,j<q ∧ (j:ℤ)*a≡t [ZMOD (q:ℤ)]:=by
  obtain ⟨u,v,ev⟩:=cop
  let z:=(t*u)%(q:ℤ)
  have qz:0<(q:ℤ):=by exact_mod_cast qp
  have z0:0≤z:=Int.emod_nonneg _ qz.ne'
  have zq:z<q:=Int.emod_lt_of_pos _ qz
  refine ⟨z.toNat,(by omega),?_⟩
  rw [Int.toNat_of_nonneg z0]
  have eq:z≡t*u [ZMOD (q:ℤ)]:=by simp [z,Int.ModEq]
  refine (eq.mul_right a).trans (Int.modEq_iff_dvd.mpr ⟨t*v,?_⟩)
  linear_combination -t*ev
theorem first_low {q:ℕ}{N:ℤ}(qp:0<q)(np:0<N)(a D e:ℤ)(cop:IsCoprime a (q:ℤ))
    (relation:(q:ℤ)*D=a*N+e)(error:(q:ℤ)*|e|≤N)
    (X:ℕ→ℤ)(res:∀j<q,0≤X j ∧ X j<N)(mx:∀j<q,X j≡X 0+(j:ℤ)*D [ZMOD N]):
    ∃j:ℕ,j<q ∧ (q:ℤ)*X j≤3*N:=by
  let t:=((q:ℤ)*X 0)/N
  let r:=((q:ℤ)*X 0)%N
  have div:r+N*t=(q:ℤ)*X 0:=Int.emod_add_mul_ediv _ _
  have r0:0≤r:=Int.emod_nonneg _ np.ne'
  have rN:r<N:=Int.emod_lt_of_pos _ np
  obtain ⟨j,jq,grid⟩:=choose_index qp a (1-t) cop
  have jle:(j:ℤ)≤q:=by exact_mod_cast jq.le
  have height:(j:ℤ)*|e|≤N:=(mul_le_mul_of_nonneg_right jle (abs_nonneg _)).trans error
  have absj:|(j:ℤ)*e|≤N:=by rwa [abs_mul,abs_of_nonneg (Int.natCast_nonneg j)]
  have both:=abs_le.mp absj
  have low:0≤r+N+(j:ℤ)*e:=by omega
  have cap:r+N+(j:ℤ)*e≤3*N:=by omega
  obtain ⟨u,hu⟩:=(mx j jq).dvd
  obtain ⟨v,hv⟩:=grid.dvd
  have exactValue:r+N+(j:ℤ)*e-(q:ℤ)*X j=(q:ℤ)*N*(u+v):=by
    linear_combination div + (q:ℤ)*hu + N*hv - (j:ℤ)*relation
  have range: (q:ℤ)*X j<(q:ℤ)*N:=mul_lt_mul_of_pos_left (res j jq).2 (by exact_mod_cast qp)
  have period:0≤(q:ℤ)*N:=by positivity
  have nonneg:0≤u+v:=by
    by_contra! neg
    have bound:=mul_le_mul_of_nonneg_left (show u+v≤-1 by omega) period
    rw [mul_neg_one] at bound;omega
  have h:=mul_nonneg period nonneg
  exact ⟨j,jq,by omega⟩
end Erdos169Localized

/- An integral, reduced denominator and a small signed increment for any cyclic step. -/
namespace Erdos169Localized
theorem approximate {R N:ℕ}(rp:0<R)(np:0<N)(D:ℤ):
    ∃q:ℕ,0<q ∧ q≤R ∧ ∃a e:ℤ,IsCoprime a (q:ℤ) ∧
      (q:ℤ)*D=a*N+e ∧ ((R:ℤ)+1)*|e|≤N:=by
  obtain ⟨z,ap,cap⟩:=Real.exists_rat_abs_sub_le_and_den_le ((D:ℝ)/N) rp
  let q:=z.den
  let a:=z.num
  let e:=(q:ℤ)*D-a*N
  have qp:0<q:=z.den_pos
  have cop:IsCoprime a (q:ℤ):=Int.isCoprime_iff_nat_coprime.mpr (by simpa [a,q] using z.reduced)
  refine ⟨q,qp,cap,a,e,cop,by dsimp [e];ring,?_⟩
  have nz:0<(N:ℝ):=by exact_mod_cast np
  have qz:0<(q:ℝ):=by exact_mod_cast qp
  have rz:0<(R:ℝ)+1:=by positivity
  have scaled: |(D:ℝ)/N-(z:ℝ)| *((R:ℝ)+1)*q≤1:=by
    rw [mul_assoc]
    exact (le_div_iff₀ (mul_pos rz qz)).mp ap
  have id:(e:ℝ)=((D:ℝ)/N-(z:ℝ))*(N:ℝ)*q:=by
    dsimp [e,a,q];push_cast
    rw [Rat.cast_def]
    field_simp [(by exact_mod_cast z.den_ne_zero : (z.den:ℝ)≠0),nz.ne']
  have mag:|(e:ℝ)|=|(D:ℝ)/N-(z:ℝ)| *N*q:=by rw [id,abs_mul,abs_mul,abs_of_pos nz,abs_of_pos qz]
  have bound:((R:ℝ)+1)*|(e:ℝ)|≤(N:ℝ):=by rw [mag];nlinarith only [mul_le_mul_of_nonneg_right scaled nz.le]
  exact_mod_cast bound
theorem increment_coprime {q N a D e:ℤ}(ca:IsCoprime a q)(cn:IsCoprime N q)(rel:q*D=a*N+e):
    IsCoprime e q:=by
  obtain ⟨u,v,good⟩:=ca.mul_left cn
  refine ⟨-u,v+u*D,?_⟩
  linear_combination good + u*rel
end Erdos169Localized

/- One auxiliary period per scale. The eighth power of lcm(1,...,T) detects every
step coprime to some p≤ T for at least T^4 consecutive positions. -/
namespace Erdos169Localized
open Finset Erdos169Hitting
def aux (T:ℕ):ℕ:=(Nat.lcmUpto T)^8
theorem aux_pos (T:ℕ):0< aux T:=pow_pos (Nat.lcmUpto_pos _) _
theorem separated_mod {T p K:ℕ}(prime:p.Prime)(fits:p≤ T)(len:K≤ T^4)
    (e:ℤ)(cp:IsCoprime (p:ℤ) e)(a:ZMod (aux T)):
    Function.Injective (fun j:Fin K=>a+(j.val:ZMod (aux T))*(e:ZMod (aux T))):=by
  let m:=p^(Nat.log p T)
  have tp:0< T:=prime.pos.trans_le fits
  have mp:0< m:=pow_pos prime.pos _
  have mT:m≤ T:=Nat.pow_log_le_self p tp.ne'
  have pm:p≤ m:=by
    simpa [m] using Nat.pow_le_pow_right prime.pos (show 1≤ Nat.log p T from Nat.log_pos prime.one_lt fits)
  have Tm:T< m^2:=by
    have upper:=Nat.lt_pow_succ_log_self prime.one_lt T
    rw [pow_succ] at upper
    exact upper.trans_le (by change m*p≤ m^2;rw [pow_two];gcongr)
  have reach:K≤ m^8:=by
    have h:=Nat.pow_le_pow_left Tm.le 4
    rw [←pow_mul] at h;exact len.trans h
  have dl:m∣Nat.lcmUpto T:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨mp,mT⟩) (f:=id)
  have div:(m:ℤ)^8∣(aux T:ℤ):=by exact_mod_cast (pow_dvd_pow_of_dvd dl 8)
  have cop:IsCoprime ((m:ℤ)^8) e:=by
    apply IsCoprime.pow_left
    dsimp [m];exact cp.pow_left
  intro i j eq
  have zero:(((((i.val:ℤ)-j.val)*e):ℤ):ZMod (aux T))=0:=by
    have v:=add_left_cancel eq;push_cast;linear_combination v
  have dz: (m:ℤ)^8∣(i.val:ℤ)-j.val:=cop.dvd_of_dvd_mul_right (div.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp zero))
  have hi: (i.val:ℤ)<(m:ℤ)^8:=by exact_mod_cast i.isLt.trans_le reach
  have hj: (j.val:ℤ)<(m:ℤ)^8:=by exact_mod_cast j.isLt.trans_le reach
  have same:=Int.eq_zero_of_abs_lt_dvd dz (abs_lt.mpr ⟨by omega,by omega⟩)
  exact Fin.ext (by omega)
theorem cyclic_hits (M K:ℕ)(mp:0< M)(kp:0< K)(fits:K≤ M):
    ∃H:Finset (ZMod M),H.card≤(M/K+1)*(2*(Nat.log 2 M+1)) ∧
      ∀a e:ZMod M,Function.Injective (fun j:Fin K=>a+(j.val:ZMod M)*e) →
        ∃j:Fin K,a+(j.val:ZMod M)*e∈H:=by
  classical
  let _ : NeZero M:=⟨mp.ne'⟩
  let f (t:ZMod M×ZMod M)(j:Fin K):=t.1+(j.val:ZMod M)*t.2
  let row (t:ZMod M×ZMod M):Finset (ZMod M):=if Function.Injective (f t) then univ.image (f t) else univ
  have size(t):K≤(row t).card:=by
    dsimp [row];split_ifs with inject
    · simp [Finset.card_image_of_injective _ inject]
    · simpa using fits
  have hp:=Nat.lt_pow_succ_log_self (by decide:1< 2) M
  have rooms:Fintype.card (ZMod M×ZMod M)< 2^(2*(Nat.log 2 M+1)):=by
    rw [Nat.mul_comm 2 _,pow_mul,Fintype.card_prod,ZMod.card]
    simpa [pow_two] using Nat.pow_lt_pow_left hp (by decide:2≠0)
  obtain ⟨H,cost,hit⟩:=exists_small row kp (by simpa using fits) size rooms
  refine ⟨H,by simpa using cost,?_⟩
  intro a e inject
  obtain ⟨v,hv,hH⟩:=hit (a,e)
  change v∈(if Function.Injective (f (a,e)) then univ.image (f (a,e)) else univ) at hv
  rw [if_pos inject] at hv
  obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hv
  exact ⟨j,hH⟩
end Erdos169Localized

/- Size of the modular obstructions across one localized denominator band. -/
namespace Erdos169Localized
open Finset Erdos169Hitting
theorem aux_log (T:ℕ):Nat.log 2 (aux T)≤96*T:=by
  let L:=Nat.lcmUpto T
  have ps:=Chebyshev.psi_le_const_mul_self (show 0≤(T:ℝ) by positivity)
  have l4:Real.log 4≤2:=by
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num:0<(2:ℝ))]
  have ul:Real.log (L:ℝ)≤6*T:=by
    rw [←Chebyshev.psi_eq_log_lcmUpto]
    exact ps.trans (mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos (by norm_num:0<(2:ℝ))]) (by positivity))
  let l:=Nat.log 2 (aux T)
  have le:((2:ℝ)^l)≤(L:ℝ)^8:=by exact_mod_cast Nat.pow_log_le_self 2 (aux_pos T).ne'
  have bound:=Real.log_le_log (by positivity) le
  rw [Real.log_pow,Real.log_pow] at bound
  have lo:1/2≤Real.log 2:=by linarith [Real.log_two_gt_d9]
  have base:=mul_le_mul_of_nonneg_left lo (show 0≤(l:ℝ) by positivity)
  change l≤96*T
  exact_mod_cast (show (l:ℝ)≤96*(T:ℝ) by push_cast at bound;linarith)
def band (b S:ℕ):Finset ℕ:=(range b).filter (fun n=>S*n≤3*b)
def holes (b S P:ℕ)(θ:ZMod P)(H:Finset (ZMod P)):Finset ℕ:=(band b S).filter (fun n:ℕ=>θ+(n:ZMod P)∈H)
theorem band_size {b S:ℕ}(sp:0<S)(fits:S≤b):(band b S).card*S≤4*b:=by
  have contained:band b S⊆range (3*b/S+1):=by
    intro x hx
    apply mem_range.mpr
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le sp).mpr (by simpa [Nat.mul_comm] using (mem_filter.mp hx).2))
  have cap:(band b S).card≤3*b/S+1:=by simpa using card_le_card contained
  have h:=Nat.mul_le_mul_right S cap
  rw [Nat.succ_mul] at h
  have frac:=Nat.div_mul_le_self (3*b) S
  omega
theorem specific_band (b S T K:ℕ)(sp:0<S)(fits:S≤b)(tp:0<T)(kp:0<K)(kt:K≤T^4):
    ∃H:Finset (ZMod (aux T)),∃θ:ZMod (aux T),
      (holes b S (aux T) θ H).card*(K*S)≤16*b*(96*T+1) ∧
      ∀p:ℕ,p.Prime→p≤T→∀e:ℤ,IsCoprime (p:ℤ) e→∀a:ZMod (aux T),∃j:Fin K,a+(j.val:ZMod (aux T))*e∈H:=by
  let P:=aux T
  let _ : NeZero P:=⟨(aux_pos T).ne'⟩
  have Tp:T≤Nat.lcmUpto T:=Nat.le_of_dvd (Nat.lcmUpto_pos _) (Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨tp,le_rfl⟩))
  have pk:K≤P:=kt.trans ((Nat.pow_le_pow_left Tp 4).trans (Nat.pow_le_pow_right (Nat.lcmUpto_pos _) (by decide:4≤8)))
  obtain ⟨H,hsize,hit⟩:=cyclic_hits P K (aux_pos T) kp pk
  obtain ⟨θ,shift⟩:=shift_average (band b S) (fun n:ℕ=>(n:ZMod P)) H
  rw [ZMod.card] at shift
  change (holes b S P θ H).card*P≤(band b S).card*H.card at shift
  refine ⟨H,θ,?_,fun p prime fits e cop a=>hit a e (separated_mod prime fits kt e cop a)⟩
  let l:=Nat.log 2 P+1
  have hmul:H.card*K ≤ (4*l)*P:=by
    have div:=Nat.div_mul_le_self P K
    have small:(P/K+1)*K≤2*P:=by rw [Nat.succ_mul];omega
    have first:=Nat.mul_le_mul_right K hsize
    have last:=Nat.mul_le_mul_right (2*l) small
    change H.card*K≤(P/K+1)*(2*l)*K at first
    nlinarith only [first,last]
  have bandCap:=band_size sp fits
  have tmp:((holes b S P θ H).card*(K*S))*P≤(16*b*l)*P:=by
    calc
      _ = ((holes b S P θ H).card*P)*(K*S):=by ring
      _ ≤ ((band b S).card*H.card)*(K*S):=Nat.mul_le_mul_right _ shift
      _ = ((band b S).card*S)*(H.card*K):=by ring
      _ ≤ (4*b)*((4*l)*P):=Nat.mul_le_mul bandCap hmul
      _ = _:=by ring
  have ln:l≤96*T+1:=Nat.add_le_add_right (aux_log T) 1
  exact (Nat.le_of_mul_le_mul_right tmp (aux_pos T)).trans (Nat.mul_le_mul_left _ ln)
end Erdos169Localized

/- The rational grid gives an ordinary progression entirely inside the low band. -/
namespace Erdos169Localized
structure Track (N M k:ℕ)(D:ℤ)(X:ℕ→ℤ):Prop where
  bounds : ∀i<k,(M:ℤ)≤X i ∧ X i<N
  congruent : ∀i<k,X i≡X 0+(i:ℤ)*D [ZMOD (N:ℤ)]
theorem reverse_track {N M k:ℕ}{D:ℤ}{X:ℕ→ℤ}(h:Track N M k D X):
    Track N M k (-D) (fun i=>X (k-1-i)):=by
  constructor
  · intro i hi;exact h.bounds _ (by omega)
  · intro i hi
    have hp:=h.congruent (k-1-i) (by omega)
    have endpt:=h.congruent (k-1) (by omega)
    have lo:((k-1-i:ℕ):ℤ)=((k-1:ℕ):ℤ)-i:=Int.ofNat_sub (by omega)
    simp only [Nat.sub_zero]
    calc
      _ ≡ X 0+((k-1-i:ℕ):ℤ)*D [ZMOD (N:ℤ)] := hp
      _ = X 0+((k-1:ℕ):ℤ)*D+(i:ℤ)*(-D):=by rw [lo];ring
      _ ≡ _ [ZMOD (N:ℤ)] := endpt.symm.add_right _
theorem localized_negative {N M k q K:ℕ}{D a e:ℤ}{X:ℕ→ℤ}(track:Track N M k D X)
    (np:0<N)(qp:0<q)(kp:0<K)(fit:q*K≤k)(cop:IsCoprime a (q:ℤ))
    (relation:(q:ℤ)*D=a*N+e)(error:(q:ℤ)*|e|≤N)(seam:|e|≤M)(sign:e≤0):
    ∃j:ℕ,j<q ∧ ∀t<K,j+t*q<k ∧ (q:ℤ)*X (j+t*q)≤3*N ∧ X (j+t*q)=X j+(t:ℤ)*e:=by
  have qk:q≤k:=(Nat.le_mul_of_pos_right q kp).trans fit
  obtain ⟨j,jq,low⟩:=first_low qp (by exact_mod_cast np) a D e cop relation error X
    (fun i hi=>⟨(Int.natCast_nonneg M).trans (track.bounds i (hi.trans_le qk)).1,(track.bounds i (hi.trans_le qk)).2⟩)
    (fun i hi=>track.congruent i (hi.trans_le qk))
  have index(t:ℕ)(ht:t<K):j+t*q<k:=by
    have endpt:=Nat.mul_le_mul_right q (show t+1≤K from ht)
    rw [Nat.succ_mul] at endpt
    have fit':K*q≤k:=by simpa only [Nat.mul_comm] using fit
    omega
  have step(t:ℕ)(ht:t+1<K):X (j+(t+1)*q)-X (j+t*q)=e:=by
    have right:=track.congruent _ (index (t+1) ht)
    have left:=track.congruent _ (index t (by omega))
    have gap:=right.sub left
    have eq:X 0+((j+(t+1)*q:ℕ):ℤ)*D-(X 0+((j+t*q:ℕ):ℤ)*D)=(q:ℤ)*D:=by push_cast;ring
    rw [eq,relation] at gap
    have trivial:a*(N:ℤ)+e≡e [ZMOD (N:ℤ)]:=Int.modEq_iff_dvd.mpr ⟨-a,by ring⟩
    exact Erdos169Cyclic.small_lift (track.bounds _ (index t (by omega))).1 (track.bounds _ (index t (by omega))).2
      (track.bounds _ (index (t+1) ht)).1 (track.bounds _ (index (t+1) ht)).2 seam (gap.trans trivial)
  have affine(t:ℕ)(ht:t<K):X (j+t*q)=X j+(t:ℤ)*e:=by
    induction t with
    | zero=>simp
    | succ t ih=>have eq:=step t ht;have prev:=ih (by omega);push_cast;linear_combination eq+prev
  refine ⟨j,jq,fun t ht=>⟨index t ht,?_,affine t ht⟩⟩
  apply le_trans _ low
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
  rw [affine t ht];have less:=mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg t) sign;omega
end Erdos169Localized

/- Transfer the local finite cyclic hitting sets to ordinary digits. -/
namespace Erdos169Localized
open Finset
structure BandData (b:ℕ) where
  S : ℕ
  T : ℕ
  K : ℕ
  H : Finset (ZMod (aux T))
  θ : ZMod (aux T)
  nonempty : 0<K
  hit : ∀p:ℕ,p.Prime→p≤T→∀e:ℤ,IsCoprime (p:ℤ) e→∀a:ZMod (aux T),∃j:Fin K,a+(j.val:ZMod (aux T))*e∈H
def BandData.excluded {b:ℕ}(B:BandData b):Finset ℕ:=holes b B.S (aux B.T) B.θ B.H
theorem localized_conflict {b M k q p:ℕ}{D a e:ℤ}{X:ℕ→ℤ}(B:BandData b)(bn:0<b)(qp:0<q)
    (tr:Track b M k D X)(avoid:∀i<k,(X i).toNat∉B.excluded)(fit:q*B.K≤k)(sq:B.S≤q)
    (cop:IsCoprime a (q:ℤ))(rel:(q:ℤ)*D=a*b+e)(small:(q:ℤ)*|e|≤b)(seam:|e|≤M)(sign:e≤0)
    (prime:p.Prime)(pt:p≤B.T)(unit:IsCoprime (p:ℤ) e):False:=by
  obtain ⟨l,lq,part⟩:=localized_negative tr bn qp B.nonempty fit cop rel small seam sign
  obtain ⟨j,ok⟩:=B.hit p prime pt e unit (B.θ+(X l:ZMod (aux B.T)))
  let i:=l+j.val*q
  obtain ⟨ik,low,eq⟩:=part _ j.isLt
  have bx:=tr.bounds i ik
  have pos:0≤X i:=(Int.natCast_nonneg M).trans bx.1
  have nat:((X i).toNat:ℤ)=X i:=Int.toNat_of_nonneg pos
  have smallBand:(B.S:ℤ)*X i≤3*b:=(mul_le_mul_of_nonneg_right (by exact_mod_cast sq) pos).trans low
  apply avoid i ik
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (by omega),by exact_mod_cast (nat ▸ smallBand)⟩
  · have id: (B.θ+((X i).toNat:ZMod (aux B.T)))=B.θ+X l+(j.val:ZMod (aux B.T))*e:=by
      have same:X i=X l+(j.val:ℤ)*e:=eq
      rw [←Int.cast_natCast,nat,same];push_cast;ring
    rw [id];exact ok
def Unwrap (b k:ℕ)(U:Finset ℕ):Prop:=
  ∀(X:ℕ→ℕ)(D:ℤ),(∀i<k,X i∈U)→(∀i<k,(X i:ℤ)≡X 0+(i:ℤ)*D [ZMOD (b:ℤ)])→
    ∃s:ℤ,∀i<k,(X i:ℤ)=(X 0:ℤ)+i*s
theorem unwrap_criterion {b k R M:ℕ}(prime:b.Prime)(rp:0<R)(rb:R<b)
    (U:Finset ℕ)(bounds:∀x∈U,M≤x ∧ x<b)(cut: b/(R+1)≤M)
    (charts:∀q:ℕ,2≤q→q≤R→∃B:BandData b,B.S≤q ∧ q≤B.T ∧ q*B.K≤k ∧ ∀x∈U,x∉B.excluded):
    Unwrap b k U:=by
  intro X D inc mx
  obtain ⟨q,qp,qr,a,e,cop,rel,err⟩:=approximate rp prime.pos D
  have tr:Track b M k D (fun i=>(X i:ℤ)):=⟨fun i hi=>by exact_mod_cast bounds _ (inc i hi),mx⟩
  have seam:|e|≤(M:ℤ):=by
    have ec: (e.natAbs:ℤ)=|e|:=Int.natCast_natAbs ..
    rw [←ec] at err
    have v: (R+1)*e.natAbs≤b:=by exact_mod_cast err
    have nat:e.natAbs≤b/(R+1):=(Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by simpa only [Nat.mul_comm] using v)
    rw [←ec];exact_mod_cast nat.trans cut
  have localErr:(q:ℤ)*|e|≤b:=(mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega:q≤R+1)) (abs_nonneg e)).trans err
  by_cases one:q=1
  · subst q
    simp only [Int.natCast_one,one_mul] at rel
    refine ⟨e,?_⟩
    intro i hi
    apply Erdos169Cyclic.unfold_path (b:ℤ) M (fun j=>(X j:ℤ)) i e seam
      (fun j le=>tr.bounds j (le.trans_lt hi)) _ i le_rfl
    intro j le
    have z:=(mx (j+1) (by omega)).sub (mx j (by omega))
    have gap:(X 0:ℤ)+(j+1:ℕ)*D-((X 0:ℤ)+j*D)=D:=by push_cast;ring
    rw [gap,rel] at z
    exact z.trans (Int.modEq_iff_dvd.mpr ⟨-a,by ring⟩)
  obtain ⟨B,sq,qt,fit,avoid⟩:=charts q (by omega) qr
  obtain ⟨p,pp,pd⟩:=Nat.exists_prime_and_dvd one
  have small:q<b:=qr.trans_lt rb
  have bn:Nat.Coprime b q:=prime.coprime_iff_not_dvd.mpr (fun d=>small.not_ge (Nat.le_of_dvd qp d))
  have copb:IsCoprime (b:ℤ) (q:ℤ):=Int.isCoprime_iff_nat_coprime.mpr (by simpa using bn)
  have unit:IsCoprime (p:ℤ) e:=(increment_coprime cop copb rel).symm.of_isCoprime_of_dvd_left (by exact_mod_cast pd)
  have fitp:p≤B.T:=(Nat.le_of_dvd qp pd).trans qt
  exfalso
  rcases le_or_gt e 0 with neg|pos
  · exact localized_conflict B prime.pos qp tr (fun i hi=>by simpa using avoid _ (inc i hi)) fit sq cop rel localErr seam neg pp fitp unit
  · apply localized_conflict B prime.pos qp (reverse_track tr) (fun i hi=>by simpa using avoid _ (inc (k-1-i) (by omega)))
      fit sq (a:=-a) (e:=-e) cop.neg_left ?_ (by simpa using localErr) (by simpa using seam) (by omega) pp fitp unit.neg_right
    linear_combination -rel
end Erdos169Localized

/- A uniform digit loss of order 1/sqrt(k) for the power-bound subsequence k=2·2^(4t). -/
namespace Erdos169Localized
open Finset
def radius (t:ℕ):ℕ:=2^(2*t)
def length (t:ℕ):ℕ:=2*radius t^2
def bandScale (i:ℕ):ℕ:=2^i
def bandLength (t i:ℕ):ℕ:=2^(4*t-i)
def bandParameter (t i:ℕ):ℕ:=2^t+2*bandScale i
theorem radius_pos (t:ℕ):0< radius t:=by unfold radius;positivity
theorem radius_double (t:ℕ):radius t=(2^t)^2:=by unfold radius;rw [←pow_mul,Nat.mul_comm]
theorem band_area {t i:ℕ}(it:i≤ 2*t):bandLength t i*bandScale i=radius t^2:=by
  simp only [bandLength,bandScale,radius,←pow_add,←pow_mul];congr 1;omega
theorem total_budget (t:ℕ):(∑i:Fin (2*t+1),(96*bandParameter t i+1))≤ 1000*radius t:=by
  let J:=2*t+1
  let r:=radius t
  let n:=2^t
  have geom:(∑i:Fin J,bandScale i)+1=2*r:=by
    rw [Fin.sum_univ_eq_sum_range]
    simpa [bandScale,J,r,radius,pow_succ,Nat.mul_comm] using geom_sum_mul_add (1:ℕ) (2*t+1)
  have nt:t≤ n:=by change t≤ 2^t;exact (Nat.lt_two_pow_self ..).le
  have np:0< n:=by dsimp [n];positivity
  have jle:J≤ 3*n:=by dsimp [J];omega
  have sq:r=n^2:=radius_double t
  have prod:=Nat.mul_le_mul_right n jle
  have boundJ:J≤ 3*r:=by nlinarith only [jle,sq,Nat.mul_le_mul_left n (show 1≤ n from np)]
  change (∑i:Fin J,(96*(n+2*bandScale i)+1))≤ 1000*r
  simp only [Nat.mul_add,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum,Nat.mul_one]
  nlinarith only [prod,boundJ,geom,sq]
theorem band_exists (t b:ℕ)(prime:b.Prime)(large:radius t< b):
    ∃U:Finset ℕ,U⊆range b ∧ Unwrap b (length t) U ∧
      (b-U.card)*radius t≤ 16001*b:=by
  classical
  let r:=radius t
  let J:=2*t+1
  have rp:0< r:=radius_pos t
  have sfit(i:Fin J):bandScale i≤ r:=Nat.pow_le_pow_right (by decide) (show i.val≤ 2*t from Nat.le_of_lt_succ i.isLt)
  have tpos(i:Fin J):0< bandParameter t i:=by unfold bandParameter;positivity
  have limits(i:Fin J):bandLength t i≤(bandParameter t i)^4:=by
    calc 2^(4*t-i.val)≤ 2^(4*t):=Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
         _ = (2^t)^4:=by rw [←pow_mul,Nat.mul_comm t 4]
         _ ≤ _:=Nat.pow_le_pow_left (Nat.le_add_right ..) _
  have obtainBand(i:Fin J):∃B:BandData b,B.S=bandScale i ∧ B.T=bandParameter t i ∧ B.K=bandLength t i ∧
      B.excluded.card*r^2≤ 16*b*(96*bandParameter t i+1):=by
    have sp:0< bandScale i:=by unfold bandScale;positivity
    have kp:0< bandLength t i:=by unfold bandLength;positivity
    obtain ⟨H,θ,cost,hit⟩:=specific_band b _ _ _ sp ((sfit i).trans large.le) (tpos i) kp (limits i)
    refine ⟨⟨_,_,_,H,θ,kp,hit⟩,rfl,rfl,rfl,?_⟩
    rwa [←band_area (Nat.le_of_lt_succ i.isLt)]
  choose B spec using obtainBand
  let M:=b/(r+1)
  let bad:Finset ℕ:=(range M)∪univ.biUnion (fun i:Fin J=>(B i).excluded)
  let U:=range b\bad
  have outside(x:ℕ)(m:x∈U):x∉bad:=(Finset.mem_sdiff.mp m).2
  have safe(i:Fin J){x:ℕ}(m:x∈U):x∉(B i).excluded:=fun bad=>outside x m
    (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,bad⟩))
  refine ⟨U,sdiff_subset,unwrap_criterion prime rp large U ?_ le_rfl ?_,?_⟩
  · intro x hx
    refine ⟨?_,mem_range.mp (mem_sdiff.mp hx).1⟩
    by_contra! low;exact outside x hx (mem_union_left _ (mem_range.mpr low))
  · intro q qtwo qr
    have qpos:0< q:=by omega
    let i:Fin J:=⟨Nat.log 2 q,by
      have le:=Nat.log_mono_right (b:=2) qr
      rw [show r=2^(2*t) from rfl,Nat.log_pow (by decide)] at le
      exact Nat.lt_succ_of_le le⟩
    have low:bandScale i≤ q:=Nat.pow_log_le_self 2 qpos.ne'
    have hi:q< 2*bandScale i:=by simpa [bandScale,i,pow_succ,Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide:1< 2) q
    obtain ⟨es,et,ek,_⟩:=spec i
    refine ⟨B i,es ▸ low,(by rw [et];exact hi.le.trans (Nat.le_add_left ..) : q≤ (B i).T),?_,fun _ hx=>safe i hx⟩
    rw [ek]
    calc q*bandLength t i≤(2*bandScale i)*bandLength t i:=Nat.mul_le_mul_right _ hi.le
         _ = _:=by rw [show 2*bandScale i*bandLength t i=2*(bandLength t i*bandScale i) by ring,
           band_area (Nat.le_of_lt_succ i.isLt)];rfl
  · have sumcost:(∑i:Fin J,(B i).excluded.card)*r^2≤ 16000*b*r:=by
      rw [Finset.sum_mul]
      have bound:=Finset.sum_le_sum (s:=(univ:Finset (Fin J))) (fun i _=>(spec i).2.2.2)
      rw [←Finset.mul_sum] at bound
      exact bound.trans ((Nat.mul_le_mul_left (16*b) (total_budget t)).trans_eq (by ring))
    have cancel:(∑i:Fin J,(B i).excluded.card)*r≤ 16000*b:=
      Nat.le_of_mul_le_mul_right (by simpa [pow_two,Nat.mul_assoc] using sumcost) rp
    have bound:bad.card≤ M+∑i:Fin J,(B i).excluded.card:=
      (card_union_le ..).trans (Nat.add_le_add (by simp) card_biUnion_le)
    have left:b-U.card≤ bad.card:=by
      have cover:(range b)⊆U∪bad:=by intro x hx;by_cases h:x∈bad;exact mem_union_right _ h;exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
      have card: b≤ U.card+bad.card:=by simpa using (card_le_card cover).trans (card_union_le ..)
      omega
    have head:M*r≤ b:=(Nat.mul_le_mul_left _ (Nat.le_succ r)).trans (Nat.div_mul_le_self b (r+1))
    exact (Nat.mul_le_mul_right r (left.trans bound)).trans (by rw [Nat.add_mul];omega)
end Erdos169Localized

/- A progression in an ordinary interval unwraps into affine lines in every
coordinate of a restricted radix box. -/
namespace Erdos169Grid
open Finset Erdos169Localized
def digit (b:ℕ):ℕ→ℕ→ℕ
  | 0,n=>n%b
  | j+1,n=>digit b j (n/b)
def box (b:ℕ)(U:Finset ℕ):ℕ→Finset ℕ
  | 0=>{0}
  | d+1=>(U×ˢbox b U d).image (fun x=>x.1+b*x.2)
theorem split_nat {b:ℕ}(_hb:0< b)(n:ℕ): (n%b:ℕ)+(b*(n/b))=n:=Nat.mod_add_div n b
theorem box_parts {b d n:ℕ}{U:Finset ℕ}(hb:0< b)(sub:U⊆range b)(hn:n∈box b U (d+1)):
    n%b∈U ∧ n/b∈box b U d:=by
  obtain ⟨⟨x,y⟩,h,rfl⟩:=mem_image.mp hn
  have ⟨hx,hy⟩:=mem_product.mp h
  have cap:=mem_range.mp (sub hx)
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt cap,Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt cap,zero_add]
  exact ⟨hx,hy⟩
theorem box_card {b:ℕ}{U:Finset ℕ}(hb:0< b)(sub:U⊆range b)(d:ℕ):(box b U d).card=U.card^d:=by
  induction d with
  | zero=>simp [box]
  | succ d ih=>
    rw [box,card_image_of_injOn,card_product,ih,pow_succ']
    rintro ⟨x,y⟩ h ⟨s,t⟩ g eq
    have xl:=mem_range.mp (sub (mem_product.mp h).1)
    have sl:=mem_range.mp (sub (mem_product.mp g).1)
    change x+b*y=s+b*t at eq
    have a:=congrArg (·%b) eq
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt xl,Nat.mod_eq_of_lt sl] at a
    have tails:b*y=b*t:=by omega
    exact Prod.ext a (Nat.eq_of_mul_eq_mul_left hb tails)
theorem box_bounded {b:ℕ}{U:Finset ℕ}(hb:0< b)(sub:U⊆range b)(d:ℕ):box b U d⊆range (b^d):=by
  induction d with
  | zero=>simp [box]
  | succ d ih=>
    intro n hn
    obtain ⟨_,h⟩:=box_parts hb sub hn
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hb).mp (by exact mem_range.mp (ih h)) |>.trans_eq (pow_succ b d).symm)
theorem digits_determine {b:ℕ}(hb:0< b)(d x y:ℕ)(hx:x< b^d)(hy:y< b^d)
    (same:∀j< d,digit b j x=digit b j y):x=y:=by
  induction d generalizing x y with
  | zero=>simp at hx hy;omega
  | succ d ih=>
    have low:=same 0 (Nat.succ_pos d)
    change x%b=y%b at low
    have hi:=ih (x/b) (y/b) ((Nat.div_lt_iff_lt_mul hb).mpr (by simpa only [pow_succ] using hx))
      ((Nat.div_lt_iff_lt_mul hb).mpr (by simpa only [pow_succ] using hy)) (fun j hj=>same (j+1) (by omega))
    rw [←split_nat hb x,←split_nat hb y,low,hi]
def Affine (k:ℕ)(Y:ℕ→ℕ):Prop:=∃v:ℤ,∀i< k,(Y i:ℤ)=Y 0+(i:ℤ)*v
theorem split_affine {b k:ℕ}{U:Finset ℕ}(bp:0< b)(two:2≤ k)(unwrap:Unwrap b k U)(Y:ℕ→ℕ)
    (aff:Affine k Y)(allowed:∀i< k,Y i%b∈U):
    Affine k (fun i=>Y i%b) ∧ Affine k (fun i=>Y i/b):=by
  obtain ⟨v,line⟩:=aff
  have mod (i:ℕ):((Y i%b:ℕ):ℤ)≡Y i [ZMOD (b:ℤ)]:=by exact_mod_cast Int.mod_modEq (Y i:ℤ) (b:ℤ)
  obtain ⟨w,low⟩:=unwrap _ v allowed (fun i hi=>(mod i).trans (by
    rw [line i hi];exact (mod 0).symm.add_right _))
  refine ⟨⟨w,low⟩,⟨((Y 1/b:ℕ):ℤ)-(Y 0/b:ℕ),?_⟩⟩
  have decomp(i:ℕ):((Y i%b:ℕ):ℤ)+b*((Y i/b:ℕ):ℤ)=Y i:=by exact_mod_cast split_nat bp (Y i)
  have rel(i:ℕ)(hi:i< k):(b:ℤ)*(((Y i/b:ℕ):ℤ)-(Y 0/b:ℕ))=(i:ℤ)*(v-w):=by
    have l:=low i hi
    change ((Y i%b:ℕ):ℤ)=((Y 0%b:ℕ):ℤ)+i*w at l
    linarith only [decomp i,decomp 0,line i hi,l]
  have one:=rel 1 (by omega)
  simp only [Nat.cast_one,one_mul] at one
  intro i hi
  change ((Y i/b:ℕ):ℤ)=((Y 0/b:ℕ):ℤ)+i*_
  apply mul_left_cancel₀ (by exact_mod_cast bp.ne' : (b:ℤ)≠0)
  have step:=rel i hi
  rw [←one] at step
  linarith only [step]
theorem all_affine {b k:ℕ}{U:Finset ℕ}(bp:0< b)(two:2≤ k)(sub:U⊆range b)(unwrap:Unwrap b k U)
    (d:ℕ)(Y:ℕ→ℕ)(aff:Affine k Y)(allowed:∀i< k,Y i∈box b U d):
    ∀j< d,Affine k (fun i=>digit b j (Y i)):=by
  induction d generalizing Y with
  | zero=>omega
  | succ d ih=>
    have parts(i:ℕ)(hi:i< k):=box_parts bp sub (allowed i hi)
    obtain ⟨lo,hi⟩:=split_affine bp two unwrap Y aff (fun i h=>(parts i h).1)
    intro j bound
    cases j with
    | zero=>exact lo
    | succ j=>exact ih (fun i=>Y i/b) hi (fun i h=>(parts i h).2) j (by omega)
theorem digit_lt {b:ℕ}(bp:0< b)(j n:ℕ):digit b j n< b:=by
  induction j generalizing n with
  | zero=>exact Nat.mod_lt n bp
  | succ j ih=>exact ih (n/b)
end Erdos169Grid

/- Dense translates of a radix norm restriction on any finite box. -/
namespace Erdos169Grid
open Finset Erdos169Hitting
theorem power_loss (b c d:ℕ)(cb:c≤ b):
    b^d*b ≤ c^d*b+d*(b-c)*b^d:=by
  have sum:c+(b-c)=b:=by omega
  induction d with
  | zero=>simp
  | succ d ih=>
    have old:=Nat.mul_le_mul_right b ih
    have gap:=Nat.mul_le_mul_right (b-c) (Nat.pow_le_pow_left cb d)
    have extra:=Nat.mul_le_mul_right b gap
    simp only [pow_succ]
    nlinarith only [old,extra,congrArg (fun x:ℕ=>c^d*b*x) sum]
theorem half_power {b c d:ℕ}(bp:0< b)(cb:c≤ b)(loss:2*d*(b-c)≤ b):b^d≤ 2*c^d:=by
  refine Nat.le_of_mul_le_mul_right (c:=b) ?_ bp
  · have estimate:=power_loss b c d cb
    have small:=Nat.mul_le_mul_right (b^d) loss
    nlinarith only [estimate,small]
theorem half_clear {p h:ℕ}(pp:0< p)(H:Finset (ZMod p))(loss:2*h*H.card≤ p):
    p^h≤ 2*(clearRange H h).card:=by
  let _ : NeZero p:=⟨pp.ne'⟩
  have sub:H.card≤ p:=by simpa only [ZMod.card] using card_le_univ H
  rw [count_clear pp]
  apply half_power pp (Nat.sub_le ..)
  simpa only [Nat.sub_sub_self sub] using loss
theorem shifted_norm {p h:ℕ}(pp:0< p)(H:Finset (ZMod p))(loss:2*h*H.card≤ p)
    (S:Finset ℕ)(F:ℕ→ℤ):
    ∃θ:ℤ,∃A:Finset ℕ,A⊆S ∧ S.card≤ 2*A.card ∧ ∀n∈A,clear H h (θ+F n):=by
  classical
  let P:=p^h
  have pos:0< P:=pow_pos pp h
  let _ : NeZero P:=⟨pos.ne'⟩
  let C:=clearRange H h
  let G:Finset (ZMod P):=C.image (fun n:ℕ=>(n:ZMod P))
  have cap {n:ℕ}(hn:n∈C):n< P:=(mem_clearRange.mp hn).1
  have gc:G.card=C.card:=by
    apply card_image_of_injOn;intro x hx y hy eq
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (cap hx),Nat.mod_eq_of_lt (cap hy)] using congrArg ZMod.val eq
  obtain ⟨v,small⟩:=Erdos169Hitting.shift_average S (fun n=>(F n:ZMod P)) Gᶜ
  let bad:=S.filter (fun n=>v+(F n:ZMod P)∈Gᶜ)
  let A:=S\bad
  have size:A.card=S.card-bad.card:=card_sdiff_of_subset (filter_subset ..)
  have bc:bad.card≤ S.card:=card_le_card (filter_subset ..)
  have loose:bad.card*P≤ S.card*(P-G.card):=by simpa only [Finset.card_compl,ZMod.card] using small
  have large:P≤ 2*G.card:=gc ▸ half_clear pp H loss
  have gcap:G.card≤ P:=by simpa only [ZMod.card] using card_le_univ G
  have lb:2*(P-G.card)≤ P:=by omega
  refine ⟨v.val,A,sdiff_subset,?_,?_⟩
  · have bound:=Nat.mul_le_mul_left S.card lb
    have twice:2*bad.card*P≤ S.card*P:=by nlinarith only [loose,bound]
    have:=Nat.le_of_mul_le_mul_right twice pos
    omega
  · intro n hn
    have hx:=mem_sdiff.mp hn
    have good:v+(F n:ZMod P)∈G:=by
      by_contra notGood
      exact hx.2 (mem_filter.mpr ⟨hx.1,mem_compl.mpr notGood⟩)
    obtain ⟨x,cx,id⟩:=mem_image.mp good
    have eq:((x:ℤ):ZMod P)=(((v.val:ℤ)+F n:ℤ):ZMod P):=by
      push_cast;rw [ZMod.natCast_zmod_val];exact id
    obtain ⟨a,ha⟩:=(ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp eq
    have val:(v.val:ℤ)+F n=(x:ℤ)+(p:ℤ)^h*a:=by
      change (v.val:ℤ)+F n-x=(p^h:ℕ)*a at ha
      push_cast at ha;omega
    rw [val,clear_periodic pp]
    exact (mem_clearRange.mp cx).2
end Erdos169Grid

/- A dense finite interval set avoiding long progressions. -/
namespace Erdos169Grid
open Finset Erdos169Localized Erdos169Hitting
def energy (b d n:ℕ):ℤ:=∑j:Fin d,((digit b j n:ℕ):ℤ)^2
theorem no_progression_in_box {b k d p h:ℕ}[Fact p.Prime]{U:Finset ℕ}(bp:0< b)
    (sub:U⊆range b)(unwrap:Unwrap b k U)(enough:p≤ k)(height:d*b^2< p^h)
    (H:Finset (ZMod p))(hit:HitsQuadratics p H)(θ:ℤ)(A:Finset ℕ)(inside:A⊆box b U d)
    (safe:∀n∈A,clear H h (θ+energy b d n)):
    ¬∃a e:ℕ,0< e ∧ ∀i< k,a+i*e∈A:=by
  rintro ⟨a,e,ep,all⟩
  have two:2≤ k:=(Fact.out:p.Prime).two_le.trans enough
  let Y(i:ℕ):=a+i*e
  have line:Affine k Y:=⟨e,fun i _=>by simp [Y]⟩
  have bx(i:ℕ)(hi:i< k):Y i∈box b U d:=inside (all i hi)
  have byDigit(j:Fin d):Affine k (fun i=>digit b j (Y i)):=all_affine bp two sub unwrap d Y line bx _ j.isLt
  choose v spec using byDigit
  let u(j:Fin d):ℤ:=digit b j (Y 0)
  have eq(j:Fin d)(i:ℕ)(hi:i< k):((digit b j (Y i):ℕ):ℤ)=u j+i*v j:=spec j i hi
  have moves:∃j,v j≠0:=by
    by_contra! zeros
    have digitEq(j:ℕ)(lt:j< d):digit b j (Y 1)=digit b j (Y 0):=by
      have rel:=eq ⟨j,lt⟩ 1 (by omega)
      rw [zeros,mul_zero,add_zero] at rel
      change ((digit b j (Y 1):ℕ):ℤ)=((digit b j (Y 0):ℕ):ℤ) at rel
      exact_mod_cast rel
    have bounded(i:ℕ)(ik:i< k):Y i< b^d:=mem_range.mp (box_bounded bp sub _ (bx i ik))
    have bad:=digits_determine bp d (Y 1) (Y 0) (bounded _ (by omega)) (bounded _ (by omega)) digitEq
    simp [Y] at bad;omega
  have bound(j:Fin d):(v j)^2≤(b:ℤ)^2:=by
    have first:=eq j 1 (by omega)
    simp only [Nat.cast_one,one_mul,u] at first
    have high0:((digit b j (Y 0):ℕ):ℤ)< b:=by exact_mod_cast digit_lt bp (j:ℕ) (Y 0)
    have high1:((digit b j (Y 1):ℕ):ℤ)< b:=by exact_mod_cast digit_lt bp (j:ℕ) (Y 1)
    exact sq_le_sq' (by omega) (by omega)
  have total:(∑j:Fin d,(v j)^2)<(p:ℤ)^h:=by
    have crit:(d:ℤ)*b^2<(p:ℤ)^h:=by exact_mod_cast height
    refine lt_of_le_of_lt ?_ crit
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum (s:=(univ:Finset (Fin d))) (fun j _=>bound j)
  apply no_grid_line H hit u v θ enough moves total
  intro i hi
  have norm:energy b d (Y i)=∑j:Fin d,(u j+(i:ℤ)*v j)^2:=Finset.sum_congr rfl (fun j _=>congrArg (·^2) (eq j i hi))
  rw [←norm]
  exact safe _ (all i hi)
theorem dense_free {b k d p h:ℕ}[Fact p.Prime]{U:Finset ℕ}
    (bp:0< b)(sub:U⊆range b)(unwrap:Unwrap b k U)(enough:p≤ k)
    (dim:2*d*(b-U.card)≤ b)(depth:2*h*(12*(Nat.log 2 p+1))≤ p)(height:d*b^2< p^h):
    ∃A:Finset ℕ,A⊆range (b^d) ∧ b^d≤ 4*A.card ∧ ¬∃a e:ℕ,0< e ∧ ∀i< k,a+i*e∈A:=by
  obtain ⟨H,hsize,hit⟩:=small_quadratic_hits p
  obtain ⟨θ,A,bs,duplicate,ok⟩:=shifted_norm (Fact.out:p.Prime).pos H ((Nat.mul_le_mul_left (2*h) hsize).trans depth)
    (box b U d) (energy b d)
  have count:=half_power bp (by simpa using card_le_card sub : U.card≤ b) dim
  rw [box_card bp sub] at duplicate
  exact ⟨A,fun _ hx=>box_bounded bp sub d (bs hx),by omega,no_progression_in_box bp sub unwrap enough height H hit θ A bs ok⟩
end Erdos169Grid

/- Explicit parameter choices for the quadratic-digit construction. -/
namespace Erdos169Grid
open Erdos169Localized Finset
theorem scaled_box (t:ℕ)(start:16≤ t):
    ∃b d:ℕ,0< b ∧ (radius t:ℝ)^3*Real.log 2≤ 800000000*((d:ℝ)*Real.log b) ∧
      ∃S:Finset ℕ,S⊆range (b^d) ∧ b^d≤ 4*S.card ∧
        ¬∃a e:ℕ,0< e ∧ ∀i< length t,a+i*e∈S:=by
  let r:=radius t
  let d:=r/100000
  let W:=2000*(t+1)
  let a:=r^2/W
  let h:=2*a+4
  have rp:0< r:=radius_pos t
  have base:200000≤ r:=by
    have le:=Nat.pow_le_pow_right (n:=2) (by decide) (show 18≤ 2*t by omega)
    exact (by decide:200000≤ 2^18).trans le
  have dr:d*100000≤ r:=Nat.div_mul_le_self ..
  have wide:r≤ 200000*d:=by dsimp [d];omega
  have dp:d≤ r:=by omega
  have wp:0< W:=by dsimp [W];omega
  have capacity:W≤ r^2:=by
    have n1:t+1≤ 2^t:=Nat.lt_two_pow_self
    have n2:2000≤ 2^t:=(by decide:2000≤ 2^16).trans (Nat.pow_le_pow_right (by decide) start)
    have nr:=Nat.mul_le_mul n2 n1
    change 2000*(t+1)≤ r^2
    exact nr.trans ((show 2^t*2^t=r by dsimp [r];rw [radius_double t,pow_two]).le.trans (by nlinarith only [rp]))
  have ap:0< a:=(Nat.div_pos capacity wp)
  have aw:a*W≤ r^2:=Nat.div_mul_le_self ..
  have lower:r^2≤ 2*a*W:=by
    have next:r^2<(a+1)*W:=by
      exact (Nat.div_lt_iff_lt_mul wp).mp (Nat.lt_succ_self a)
    exact next.le.trans (Nat.mul_le_mul_right W (by omega))
  have rs: r^2=2^(4*t):=by dsimp [r,radius];rw [←pow_mul];congr 1;omega
  have ks:length t=2^(4*t+1):=by change 2*r^2=_;rw [rs,pow_succ,Nat.mul_comm]
  obtain ⟨p,prime,pl,pr⟩:=Nat.exists_prime_lt_and_le_two_mul (r^2) (by positivity)
  have : Fact p.Prime:=⟨prime⟩
  have big:3≤ p:=by nlinarith only [pl,base]
  have fit:p≤ length t:=pr
  have lg:Nat.log 2 p≤ 4*t+1:=by
    have := Nat.log_mono_right (b:=2) fit
    rwa [ks,Nat.log_pow (by decide)] at this
  have deep:2*h*(12*(Nat.log 2 p+1))≤ p:=by
    have estimate:=Nat.mul_le_mul_left (2*h*12) (show Nat.log 2 p+1≤ 4*(t+1) by omega)
    dsimp [W] at aw capacity
    dsimp [h] at estimate ⊢
    nlinarith only [estimate,aw,capacity,pl]
  obtain ⟨b,br,bl,bu⟩:=Nat.exists_prime_lt_and_le_two_mul (p^a) (by positivity)
  have pb:p≤ p^a:=by simpa using Nat.pow_le_pow_right (n:=p) prime.pos (show 1≤ a from ap)
  have high:r< b:=lt_of_le_of_lt ((show r≤ r^2 by nlinarith only [rp]).trans (pl.le.trans pb)) bl
  obtain ⟨U,sub,unwrap,loss⟩:=band_exists t b br high
  have dim:2*d*(b-U.card)≤ b:=by
    apply Nat.le_of_mul_le_mul_right (c:=r) _ rp
    change (b-U.card)*r≤16001*b at loss
    have upper:=Nat.mul_le_mul_left (2*d) loss
    have upper':=Nat.mul_le_mul_right b (show 2*d*16001≤ r by linarith only [dr])
    nlinarith only [upper,upper']
  have depth:d*b^2< p^h:=by
    have dsmall:d≤ p:=dp.trans ((show r≤ r^2 by nlinarith only [rp]).trans pl.le)
    have bs:=Nat.pow_le_pow_left bu 2
    have dn:=Nat.mul_le_mul dsmall bs
    have extra:4*p< p^4:=by nlinarith only [big,Nat.pow_le_pow_left big 3,Nat.mul_le_mul_left p (Nat.pow_le_pow_left big 3)]
    have strict:=Nat.mul_lt_mul_of_pos_left extra (pow_pos prime.pos (2*a))
    change _< p^(2*a+4)
    rw [pow_add]
    rw [mul_comm 2 a,pow_mul] at strict ⊢
    nlinarith only [dn,strict]
  refine ⟨b,d,br.pos,?_,dense_free br.pos sub unwrap fit dim deep depth⟩
  have lp:(4*(t:ℝ))*Real.log 2≤ Real.log p:=by
    have nat:2^(4*t)≤ p:=rs ▸ pl.le
    have real:(2:ℝ)^(4*t)≤ p:=by exact_mod_cast nat
    have le:=Real.log_le_log (by positivity) real
    simpa [Real.log_pow] using le
  have lb:(a:ℝ)*Real.log p≤ Real.log b:=by
    have cmp:(p:ℝ)^a≤ b:=by exact_mod_cast bl.le
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) cmp
  have count:(r:ℝ)^2≤ 4000*(a:ℝ)*((t:ℝ)+1):=by
    have out:r^2≤ 4000*a*(t+1):=by dsimp [W] at lower;nlinarith only [lower]
    exact_mod_cast out
  have one:(1:ℝ)≤ t:=by exact_mod_cast (show 1≤ t by omega)
  have bound1:(r:ℝ)^2≤ 4000*(a:ℝ)*(4*(t:ℝ)):=by nlinarith only [count,mul_nonneg (Nat.cast_nonneg a) (sub_nonneg.mpr one)]
  have l0:0≤ Real.log 2:=Real.log_nonneg (by norm_num)
  have r2:(r:ℝ)^2*Real.log 2≤ 4000*Real.log b:=by
    have s:=mul_le_mul_of_nonneg_right bound1 l0
    have m:=mul_le_mul_of_nonneg_left lp (Nat.cast_nonneg a)
    linarith
  have dc:(r:ℝ)≤ 200000*(d:ℝ):=by exact_mod_cast wide
  have L:=mul_le_mul_of_nonneg_left r2 (Nat.cast_nonneg r)
  have R:=mul_le_mul_of_nonneg_right dc (Real.log_nonneg (by exact_mod_cast br.pos : (1:ℝ)≤b))
  change (r:ℝ)^3*Real.log 2≤_
  nlinarith only [L,R]
end Erdos169Grid

/- Moving a finite digit set through a fixed harmonic window. -/
namespace Erdos169Languages
open Finset
open scoped ENNReal
variable {k M N:ℕ}

def moving (S:Finset ℕ)(M N h:ℕ):Finset ℕ:=
  (Finset.Icc (N+1) M).filter (fun d=>∃i∈S,M+i=h+d)

theorem moving_free {S:Finset ℕ}(hk:3 ≤ k)(good:¬OMA.S_erdos_169.HasAP (S:Set ℕ) k)(h:ℕ):
    ¬OMA.S_erdos_169.HasAP (moving S M N h:Set ℕ) k:=by
  rintro ⟨a,e,ep,seq⟩
  have elem(j:ℕ)(hj:j<k):∃i∈S,M+i=h+(a+j*e):=
    (Finset.mem_filter.mp (seq j hj)).2
  obtain ⟨i,hi,id⟩:=elem 0 (by omega)
  simp only [Nat.zero_mul,Nat.add_zero] at id
  apply good
  refine ⟨i,e,ep,fun j hj=>?_⟩
  obtain ⟨v,hv,eq⟩:=elem j hj
  have vj:v=i+j*e:=by omega
  exact vj ▸ hv

theorem moving_columns {S:Finset ℕ}(sub:S⊆Finset.range M){d:ℕ}(di:d∈Finset.Icc (N+1) M):
    ((Finset.range (2*M)).filter fun h=>d∈moving S M N h).card=S.card:=by
  classical
  obtain ⟨lo,hi⟩:=Finset.mem_Icc.mp di
  let f(i:ℕ):=M+i-d
  have eq:((Finset.range (2*M)).filter fun h=>d∈moving S M N h)=S.image f:=by
    ext h
    constructor
    · intro hh
      obtain ⟨i,ih,id⟩:=(Finset.mem_filter.mp (Finset.mem_filter.mp hh).2).2
      exact Finset.mem_image.mpr ⟨i,ih,by dsimp [f];omega⟩
    · intro hh
      obtain ⟨i,ih,rfl⟩:=Finset.mem_image.mp hh
      have it:=Finset.mem_range.mp (sub ih)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [f];omega),
        Finset.mem_filter.mpr ⟨di,i,ih,by dsimp [f];omega⟩⟩
  rw [eq]
  apply Finset.card_image_of_injective
  intro x y eq
  dsimp [f] at eq
  omega

theorem shift_average {S:Finset ℕ}(sub:S⊆Finset.range M)(N:ℕ)(g:ℕ→ℝ):
    (S.card:ℝ)*(∑d∈Finset.Icc (N+1) M,g d)=
    ∑h∈Finset.range (2*M),∑d∈moving S M N h,g d:=by
  classical
  symm
  calc _ = ∑h∈Finset.range (2*M),∑d∈Finset.Icc (N+1) M,if d∈moving S M N h then g d else 0:=by
            apply sum_congr rfl
            intro h _
            rw [←Finset.sum_filter]
            apply sum_congr _ (by intros;rfl)
            ext d
            simp [moving, and_assoc]; tauto
       _ = ∑d∈Finset.Icc (N+1) M,∑h∈Finset.range (2*M),if d∈moving S M N h then g d else 0:=sum_comm
       _ = ∑d∈Finset.Icc (N+1) M,(S.card:ℝ)*g d:=by
            apply sum_congr rfl
            intro d dd
            rw [←Finset.sum_filter,Finset.sum_const,moving_columns sub dd,nsmul_eq_mul]
       _ = _:= (Finset.mul_sum ..).symm

end Erdos169Languages

/- Extract a finite harmonic-sum witness from a dense interval set by translation. -/
namespace Erdos169Grid
open Finset Erdos169Languages
theorem harmonic_window (M:ℕ):Real.log M≤∑n∈Icc 1 M,(n:ℝ)⁻¹:=by
  have log:=log_le_harmonic_floor (M:ℝ) (Nat.cast_nonneg M)
  rw [Nat.floor_natCast] at log
  convert log using 1
  rw [harmonic]
  push_cast
  symm
  apply Finset.sum_bij (fun i _=>i+1)
  · intro i hi;exact mem_Icc.mpr ⟨by omega,mem_range.mp hi⟩
  · intro i _ j _ eq;omega
  · intro n hn;obtain ⟨lo,hi⟩:=mem_Icc.mp hn;exact ⟨n-1,mem_range.mpr (by omega),by omega⟩
  · intro i _;push_cast;rfl
theorem harmonic_witness {k M:ℕ}(mp:0< M)(hk:3≤ k)(S:Finset ℕ)(sub:S⊆range M)
    (frac:M≤ 4*S.card)(free:¬∃a e:ℕ,0< e ∧ ∀i< k,a+i*e∈S):
    ∃A:Finset ℕ,0∉A ∧ (¬∃a e:ℕ,0< e ∧ ∀i< k,a+i*e∈A) ∧
      Real.log M≤ 8*(∑n∈A,(n:ℝ)⁻¹):=by
  classical
  let mass(h:ℕ):ℝ:=∑n∈moving S M 0 h,(n:ℝ)⁻¹
  obtain ⟨h,_,large⟩:∃h∈range (2*M),Real.log M≤ 8*mass h:=by
    by_contra! small
    have pos:(0:ℝ)< M:=by exact_mod_cast mp
    have nonneg:0≤ Real.log (M:ℝ):=Real.log_nonneg (by exact_mod_cast mp)
    have compare:=(mul_le_mul_of_nonneg_right (by exact_mod_cast frac : (M:ℝ)≤ 4*S.card) nonneg)
    have lower:=mul_le_mul_of_nonneg_left (harmonic_window M) (Nat.cast_nonneg S.card)
    have avg:=Erdos169Languages.shift_average sub 0 (fun n:ℕ=>(n:ℝ)⁻¹)
    change (S.card:ℝ)*(∑n∈Icc 1 M,(n:ℝ)⁻¹)=∑h∈range (2*M),mass h at avg
    have upper:=Finset.sum_lt_sum_of_nonempty (s:=range (2*M)) (nonempty_range_iff.mpr (by omega))
      (f:=fun h=>8*mass h) (g:=fun _=>Real.log (M:ℝ)) small
    rw [←Finset.mul_sum,←avg] at upper
    simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at upper
    linarith
  refine ⟨moving S M 0 h,?_,moving_free hk free h,large⟩
  intro z
  have:= (mem_Icc.mp (mem_filter.mp z).1).1
  omega
end Erdos169Grid

/- The finite harmonic witnesses imply the power lower bound for every large length. -/
namespace Erdos169Grid
open Erdos169Localized Finset Filter
open scoped ENNReal
theorem all_lengths {k:ℕ}(start:2^65≤ k):
    ∃A:Finset ℕ,0∉A ∧ (¬∃a e:ℕ,0< e ∧ ∀i< k,a+i*e∈A) ∧
      (Real.log 2/1280000000000)*((k:ℝ)*Real.sqrt k)≤∑n∈A,(n:ℝ)⁻¹:=by
  let m:=Nat.log 2 k
  let t:=(m-1)/4
  let r:=radius t
  have km:65≤ m:=by
    have v:=Nat.log_mono_right (b:=2) start
    rwa [Nat.log_pow (by decide)] at v
  have t16:16≤ t:=by dsimp [t];omega
  have index:4*t+1≤ m:=by dsimp [t];omega
  have next:m+1≤ 4*t+5:=by dsimp [t];omega
  have kp:0< k:=by omega
  have id:length t=2^(4*t+1):=by
    change 2*(2^(2*t))^2=_
    rw [←pow_mul,pow_succ,Nat.mul_comm 2];congr 2;omega
  have below:length t≤ k:=by
    rw [id];exact (Nat.pow_le_pow_right (by decide) index).trans (Nat.pow_log_le_self 2 kp.ne')
  have above:k≤ 32*r^2:=by
    calc k ≤ 2^(m+1):=(Nat.lt_pow_succ_log_self (by decide:1< 2) k).le
         _ ≤ 2^(4*t+5):=Nat.pow_le_pow_right (by decide) next
         _ = 32*r^2:=by
           dsimp [r,radius];rw [pow_add,←pow_mul];norm_num;ring_nf
  have minK:3≤ length t:=by
    rw [id];exact (by decide:3≤ 2^2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨b,d,bpos,size,S,sub,dense,free⟩:=scaled_box t t16
  obtain ⟨A,pos,avoid,mass⟩:=harmonic_witness (pow_pos bpos d) minK S sub dense free
  refine ⟨A,pos,fun ⟨a,e,ep,rows⟩=>avoid ⟨a,e,ep,fun i hi=>rows i (hi.trans_le below)⟩,?_⟩
  have large:(k:ℝ)≤ 32*(r:ℝ)^2:=by exact_mod_cast above
  have root:Real.sqrt k≤ 6*(r:ℝ):=by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by linarith only [large,sq_nonneg (r:ℝ)]⟩
  have product: (k:ℝ)*Real.sqrt k≤ 200*(r:ℝ)^3:=by
    have prod:=mul_le_mul large root (Real.sqrt_nonneg _) (by positivity)
    nlinarith only [prod,pow_nonneg (Nat.cast_nonneg (α:=ℝ) r) 3]
  have mp:=mul_le_mul_of_nonneg_left product (Real.log_nonneg (by norm_num : (1:ℝ)≤ 2))
  push_cast at mass
  rw [Real.log_pow] at mass
  change (r:ℝ)^3*Real.log 2≤_ at size
  linarith only [mp,size,mass]
end Erdos169Grid

open scoped ENNReal
open Filter
theorem OMA.solution : OMA.R_erdos_169_R1.H1 := by
  refine ⟨Real.log 2 / 1280000000000, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2^65 : ℕ)] with k hk
  obtain ⟨A, pos, good, bound⟩ := Erdos169Grid.all_lengths hk
  have eligible : (∀ n ∈ (A : Set ℕ), 0 < n) ∧ ¬ OMA.S_erdos_169.HasAP (A : Set ℕ) k :=
    ⟨fun n hn => Nat.pos_of_ne_zero (fun eq => pos (eq ▸ hn)), good⟩
  have cap : (∑' n : ↥A, (1 : ENNReal) / (n.val : ℕ)) ≤ OMA.S_erdos_169.f k :=
    le_iSup_of_le (A : Set ℕ) (le_iSup_of_le eligible le_rfl)
  refine (ENNReal.ofReal_le_ofReal bound).trans (le_trans ?_ cap)
  rw [tsum_fintype, Finset.sum_coe_sort A (fun n : ℕ => (1 : ENNReal) / n),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  apply Finset.sum_le_sum
  intro n hn
  rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast eligible.1 n hn), one_div]
  simp
