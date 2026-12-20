import OMAStatements.S_oeis_a395513
import Mathlib
-- Assembled root: reduction R1 by @priit2000, R1.H1 by @dogaozden (#214117), R1.H2 by @damred (PR #303799).
-- Minified (comments, hex literals, spacing) to fit the size cap.
namespace OMAR1
open OMA.S_oeis_a395513
def H1:Prop:=∀ j:ℕ,3000 < j→Q 6 j*95 ≤ 30*j
def H2:Prop:=∀ j:ℕ,1 ≤ j →
  Q 30 j*7109105 ≤ Q 30 7109105*j∧(j < 7109105→Q 30 j*7109105 < Q 30 7109105*j)
lemma record_of_bounds {N k c:ℕ} (hk:0 < k) (hc:Q N k=c)
    (upper:∀ j:ℕ,1 ≤ j→Q N j*k ≤ c*j)
    (earlier:∀ j:ℕ,1 ≤ j→j < k→Q N j*k < c*j) :
    IsLeast {k:ℕ | 1 ≤ k∧∀ j:ℕ,1 ≤ j →
      (Q N j:ℚ) / j ≤ (Q N k:ℚ) / k} k:=by
  refine ⟨⟨hk,?_⟩,?_⟩
  · intro j hj
    rw [div_le_div_iff₀ (by exact_mod_cast hj:(0:ℚ) < j)
      (by exact_mod_cast hk:(0:ℚ) < k),hc]
    exact_mod_cast upper j hj
  · intro j ⟨hj,hmax⟩
    by_contra! hlt
    have h:=hmax k hk
    rw [div_le_div_iff₀ (by exact_mod_cast hk:(0:ℚ) < k)
      (by exact_mod_cast hj:(0:ℚ) < j),hc] at h
    have:c*j ≤ Q N j*k:=by exact_mod_cast h
    exact (earlier j hj hlt).not_ge this
lemma sig_calc (m:ℕ):sig m=m.primeFactors.val.map (fun p => m.primeFactorsList.count p):=by
  simp [sig]
lemma base_of_singleton {m e:ℕ} (hm:0 < m) (h:sig m={e}) :
    ∃ p:ℕ,p.Prime∧m=p^e:=by
  have hc:m.primeFactors.card=1:=by
    simpa [sig] using congrArg Multiset.card h
  obtain ⟨p,hp⟩:=Finset.card_eq_one.mp hc
  have hmem:p ∈ m.primeFactors:=by simp [hp]
  have hv:m.factorization p=e:=by simpa [sig,hp] using h
  refine ⟨p,(Nat.mem_primeFactors.mp hmem).1,?_⟩
  simpa [hp,hv] using Nat.prod_primeFactors_pow_factorization hm.ne'
lemma sig_two_pow {e:ℕ} (he:0 < e):sig (2^e)={e}:=by
  simp [sig,Nat.primeFactors_prime_pow he.ne' Nat.prime_two,
    Nat.prime_two]
lemma scaled_base {p e:ℕ} (hp:2 ≤ p) (he:2 ≤ e):(p - 1)*2^e ≤ p^e:=by
  obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le hp
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le he
  have h:(2+u - 1)*2^2 ≤ (2+u)^2:=by
    rw [show 2+u - 1=1+u by omega]
    nlinarith [Nat.zero_le (u*u)]
  rw [pow_add,pow_add]
  simpa only [← Nat.mul_assoc] using Nat.mul_le_mul h
    (Nat.pow_le_pow_left (by omega:2 ≤ 2+u) d)
lemma prime_power_bound {e:ℕ} (he:2 ≤ e) (j:ℕ) :
    Q (2^e) j ≤ j / 2^e:=by
  let s:=Finset.Icc 1 (j / 2^e)
  have sub:((Finset.Icc 1 j).filter fun m => sig m=sig (2^e)) ⊆
      s.image (fun i => (i+1)^e):=by
    intro m hm
    obtain ⟨hi,hs⟩:=Finset.mem_filter.mp hm
    obtain ⟨hm1,hmj⟩:=Finset.mem_Icc.mp hi
    obtain ⟨p,hp,rfl⟩:=base_of_singleton hm1 (hs.trans (sig_two_pow (by omega)))
    refine Finset.mem_image.mpr ⟨p - 1,Finset.mem_Icc.mpr ⟨by have:=hp.two_le; omega,
      (Nat.le_div_iff_mul_le (by positivity)).mpr ((scaled_base hp.two_le he).trans hmj)⟩,?_⟩
    rw [Nat.sub_add_cancel hp.one_lt.le]
  exact (Finset.card_le_card sub).trans
    (Finset.card_image_le.trans (by simp [s]))
lemma power_record {e:ℕ} (he:2 ≤ e) :
    IsLeast {k:ℕ | 1 ≤ k∧∀ j:ℕ,1 ≤ j →
      (Q (2^e) j:ℚ) / j ≤ (Q (2^e) k:ℚ) / k} (2^e):=by
  have hpos:0 < 2^e:=by positivity
  have upper (j:ℕ):Q (2^e) j*2^e ≤ j :=
    (Nat.le_div_iff_mul_le hpos).mp (prime_power_bound he j)
  have hk:Q (2^e) (2^e)=1:=by
    have h1:0 < Q (2^e) (2^e):=Finset.card_pos.mpr
      ⟨2^e,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos,le_rfl⟩,rfl⟩⟩
    have h2:=prime_power_bound he (2^e)
    rw [Nat.div_self hpos] at h2
    omega
  refine record_of_bounds hpos hk (fun j _ => by simpa using upper j) ?_
  intro j hj hjk
  have h:=prime_power_bound he j
  rw [Nat.div_eq_of_lt hjk] at h
  simp [Nat.eq_zero_of_le_zero h]
  omega
lemma one_record :
    IsLeast {k:ℕ | 1 ≤ k∧∀ j:ℕ,1 ≤ j →
      (Q 1 j:ℚ) / j ≤ (Q 1 k:ℚ) / k} 1:=by
  refine record_of_bounds (c:=1) (by decide) (by simp only [Q,sig_calc]; decide +kernel) ?_ (by omega)
  intro j hj
  simpa [Q] using (Finset.card_filter_le (Finset.Icc 1 j) (fun m => sig m=sig 1))
lemma prime_record :
    IsLeast {k:ℕ | 1 ≤ k∧∀ j:ℕ,1 ≤ j →
      (Q 2 j:ℚ) / j ≤ (Q 2 k:ℚ) / k} 3:=by
  have hs:sig 2={1}:=by rw [sig_calc]; decide +kernel
  have bound (j:ℕ):Q 2 j ≤ 1+(j-1)/2:=by
    let s:=Finset.Icc 1 ((j-1)/2)
    have sub:((Finset.Icc 1 j).filter fun m => sig m=sig 2) ⊆
        insert 2 (s.image (fun i => 2*i+1)):=by
      intro m hm
      obtain ⟨hi,h⟩:=Finset.mem_filter.mp hm
      obtain ⟨hm1,hmj⟩:=Finset.mem_Icc.mp hi
      obtain ⟨p,hp,hval⟩:=base_of_singleton hm1 (h.trans hs)
      rw [pow_one] at hval
      subst m
      rcases hp.eq_two_or_odd' with h2 | ho
      · simp [h2]
      · apply Finset.mem_insert_of_mem
        obtain ⟨u,hu⟩:=ho
        exact Finset.mem_image.mpr ⟨u,Finset.mem_Icc.mpr ⟨by have:=hp.two_le; omega,
          by omega⟩,by omega⟩
    have b:=(Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    have c:=Finset.card_image_le (s:=s) (f:=fun i => 2*i+1)
    have d:s.card=(j-1)/2:=by simp [s]
    change ((Finset.Icc 1 j).filter fun m => sig m=sig 2).card ≤ _
    omega
  refine record_of_bounds (c:=2) (by decide) (by simp only [Q,sig_calc]; decide +kernel) ?_ ?_
  · intro j hj
    by_cases h:j < 3
    · interval_cases j<;>simp only [Q,sig_calc]<;>decide +kernel
    · have:=bound j; omega
  · intro j hj h
    interval_cases j<;>simp only [Q,sig_calc]<;>decide +kernel
lemma mixed_factors {m e:ℕ} (hm:0 < m) (h:sig m={e,1}) :
    ∃ p q:ℕ,p.Prime∧q.Prime∧m=p^e*q:=by
  have hc:m.primeFactors.card=2:=by simpa [sig] using congrArg Multiset.card h
  obtain ⟨p,q,hpq,hs⟩:=Finset.card_eq_two.mp hc
  have hp:=(Nat.mem_primeFactors.mp (show p ∈ m.primeFactors by simp [hs])).1
  have hq:=(Nat.mem_primeFactors.mp (show q ∈ m.primeFactors by simp [hs])).1
  have hh:({m.factorization p,m.factorization q}:Multiset ℕ)={e,1}:=by
    simpa [sig,hs,hpq] using h
  have hv:=Nat.prod_primeFactors_pow_factorization hm.ne'
  rw [hs,Finset.prod_insert (by simpa using hpq),Finset.prod_singleton] at hv
  have hvp:m.factorization p=e ∨ m.factorization p=1:=by
    have:m.factorization p ∈ ({e,1}:Multiset ℕ):=hh ▸ (by simp)
    simpa using this
  rcases hvp with hpe | hp1
  · rw [hpe] at hh hv
    have hq1:m.factorization q=1:=by simpa using hh
    exact ⟨p,q,hp,hq,by simpa [hq1] using hv⟩
  · rw [hp1] at hh hv
    have hqe:m.factorization q=e:=by
      rw [Multiset.pair_comm e 1] at hh
      simpa using hh
    exact ⟨q,p,hq,hp,by simpa [hqe,mul_comm] using hv⟩
lemma prime_upper (t:ℕ):15*t.primeCounting ≤ 4*t+50:=by
  by_cases hsmall:t < 210
  · have cert:∀ s:Fin 210,15*s.val.primeCounting ≤ 4*s.val+50:=by decide +kernel
    exact cert ⟨t,hsmall⟩
  · have h:=Nat.primeCounting_add_le (a:=30) (k:=210) (by decide) (by decide) (t-210)
    rw [show 210+(t-210)=t by omega,show Nat.primeCounting 210=46 by decide +kernel,
      show Nat.totient 30=8 by decide +kernel] at h
    omega
lemma tail_floor (k:ℕ) (hk:0 < k) (j t:ℕ) :
    (∑ i ∈ Finset.range t,j / (k+i+1)^2)+j / (k+t) ≤ j / k:=by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ]
    let a:=k+t
    have ha:0 < a:=by dsimp [a]; omega
    have b:(j / (a+1)^2)*a ≤ j / (a+1):=calc
      _ ≤ (j / (a+1)^2)*(a+1):=Nat.mul_le_mul_left _ (by omega)
      _=((j / (a+1)) / (a+1))*(a+1):=by rw [Nat.div_div_eq_div_mul,pow_two]
      _ ≤ _:=Nat.div_mul_le_self _ _
    have hstep:j / (a+1)^2+j / (a+1) ≤ j / a:=by
      apply (Nat.le_div_iff_mul_le ha).mpr
      calc
        _=(j / (a+1)^2)*a+(j / (a+1))*a:=Nat.add_mul _ _ _
        _ ≤ j/(a+1)+j/(a+1)*a:=Nat.add_le_add_right b _
        _=j/(a+1)*(a+1):=by ring
        _ ≤ j:=Nat.div_mul_le_self _ _
    change (∑ i ∈ Finset.range t,j / (k+i+1)^2)+j / (a+1)^2+j / (a+1) ≤ j / k
    change (∑ i ∈ Finset.range t,j / (k+i+1)^2)+j / a ≤ j / k at ih
    omega
lemma mixed_count {N e:ℕ} (hs:sig N={e,1}) (he:2 ≤ e) (j:ℕ) :
    Q N j ≤ (∑ p ∈ Nat.primesLE 40,(j / p^e).primeCounting)
     +∑ i ∈ Finset.range j,j / (40+i+1)^e:=by
  let small (p:ℕ):=(j / p^e).primesLE.image (fun q => p^e*q)
  let large (i:ℕ):=(Finset.Icc 1 (j / (40+i+1)^e)).image (fun q => (40+i+1)^e*q)
  let s:=(Nat.primesLE 40).biUnion small
  let t:=(Finset.range j).biUnion large
  have sub:((Finset.Icc 1 j).filter fun m => sig m=sig N) ⊆ s ∪ t:=by
    intro m hm
    obtain ⟨hi,hsig⟩:=Finset.mem_filter.mp hm
    obtain ⟨hm1,hmj⟩:=Finset.mem_Icc.mp hi
    obtain ⟨p,q,hp,hq,rfl⟩:=mixed_factors hm1 (hsig.trans hs)
    have hqj:q ≤ j / p^e:=(Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr
      (by simpa [Nat.mul_comm] using hmj)
    by_cases hsmall:p ≤ 40
    · apply Finset.mem_union_left
      exact Finset.mem_biUnion.mpr ⟨p,Nat.mem_primesLE.mpr ⟨hsmall,hp⟩,
        Finset.mem_image.mpr ⟨q,Nat.mem_primesLE.mpr ⟨hqj,hq⟩,rfl⟩⟩
    · apply Finset.mem_union_right
      have hpp:p ≤ p^e:=calc
        p=p^1:=(pow_one _).symm
        _ ≤ _:=Nat.pow_le_pow_right hp.pos (by omega)
      have hpj:p ≤ j:=hpp.trans ((Nat.le_mul_of_pos_right _ hq.pos).trans hmj)
      refine Finset.mem_biUnion.mpr ⟨p-41,Finset.mem_range.mpr (by omega),?_⟩
      dsimp [large]
      rw [show 40+(p-41)+1=p by omega]
      exact Finset.mem_image.mpr ⟨q,Finset.mem_Icc.mpr ⟨hq.pos,hqj⟩,rfl⟩
  have hsmall:s.card ≤ ∑ p ∈ Nat.primesLE 40,(j / p^e).primeCounting:=by
    apply Finset.card_biUnion_le.trans
    exact Finset.sum_le_sum fun p _ => Finset.card_image_le.trans (Nat.primesLE_card_eq_primeCounting _).le
  have hlarge:t.card ≤ ∑ i ∈ Finset.range j,j / (40+i+1)^e:=by
    apply Finset.card_biUnion_le.trans
    exact Finset.sum_le_sum fun i _ => Finset.card_image_le.trans (by simp)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le s t).trans (Nat.add_le_add hsmall hlarge))
lemma mixed_tail (j d:ℕ) :
    (∑ i ∈ Finset.range j,j / (40+i+1)^(d+2)) ≤ j / 40^(d+1):=by
  have h (i:ℕ):j / (40+i+1)^(d+2) ≤ (j/40^d) / (40+i+1)^2:=by
    rw [Nat.div_div_eq_div_mul,pow_add]
    exact Nat.div_le_div_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) d)) (by positivity)
  have ht:=tail_floor 40 (by decide) (j/40^d) j
  calc
    _ ≤ ∑ i ∈ Finset.range j,(j/40^d) / (40+i+1)^2:=Finset.sum_le_sum fun i _ => h i
    _ ≤ (j/40^d)/40:=(Nat.le_add_right _ _).trans ht
    _=_:=by rw [Nat.div_div_eq_div_mul,pow_succ]
lemma cast_div_upper (x y:ℕ) (hy:0 < y):((x / y:ℕ):ℚ) ≤ (x:ℚ) / y:=by
  apply (le_div_iff₀ (by exact_mod_cast hy)).mpr
  exact_mod_cast Nat.div_mul_le_self x y
lemma mixed_estimate {N d:ℕ} (hs:sig N={d+2,1}) (j:ℕ) :
    (Q N j:ℚ) ≤ (j:ℚ)*((∑ p ∈ Nat.primesLE 40,(4/15:ℚ) / (p:ℚ)^(d+2))
     +1 / (40:ℚ)^(d+1))+40:=by
  have h:=(mixed_count hs (by omega) j).trans (Nat.add_le_add_left (mixed_tail j d) _)
  have hrat:(Q N j:ℚ) ≤
      (∑ p ∈ Nat.primesLE 40,((j/p^(d+2)).primeCounting:ℚ))+((j/40^(d+1):ℕ):ℚ):=by
    exact_mod_cast h
  have hpi (p:ℕ) (hp:p ∈ Nat.primesLE 40) :
      ((j/p^(d+2)).primeCounting:ℚ) ≤ (j:ℚ)*((4/15:ℚ) / (p:ℚ)^(d+2))+50/15:=by
    have h1:(15:ℚ)*(j/p^(d+2)).primeCounting ≤ 4*((j/p^(d+2):ℕ):ℚ)+50:=by
      exact_mod_cast prime_upper (j/p^(d+2))
    have h2:=cast_div_upper j (p^(d+2)) (pow_pos (Nat.prime_of_mem_primesLE hp).pos _)
    push_cast at h2
    calc
      _ ≤ (4/15:ℚ)*((j/p^(d+2):ℕ):ℚ)+50/15:=by linarith
      _ ≤ (4/15:ℚ)*((j:ℚ)/(p:ℚ)^(d+2))+50/15:=by linarith
      _=_:=by ring
  have htotal:=Finset.sum_le_sum hpi
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
    Nat.primesLE_card_eq_primeCounting] at htotal
  have htail:=cast_div_upper j (40^(d+1)) (by positivity)
  push_cast at htail
  rw [show (40:ℕ).primeCounting=12 by decide +kernel] at htotal
  apply (hrat.trans (add_le_add htotal htail)).trans_eq
  push_cast
  ring
set_option maxHeartbeats 0 in
lemma large_square (j:ℕ) (hj:3000 ≤ j):Q 12 j*76 ≤ 12*j:=by
  have hs:sig 12={0+2,1}:=by rw [sig_calc]; decide +kernel
  have h:=mixed_estimate (d:=0) hs j
  have hc:(∑ p ∈ Nat.primesLE 40,(4/15:ℚ) / (p:ℚ)^(0+2:ℕ))
     +1 / (40:ℚ)^(0+1:ℕ) ≤ 13/90:=by decide +kernel
  have hb:(Q 12 j:ℚ) ≤ (j:ℚ)*(13/90)+40 :=
    h.trans (add_le_add (mul_le_mul_of_nonneg_left hc (show (0:ℚ) ≤ j by positivity)) le_rfl)
  have hj':(3000:ℚ) ≤ j:=by exact_mod_cast hj
  have hr:(Q 12 j:ℚ)*76 ≤ 12*(j:ℚ):=by linarith
  exact_mod_cast hr
set_option maxHeartbeats 0 in
lemma large_cube (j:ℕ) (hj:1700 ≤ j):Q 24 j*56 ≤ 4*j:=by
  have hs:sig 24={1+2,1}:=by rw [sig_calc]; decide +kernel
  have h:=mixed_estimate (d:=1) hs j
  have hc:(∑ p ∈ Nat.primesLE 40,(4/15:ℚ) / (p:ℚ)^(1+2:ℕ))
     +1 / (40:ℚ)^(1+1:ℕ) ≤ 1/21:=by decide +kernel
  have hb:(Q 24 j:ℚ) ≤ (j:ℚ)*(1/21)+40 :=
    h.trans (add_le_add (mul_le_mul_of_nonneg_left hc (show (0:ℚ) ≤ j by positivity)) le_rfl)
  have hj':(1700:ℚ) ≤ j:=by exact_mod_cast hj
  have hr:(Q 24 j:ℚ)*56 ≤ 4*(j:ℚ):=by linarith
  exact_mod_cast hr
lemma q_mono (N:ℕ) {a b:ℕ} (h:a ≤ b):Q N a ≤ Q N b :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right h))
lemma intervals {N k c B:ℕ} (blocks:List (ℕ × ℕ))
    (covering:∀ j:Fin (B+1),0 < j.val →
      blocks.any (fun b => decide (b.1 ≤ j.val∧j.val ≤ b.2))=true)
    (counts:∀ b ∈ blocks,Q N b.2*k ≤ c*b.1 ∧
      (b.1 < k→Q N b.2*k < c*b.1)) :
    ∀ j:ℕ,1 ≤ j→j ≤ B→Q N j*k ≤ c*j∧(j < k→Q N j*k < c*j):=by
  intro j hj hB
  obtain ⟨b,hb,hh⟩:=List.any_eq_true.mp (covering ⟨j,by omega⟩ hj)
  obtain ⟨hlo,hhi⟩:=of_decide_eq_true hh
  have hu:=Nat.mul_le_mul_right k (q_mono N hhi)
  have hl:=Nat.mul_le_mul_left c hlo
  obtain ⟨hc,he⟩:=counts b hb
  exact ⟨hu.trans (hc.trans hl),fun hjk => lt_of_le_of_lt hu
    (lt_of_lt_of_le (he (lt_of_le_of_lt hlo hjk)) hl)⟩
lemma cover_from_ends {j:ℕ} (ends:List ℕ) (l:ℕ) (hl:l ≤ j)
    (hu:∃ y ∈ ends,j ≤ y):((l :: ends.map (·+1)).zip ends).any
    (fun b => decide (b.1 ≤ j∧j ≤ b.2))=true:=by
  induction ends generalizing l with
  | nil => simp at hu
  | cons x xs ih =>
    simp only [List.map_cons,List.zip_cons_cons,List.any_cons,Bool.or_eq_true]
    by_cases hx:j ≤ x
    · exact Or.inl (decide_eq_true ⟨hl,hx⟩)
    · apply Or.inr
      apply ih (x+1) (by omega)
      obtain ⟨y,hy,hj⟩:=hu
      exact ⟨y,(List.mem_cons.mp hy).resolve_left (by rintro rfl; exact hx hj),hj⟩
lemma endpoint_bounds {N k c B:ℕ} (ends:List ℕ) (last:B ∈ ends)
    (checks:∀ b ∈ (1 :: ends.map (·+1)).zip ends,Q N b.2*k ≤ c*b.1 ∧
      (b.1 < k→Q N b.2*k < c*b.1)) :
    ∀ j:ℕ,1 ≤ j→j ≤ B→Q N j*k ≤ c*j∧(j < k→Q N j*k < c*j) :=
  intervals _ (fun j hj => cover_from_ends ends 1 hj ⟨B,last,by have:=j.isLt; omega⟩) checks
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma finite_6:∀ j:ℕ,1 ≤ j→j ≤ 3000 →
    Q 6 j*95 ≤ 30*j∧(j < 95→Q 6 j*95 < 30*j):=by
  apply endpoint_bounds [5,9,14,20,25,33,37,38,45,54,61,68,76,85,92,94,105,117,128,140,145,157,165,182,201,213,218,225,236,252,266,294,318,334,357,390,416,452,492,532,565,613,678,744,806,885,972,1080,1198,1332,1476,1660,1873,2118,2428,2810,3000] (by decide)
  simp only [Q,sig_calc]
  decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma finite_12:∀ j:ℕ,1 ≤ j→j ≤ 3000 →
    Q 12 j*76 ≤ 12*j∧(j < 76→Q 12 j*76 < 12*j):=by
  apply endpoint_bounds [11,17,19,27,43,49,51,62,67,74,75,91,98,115,146,171,211,267,337,435,602,872,1358,2283,3000] (by decide)
  simp only [Q,sig_calc]
  decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma finite_24:∀ j:ℕ,1 ≤ j→j ≤ 1700 →
    Q 24 j*56 ≤ 4*j∧(j < 56→Q 24 j*56 < 4*j):=by
  apply endpoint_bounds [23,39,53,55,87,134,183,249,343,487,775,1303,1700] (by decide)
  simp only [Q,sig_calc]
  decide +kernel
theorem main:H1→H2→type_of% @OMA.S_oeis_a395513.main:=by
  intro h1 h2 p hp
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_record
  · exact prime_record
  · exact power_record (e:=2) (by decide)
  · refine record_of_bounds (N:=6) (k:=95) (c:=30) (by decide)
      (by simp only [Q,sig_calc]; decide +kernel) ?_ ?_
    · intro j hj
      by_cases h:j ≤ 3000
      · exact (finite_6 j hj h).1
      · exact h1 j (by omega)
    · exact fun j hj h => (finite_6 j hj (by omega)).2 h
  · exact power_record (e:=3) (by decide)
  · refine record_of_bounds (N:=12) (k:=76) (c:=12) (by decide)
      (by simp only [Q,sig_calc]; decide +kernel) ?_ ?_
    · intro j hj
      by_cases h:j ≤ 3000
      · exact (finite_12 j hj h).1
      · exact large_square j (by omega)
    · exact fun j hj h => (finite_12 j hj (by omega)).2 h
  · exact power_record (e:=4) (by decide)
  · refine record_of_bounds (N:=24) (k:=56) (c:=4) (by decide)
      (by simp only [Q,sig_calc]; decide +kernel) ?_ ?_
    · intro j hj
      by_cases h:j ≤ 1700
      · exact (finite_24 j hj h).1
      · exact large_cube j (by omega)
    · exact fun j hj h => (finite_24 j hj (by omega)).2 h
  · exact record_of_bounds (c:=Q 30 7109105) (by decide) rfl
      (fun j hj => (h2 j hj).1) (fun j hj => (h2 j hj).2)
end OMAR1
namespace Dec02Bits
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def repeated (p:ℕ):ℕ→ℕ
  | 0 => 1
  | k+1 => let z:=repeated p k; z|||(z<<<(p*2^k))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem repeated_dvd (p:ℕ):∀ k j:ℕ,(repeated p k).testBit j=true→p ∣ j:=by
  intro k
  induction k with
  | zero =>
    intro j h
    change (2^0:ℕ).testBit j=true at h
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
    have he:j=0:=h.symm
    subst j
    exact dvd_zero _
  | succ k ih =>
    intro j h
    simp only [repeated,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft] at h
    rcases h with ha | hb
    · exact ih j ha
    · by_cases hh:p*2^k ≤ j
      · have hb':(repeated p k).testBit (j-p*2^k)=true:=by simpa [hh] using hb
        have hs:p ∣ p*2^k:=dvd_mul_right _ _
        have ht:=Nat.dvd_add (ih _ hb') hs
        simpa [Nat.sub_add_cancel hh] using ht
      · simp [hh] at hb
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mark (p k:ℕ):ℕ:=repeated p k<<<(p*p)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem mark_dvd (p k j:ℕ) (h:(mark p k).testBit j=true):p*p ≤ j∧p ∣ j:=by
  unfold mark at h
  simp only [Nat.testBit_shiftLeft] at h
  by_cases hh:p*p ≤ j
  · have hb:(repeated p k).testBit (j-p*p)=true:=by simpa [hh] using h
    have ht:=Nat.dvd_add (repeated_dvd p k _ hb) (dvd_mul_right p p)
    exact ⟨hh,by simpa [Nat.sub_add_cancel hh] using ht⟩
  · simp [hh] at h
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def marks (ds:List ℕ) (k:ℕ):ℕ:=(ds.map (fun p => mark p k)).foldr (·|||·) 0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem marks_sound (ps:List ℕ) (hps:∀ p ∈ ps,2 ≤ p) (k j:ℕ)
    (h:(marks ps k).testBit j=true):¬ j.Prime:=by
  induction ps with
  | nil => simp [marks] at h
  | cons p ps ih =>
    have hp:2 ≤ p:=hps p (by simp)
    have hs:(mark p k).testBit j=true ∨ (marks ps k).testBit j=true:=by
      simpa only [marks,List.map_cons,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] using h
    rcases hs with hs | hs
    · intro hj
      obtain ⟨h0,h1⟩:=mark_dvd p k j hs
      rcases (Nat.dvd_prime hj).1 h1 with hs | hs
      · omega
      · subst j; nlinarith
    · exact ih (fun q hq => hps q (by simp [hq])) hs
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def nextDvd (p x:ℕ):ℕ:=(p - x%p)%p
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem nextDvd_sound (p x:ℕ) (hp:0 < p):p ∣ x+nextDvd p x:=by
  have h:=Nat.mod_add_div x p
  have hl:=Nat.mod_lt x hp
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod]
  unfold nextDvd
  by_cases hx:x%p=0
  · simp [hx]
  · have hs:p-x%p < p:=by omega
    have he:x%p+(p-x%p)=p:=by omega
    rw [Nat.mod_mod,Nat.mod_eq_of_lt hs,he,Nat.mod_self]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def first (p base:ℕ):ℕ:=if base ≤ p*p then p*p-base else nextDvd p base
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem first_sound (p base:ℕ) (hp:0 < p):p*p ≤ base+first p base∧p ∣ base+first p base:=by
  unfold first
  split
  · rename_i h
    rw [Nat.add_sub_of_le h]
    exact ⟨le_rfl,dvd_mul_right p p⟩
  · rename_i h
    exact ⟨by omega,nextDvd_sound p base hp⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def blockMark (p base width:ℕ):ℕ :=
  ((repeated p (((width+p-1)/p).log2+1))<<<(first p base)) &&& (2^width-1)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem blockMark_sound (p base width idx:ℕ) (hp:2 ≤ p)
    (h:(blockMark p base width).testBit idx=true):¬ (base+idx).Prime:=by
  unfold blockMark at h
  simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨h0,h1⟩,-⟩:=h
  obtain ⟨h2,h3⟩:=first_sound p base (by omega)
  have he:base+first p base+(idx-first p base)=base+idx:=by omega
  have hd:=Nat.dvd_add h3 (repeated_dvd p _ _ h1)
  rw [he] at hd
  intro hprim
  rcases Nat.dvd_prime hprim |>.mp hd with hh | hh
  · omega
  · have hn:p*p ≤ p:=by omega
    nlinarith
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def zBM (ps:List ℕ) (base width:ℕ):ℕ :=
  (ps.map (fun p => blockMark p base width)).foldr (·|||·) 0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem blockMarks_sound (ps:List ℕ) (hp:∀ p ∈ ps,2 ≤ p) (base width i:ℕ)
    (h:(zBM ps base width).testBit i=true):¬ (base+i).Prime:=by
  induction ps with
  | nil => simp [zBM] at h
  | cons p ps ih =>
    have hs:(blockMark p base width).testBit i=true ∨ (zBM ps base width).testBit i=true:=by
      simpa only [zBM,List.map_cons,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] using h
    rcases hs with hs | hs
    · exact blockMark_sound p base width i (hp p (by simp)) hs
    · exact ih (fun q hq => hp q (by simp [hq])) hs
open Finset
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def countSpec (x n:ℕ):ℕ:=∑ i ∈ range n,if x.testBit i then 1 else 0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem countSpec_shift (x b n:ℕ):countSpec x (b+n)=countSpec x b+countSpec (x>>>b) n:=by
  simp only [countSpec,sum_range_add,Nat.testBit_shiftRight]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem countSpec_mod (x w n:ℕ) (hn:n ≤ w):countSpec (x%2^w) n=countSpec x n:=by
  unfold countSpec
  apply sum_congr rfl
  intro i hi
  have hw:i < w:=(mem_range.mp hi).trans_le hn
  simp [Nat.testBit_mod_two_pow,hw]
def byteLut:ℕ:=0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def popByte (x:ℕ):ℕ:=(byteLut>>>(4*(x%256)))%16
set_option maxHeartbeats 0 in
theorem byteGround:∀ i:Fin 256,popByte i=countSpec i 8:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem popByte_eq (x:ℕ):popByte x=countSpec x 8:=by
  let y:Fin 256:=⟨x%256,Nat.mod_lt _ (by decide)⟩
  have he:=byteGround y
  change popByte (x%256)=countSpec (x%256) 8 at he
  convert he using 1
  · simp [popByte]
  · exact (countSpec_mod x 8 8 (by decide)).symm
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def byBytes (x:ℕ):ℕ→ℕ
  | 0 => 0
  | n+1 => byBytes x n+popByte (x>>>(8*n))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem byBytes_eq (x:ℕ) (k:ℕ):byBytes x k=countSpec x (8*k):=by
  induction k with
  | zero => simp [byBytes,countSpec]
  | succ k ih => rw [byBytes,ih,popByte_eq,show 8*(k+1)=8*k+8 by omega,countSpec_shift]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def popPrefix (x w:ℕ):ℕ:=byBytes x (w/8)+popByte ((x>>>(8*(w/8)))%2^(w%8))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem popPrefix_eq (x w:ℕ):popPrefix x w=countSpec x w:=by
  unfold popPrefix
  rw [byBytes_eq,popByte_eq]
  have hs:8*(w/8)+w%8=w:=by omega
  conv_rhs => rw [← hs,countSpec_shift]
  congr 1
  let y:=x>>>(8*(w/8))
  let r:=w%8
  change countSpec (y%2^r) 8=countSpec y r
  rw [← countSpec_mod y r r le_rfl]
  unfold countSpec
  have hr:r ≤ 8:=by dsimp [r]; omega
  obtain ⟨z,hz⟩:=Nat.exists_eq_add_of_le hr
  conv_lhs => rw [hz,sum_range_add]
  have hz0:(∑ i ∈ range z,if (y%2^r).testBit (r+i) then 1 else 0)=0:=by
    apply sum_eq_zero
    intro i hi
    have he:¬ r+i < r:=by omega
    simp [Nat.testBit_mod_two_pow,he]
  rw [hz0,add_zero]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def shotPs:List ℕ:=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def zTR (word ranks:ℕ):Bool :=
  ((List.range 64).all fun i =>
    let pre:=(ranks>>>(13*i))%8192; let nxt:=(ranks>>>(13*(i+1)))%8192;
    pre+popPrefix (word>>>(64*i)) 64 == nxt)
def m0:ℕ:=0xd7ff7dfffdf5fffff7d7df75ffdfffff7ffff77ff5f75f77fffdfddfff7fd77ffdff5ffff7ddfff7fd7dfffff7df7f7fdfddf7ffdd7ff7fff7df7f7ddf7ffdff5ff7ff5ff7d7dd7fdf7ff7f7ffffd75dfdfffdffffdf7fff5fffd7fd7ff77ff5f77df7d7ffffff7ff5d7ffffdfddfdf7ff77dffd77fffffdfffd7fdffffdf77ff7dffdfddfff77f7fd7ffffff5f7ddfff7ff7fdfdf7dff7f7fffddf7f7ddfff7fff5df5ffdff7ffddfdff5ff7d77f7dd77df7f75ff7ffdffddfdfffd7ff7ffffdf5f77f7fdffff7fffffddf7f7ff7ddfff7df7ff7ddf5df7ffdf77d7dfffff5ffddf7dfdd7fff7f75fffdfdf77fffff7fffdfdff5df5fffd7ff7fd75ffdf7fdfff7fd7fdf7f75df7f7dfffff5fffd7fffdf7dffdff5d77dfff7fff7f7ff7fdffd77dffff7df7dfdff5ffdff5dfffffd77dffffdff7d7dd7ddfff77f77f7ddf7ff7f7ff7ff7dd75ff7ff7d77f7dd77ffdff7fffdfdf7dffffffff7d7ff75df5f75ffff7fdffdf5f7ddffdfdf7dff7f7fd7ffffdf7dfdf7dd77fffdf5ff5ff7d7fd7ddffdf7f7df77ffdf7ddfdff7f77ffff75dfff75dfff7fd75ff5ffdff7ffddfddf7f77df7f7fdfdff7f7ddffd7df75ff7ff5df7d7df7fdf5f7dff7dffff5ffdf77f77f7ff75dfdf77d7fd7fdfddfdf77df7f7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f75d750
def rk0:ℕ:=0x234116889443621410688183fc1f60f587883bc1d40e6871037a1b70d786a03421990c886182fa1770b785a02bc1560a6851827c135095849423611608684141f60f207483781b20cf06302f816a0ac051026812208703f01cc0d206102b0130084036015807c024000
set_option maxHeartbeats 0 in
theorem mask_0:zBM shotPs 0 4096=m0:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_0:zTR ((2^4096-1)^^^(m0|||3)) rk0=true:=by decide +kernel
def m1:ℕ:=0x7ff7f77dfff7fffff7df7fdfdd7dffdff7dfff7ffffdf5fffdfffffff7ff5ffddf7f7ff7dffff75df7ffdffdffdf7dfffffddfffffff5dffdfff77dfff77f77dfddffffdf77fffdfff77ff5f7ddffd7fd7ddfdf7dff7f7fd7ddffff5f7fffdfffdf7fffdfffffdffff5fffd7fdffd7fdfff7ffffffdf77dfdff7d77ffdf7fdffff7f7ffffd7dffdf7fffff7fdffdfff77ff7f7dffddf7f7df77d7fd7ffffffdf77f7fff7ff5f7dfffdfdd77ffff7fd7fd7fff5fffffddfff7fdf5ff5ff7dffd7dfffdffff7ff7f7fffddf5f7fd77fffdfdfffffff7fdfddffff5fffff7dfffffdfdff7df7d7dff7dfdf7df7fd7ff7fdf5f7dff7fffdfddf7f75fffffdff7ff7f7fd7fdfdffdff5ff7df7ffdf77dfdffff77ffff7dffffffdfff7ff77ffff7dfffd7fd7ddf5f77ff7dfdf7dff7f77ffffffdf5dffffdf7fdfddf7ffdff5d77d7fff7fffffff7fdfddf7dffffff77d7ff75ffff75f7ffffdf5df7ff5df7f7df7dfffffff77ffdff7ffdf7dfffd7dffdfffffdd77fffdffdfdff7f77ffdf7ffffff7df7d7ff7ddffff7f7ff7fff5ff5f77df7ffdd7fdf7f7dd7ff7fdf7ffdffdf7fdfffffff7ffddffd7dd77fffff7f7fffddf5ffff7ff7ff7dff7df5f75fffdffff7df7f7fff7dffd7fffff75df7ffdff5ffff7df77dffff5ffdffdf7fffdff7dfdff5ff7ffffffdfdf7fd7fd7dff5ff5ff5f7fdfffffdffff5dfff7dd7fff7ff7
def rk1:ℕ:=0x1d00e507043761b60d6869c3441990c986283001790ba85b42d01600ad055429814509e84d425e125090045c22410e08203f01e60ed07283741b00d306403041740af055028c13409004602140fc079038019c0ba057029012c08603b01980ac04801e00c0038012000
set_option maxHeartbeats 0 in
theorem mask_1:zBM shotPs 4096 4096=m1:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_1:zTR ((2^4096-1)^^^(m1|||0)) rk1=true:=by decide +kernel
def m2:ℕ:=0xfddfdf7fd7fd7ff7fff7f7dffffffff5dfdf7fffff7dd7ddfffffd7ffffdf5dffffff77ffff7dff5ff7dffd7df77ffdf7dff7ffff77fffff7d77dfdf7dffdf75ffffffff7ff7ff5fffd7fdfddffffdfffffdffddffffddf7f7ffffff5fffff7f7fff7df5f7ff77ffff77dfff7ff7ff7dff7ffdfffd7ffffdfddf7ff7ff7f7dffddf7f77fffffdfffdffffdd7fd7fdffff7ff5dffffdf77ff5ff5ff7ffff7fffff7fdf7f7dfffdfdff5ffffffdf7ff5f7fff7d7df7fdf7fffffff7fdfdff7fffdfff7ddf7ff5ffff77ffff77df7ff7f77ffdf7ddfdfffff7f7ffffff5fffdffd7ff7fdfff75dffffdd7ffffff7f7ffffdffdfff7dd7fdfdff5ffdfffd77f7df77ffff7ff7fffdffddfdf77f7fd7dfffff7f77d7ff7fd7dfffff5ffffffd7fffffffdf7fffdfdff5f7fff7dfff77ff7ff5f7ff7ddffdf7f7ff77dffd7fffdf77dffd7ffffdfdff5fffdffdf7ff5f77dffdfff7ffffffff77f7dffdff7ffdf7ff7df75fffff5d7fd7dff7df7ffdf7ffffdf5dfff77f7fffdff5dffffdfffd7ff7dffdf77ff7dfdffddf7ffddf7fffdf7ff7fffff7f7fdf5ffdfffd77d7ffffff5f7ff7fdfddf7ffffffdf7ffff75ffdff5f7fd7ff77ffff77fffdfdf7ddf7ff7df7f7ddfddfdf7fff7dffd77ffdff5fffdfdff7ffff75ff7dfdffdffffffff7dfff77ff5f77ffffffd7fdfdf7fdfffffdffdf7ffdd77ffddf7ffff7dd7fd7fdffff
def rk2:ℕ:=0x1b90d806ac34419c0cb063831217d0bc85cc2da1690b085682aa14e0a40504274134096849823e11a089842c20a0ff07c03cc1d80e206e835819a0c906102ec1680ab052827013009104382040f0072035018c0ba055028012008203801780a004001d00a804000e000
set_option maxHeartbeats 0 in
theorem mask_2:zBM shotPs 8192 4096=m2:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_2:zTR ((2^4096-1)^^^(m2|||0)) rk2=true:=by decide +kernel
def m3:ℕ:=0xdffdf5ffdff7dfff7fffdffffffdf7ffddffff5f7dfffffdd77fffffffffd7ff7fff7f7df77ffdd75dfffffdffffff7dff7fffd7ff7ffffdfff77df7dffd7ddffff7ffffffff7dfdf7df77ffdf7dffdff5d77ffffffffff77f77dffd75ffdff7ff7dffff5ffdff7f7fdfff7fff7ffddffffdf7dff7f77ff7ffdffdff7f7ddffd7fdffff5ff7df7f7fd7fdf5f77fffdfdf7fdffff7df7ffdffdffdff5f7fdfff7dff7f7ddffdfdfffff7ffddfffffff7ffdffdf77f7fdf7fffffdf77f7fd7fff7f7ff77dfdfffdfff77f77f7df7ddf7f7ddfff7fff7ffdffddfff7dd7dffffffd7ffffff5df5f7ddfff7fff7ffdff7fffdffd7fdf7f77f77dffd7fffdfffff7dfff75ffff7fdffdfffffff5f7ffffdfff7fdffffddfff7ddf7ffffffff7ffff75ff7ffdf7fffddffff5ff5fffffff77ffffffd7fdfdf75ffff75dfff7fffdff5fffff7f7fdfdffff75f7ffffdf5ff5ffdd77d7fdffffdfffdf7f7dfffdf7ffdff7ffdfffdfff7fdfff7ff7fdfdf7df7fdffffddf7ff5fffdfff7ffffff5f77ffddffdf7fffff7f7fdfdffdff5fffffff77df7f77f77ffff7dffdf77dfffffff7ffdf7ddfffffd75ffff77df7f7dffdffff75f77f7ddffffffffdffdffdf5ffdff7f7fdffff7dfff77fffdfdff7dfdffff7ff7df7ddffff7d7fdffdf7dfdfffdf7d7ff7fdf7f7df77f7dfffdf7ffddffdfddfdff7ff5dffffff77ffdf7ffffdffd
def rk3:ℕ:=0x1af0d4069033a1980c7862430817b0bb85bc2d215f0ac854c29814509e84d025c127090047022a10e08403f41ee0f0073838c1b20d406703281860be05c82cc1580a404f825811c08804181ec0ea06f03481900b6056027011c07e03901900b404801d00a003400c000
set_option maxHeartbeats 0 in
theorem mask_3:zBM shotPs 12288 4096=m3:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_3:zTR ((2^4096-1)^^^(m3|||0)) rk3=true:=by decide +kernel
def m4:ℕ:=0x5ffffffff5ff7ffff77f7ddffffdff5df7dfdf77fffffdff7fffdfdffdfffd7ff7fffdffff7ddffdffd77ffdf7ddf7dffdffff7f7ff77fffdf5ff7ffdd7ff7dff5ffdffdff7f7dfffff5fffff7dfdff5fffff7dffdfdfffdfff77d7ff7ff7fdfdff5ff7dffffdffffffffffffdf7dfff7df7ff7dff5ff7fffff7dffdf7df5f7dff7dfdd75dfff7ff77d7dfffffffffdfff7fdfdffdfffdf7f7fdffdf7ff7d77fffff5ffff7dfffd7fffdffffffff7d7ddffff7ffdf7fffddfdfffff7dfff7ff7ffffff5d7ff7ffffffdff7ffff7ffffffff7ddf7ffdfffdfdf7ff7ff7dffdff7ff7f7fdfffffdffffdfffffdf77ffffffdffd7fff5dfff7fdffdffffddf7f77df7ffdffddffff7f77ffdffdffdfffd77dffd7fffdffdd7fffddf7df7ff7f7fdffdffffdf7fd77d7ffffdfdffdfffd7fd75ffffffdfffffd7ddf7ff5ffff7fdf5ff5f7ff7fdffff7ff7ff5ff7ffff7fff5f7ffffdffd7fdfdfffdf7fffff5ffdff5fffffff77ffdff5fffd7ddffff7ff7ffff7fdffdf5f7df77fffdf7ff7ff5fffdfdd77dffff7f7fdfdf7ddffff7d7fffffffdffff7f7ffffd77ff5f7fff7f7ffffdfff7dff7f7dfffdfffffdf7dfdd7dff7fffdf7d7fff7ffff7df77dffff5ffdf77f7ffffff7ff5f7ff7fffff7fffff77ff7dffdffffff77d7fffdffddf5fffd7ff7ff77ffffffdf7dfdf7fffdff7fffffdf7ddfffffd77ffdf7ddf7ffffff
def rk4:ℕ:=0x19c0cb86383101820be05cc2dc1650af055c2a414b0a28508274131094048823811408704242060fe07c83d81e00e907283841b40d2066031417c0b605702a0144099049823810c08103e01d00da06602f01580a604b02280f806e0300158098042018009803000c000
set_option maxHeartbeats 0 in
theorem mask_4:zBM shotPs 16384 4096=m4:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_4:zTR ((2^4096-1)^^^(m4|||0)) rk4=true:=by decide +kernel
def m5:ℕ:=0xf7ffff77ffdf7fdfdff7fffdfddffffff77fffd7df7fff7ff7d7ff7ffffdfdffdffffffffdfffffff77f7fdf7ffff7dfffd7fdffff7ffddffdfdd77df7f7df7fdffdf7ffdf77ff7dfdffddf7ffdffffffdffdf5ff7df7f7ddffdfffffd77f7dffdffdfffdf7dfdf75fffff7ffffffd7fdf5f7ffffffdd77ffdf77dffdfff75dfdff5f7ffffdffdfffffdfff7ff7fff7ffdffff7ffffff5ffdffff7df7dff7ffdd7ff7fdffff7fffff7fffdf5dfdfffdf7f7fff7ff7ffdffff7ff7dff7f75dffd7fd7ddf7f7fdffffdff5ffff7dfffdfff7dfffffdf7fd7dffffffffdf77ffff77dfdffff7fd7ff7ddfdff5f7ff7fdffff7f75fffd7dfffffffffd77fffdf5ff7ffff7fdffff5ffdfffdf7dfdfffffdffdf7fdffd7fffdf7ffffffff77ff7f75d7ff7ff7fffdffffffffddffff7ff5df7ffddf7ff5fffd7ff7df77ff7ff5f77ffdff7df7ffdfffdffff7dfdffff7fffdffdff7f77f7fd7fffddfff77ff7ffdf7fdf7ff5ff7ffdffdffff7fdffdffd7ffffffdd7fd7fd7fdfdf75ffffffdf5dfff77d77dfff7fffffffdfff7ff7ddf7f75fffffff7dffff75dfffffff7dfdfffff7ffff7dff7fffd77f7fdf7dfdf77fffdfff7dffdfffff7d7ffffff7f75d7fdffff5ffff77ff7f7fdfdffff75ff7f7dfffdfdfffffffffd7fffdfffd7ff7dd77ff7ff5ff7ffdffdffff7ffffd7ff7fff7ff7dfffffff7ff5f7fdffdffd7fffff7
def rk5:ℕ:=0x19d0cb86483161850c185f02ec16c0b2057c2ac14f0a4050c27613209604a024811d08c044421810307d83d41dc0ea071036c1a80cd064030c1780b505882a814609a04a023c11008103d01d40d806502f015409e04c02280f406e030014808803c016008002c00c000
set_option maxHeartbeats 0 in
theorem mask_5:zBM shotPs 20480 4096=m5:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_5:zTR ((2^4096-1)^^^(m5|||0)) rk5=true:=by decide +kernel
def m6:ℕ:=0xdf5dfdf7ff77d7ff77df7ff7d7ff7fd7ddffffddfff7dfffdfff7fff7f7ddffff5f7fdf7ffffffff5fffffff7fd7fdfdf75fffffffffffdff7f7fdffff5ffff7ff7ffffff7ff5ff5ff7dffdffdf7ffff77f7fffddfff7fff7dfdf75fffff5fffdfdff7fffffff77ffff77dfdf77d7ff7df77ff5f75dfffffffddf5fffdffffdf7fff7ffdf7ffffff5fffffff7fd7fd7fffdfffff7d7ffffdfdffdf77fffd7fdfffffff7dfffffdfdfffffff7fff5df7ff7dffd7ffffff7ffdf7ff7ffffffff7fff7fffd77ff7ffddf7d7fff7ff7ffdf7fffdf7dfffff7d77ffff7dffff7fd7fd7fff5ffdff7dffdfdffdffff7dffff7ffffdf5f7dd7fd7df75ffdfffff7dfdf7ffffffdf7fffdffddffff7fffffdffddfdff7ffff7fdffdf7f7dff7f7df7fff7ffdff7f7fffddfdffddffffff75ff5ffdff7fffdf7ffdf7df7fdfdffdfffff7d77f7fff7ffffffdffdffdfddfff75fffdffdffff7f77d7ff7dff7ffdfffdf7fffd7dfffff7fffd7dfffff7f77ff7dfdfffdfff7fdfff7df7fdfff77dffdffdf5ffdf75fffdffffddfff7ffffffffffff5f7ddf7f7fff7ff5ffff7fffdf7fdfdf77fffdffd75fffffffffdfdf77dfdff7ffffffdf7ff5f7fdf7ffff7ddf7ffdff7ffdfffdffffdd7fffdfffffdff5f77ffdff7ffff75ff7fffdffdffff7f77dffffdffdff7dffdfff77ffdfffdfffffdffdf7f7df7ff7ffffff7f7ff7fffdffff
def rk6:ℕ:=0x18f0c285ec2ea16f0b5058c2be1590a9853829014009d84c825212308f846022610c084040c1fc0fa07983b01ca0df06c034c1920c105e82e01660ab052827812e09104602140fc07803881ac0ca05d02b015409604601f80e006402c01300800340140078028008000
set_option maxHeartbeats 0 in
theorem mask_6:zBM shotPs 24576 4096=m6:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_6:zTR ((2^4096-1)^^^(m6|||0)) rk6=true:=by decide +kernel
def m7:ℕ:=0xffffdfffffff5df7ffdf7fffffffdf7ffdffdff5f7fff7f7ddf5fffffdd7fffff77df7ff7ff7fffff5ffdf7fd7fdffffddf5f77dffdfff75ffdf75ffffffffddf7ffddffffdff7ff5f7fdfff7fff5fffff5ffff7fdf7dfdf75f7ffffd7fffdf7ff7fdfdff7dffffffffffff7fff7f7fdfff7fd7ffffffdffff7dfffff5ffff7fdffd75fffff7ff7ffff77dfdf7fff7ffff7dffff7fdf7ffff75ff7ffdd7ffffdfddfdfffffffffffffffffdd77f7ffffdffffddf7d7ff7ffffffdf77f7dd7fdf7f77fffffddf5dffff7d77f7fff5fffffff7fd7fdf7ff7ff7dfff7dfffffff7df7ffffdfddf7ffff7fffdffdff5ff7d7fd7fdffdfdf7ffffdfdff7dfffffff7ffdf77dfdffdf7fdffdf7df7ffffffffdfffdffff5dfff7fdffdfdffdd7ffffd7fffdffff77fffff7ff5fffff7ffff7dffff77df7ffdfffff5ff7dffdffff7ff7f7dff7dffdfdfffff5dfff7ddf7df5ffff7ff7ff7fffdfffd7ffffdf7fffff7ff7ffff7ddffffffffd7df77ff7ffddfff7fff7ffdffffffd7dffdffff7dffffffff7ff5f7ffffdfddffff7ff7ff7dfdd7ffffffdf77fffffdffff7fdffffdff7dfdf7ff7fd7fd77ffff7fff7f7df7fff7f7dff7fffdffff7f7ff7fdffd7dff7ff7df7ffdf7fdf5f7ffffdfffffdfff77fffffdf75dfdfffffff7fffdffdfffdf7dffdfdfffff7f77f7fff7dffffddf7ffddffff7ff7d7ffffdf7ff7f7dff7fff
def rk7:ℕ:=0x1840bf85ec2e816d0b385802aa14f0a5050c27813409784ac24e12208d845422010808284001f20f107483881b80d606883241860be05b02c41560a4050026c12c08f04481fc0f607603901a80cc06102d81500a004b02100f406e030013808c03a019009003000c000
set_option maxHeartbeats 0 in
theorem mask_7:zBM shotPs 28672 4096=m7:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_7:zTR ((2^4096-1)^^^(m7|||0)) rk7=true:=by decide +kernel
def m8:ℕ:=0xfdff7ffdffdffdfffd77d7ff7dffdff7fffdfddffdf7f7df7fffdff7dfdfffff7f7ff77ff7f77f7fdffd77fffffddfff7dd7fdf7fffdffffffffffdf7fdffffdff5fffff7df7f7dfffdfdf7ff7fdffdffdfdffff77fffffdff7ffdf7ffffd7fdfff7fdf7dfffffdffffdd77f7dff7dfdf7ff7fffdff7ff7ff5ffff7fdf7ff7ff5f7ffffdf5dffffff7ff7df7fff5ffffffffffffdf7ffffffffffffdfff7dd7fffddffffff7dd77dffd7fff7ffffffdffd7fdfff77ff7dfdffdffff7fdfff7ff77df7ffff7fd7ff7fdf7fffff7dffffdfffffff7ff7ddfdffdffdf77f7fdf5ffdff7d7fffff77fffffffffdffff5ffdff7ffff7dfffdfff7df7ffffd75fffff7ff7fffffdffff75ff7f7fdfdffff7fdf7f7df7fff5ffff7fffdf77ff5f7fffffffdf7dffff7d7fd7ff77ff5ffdffff7fdfdffff7ffffdffd7dff7ffdff7f7dff5dfff7fdf7d7dfffff7ffdd7ffffff7ff7ff5ff7dffd77ffffffffffffffddffff7d7ff7ffffdfffffff7dffffddf7f7ff7fffddffff7f7df7ffffd7fff5ffdf7fffdd7fdf5ff7fffdfdff7fffff7fffffff7ddfdf75dffd7fd7ddfdf7fff7ffddfdffff7fdf7f7fdfddfffffff7ffddf7ff7ffdffff7dd77ff5ffdf7fdffd7fffffffff7fffff7ff7f77f7fd7fffdff5fffffff7df7fff7f7fd7fffddffdfdf7fdfff7df77ff5ffdfffd7dfffdf5fffff7fffdffffff77d7ffffff5dfdf77f7
def rk8:ℕ:=0x18c0c385f82ee1720b505902ba1590a9053028e14109e04cc25c128090846c23211408604202000fc07a03bc1d40e206e03601a60cc06383041740b4056029814209a048823010808203e81dc0e206b031817c0ac04e023810407403201800a404601c00a0034010000
set_option maxHeartbeats 0 in
theorem mask_8:zBM shotPs 32768 4096=m8:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_8:zTR ((2^4096-1)^^^(m8|||0)) rk8=true:=by decide +kernel
def m9:ℕ:=0xffdff7df7fffff7dfff77ff7ffdd7dffdf77dffdfff7fff7f77f7ff7ffffffdff5dfffffffffffff5ff7fffdffdf7f7dffff7fff7ff5ff7ff7f7df77ff7ff7fffffdd77ffffffff7fffffddf7f7ffffffffffffdf7dfffffdffddf7fffdffffddffdfdf7fd7ffffd77ff7ff7df7fffff7fffff5f7fffddffffdf77f7fffdfffdfdffffffdfff77dfdf7dff7d7fd7dfffff7f7ff7fdfdffdfffdf7f7fdf7fffff7f77f7ffffff7f77ff7fffffdffdf7ff7fdffffdff5f77ffffffffdff7f77ffff7fdffdfff7fd77f7fff5ffff7ddffdfdffffffffff7fd7dd7fdfdff7f7fdffff5dffff7dfff7df77dfdff7fffffff75ffff77fffffdfffdf7ff7dffffdff5dfff7ff7fffdf7dff7ff7dffdffff7ff7f7fff7fffd7fdfdf7fd77f7dfffdf5fffd7ff7fdffff5f7fdfffffd7ddfff7fffffffffdfffffffffd7dd7fff7ffffffffdfffdf7ffff7fffdd7ddfff77ff7dfdffdfffff5f7ff7fffddfdf7dff7ffddfffffff7dfffffff7ffdfffdf7f7ffffff7ffdd77ffff77df7ffffffffff7fdfdff7f7fdfdf7fff7fffd7ff7fff5ffffffff7ffffffdffff7d7ffffff7dfdf7fdfff7ff7fff5ff7d77dffd7fdfdffdf77dfddf7ffff7fff7dffff7ffdffdffff7fdf5dffff5fffdfdd7ffffffddffffdff7ffff7dfffd7fdfdff7ff7ffff7fff7dffffdff7fffffddfdff7fffd7dff7dffff7dffffff77ff5f77dffd7ff7fdf7f
def rk9:ℕ:=0x17c0bb05bc2d01630b005602a614c0a3850c28013a09984b424e12108e044c21a10808083f41ec0f207583901be0d8068032418a0be05c02cc1580a404e025c12c09004602080fa07503901b80cc06202e015c0a804d02300f406c032015009403e01a00a8038010000
set_option maxHeartbeats 0 in
theorem mask_9:zBM shotPs 36864 4096=m9:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_9:zTR ((2^4096-1)^^^(m9|||0)) rk9=true:=by decide +kernel
def m10:ℕ:=0xdfffffffffdf7ffff77ff7f77dfff7ff7fdfdfffdf7f7ff7fff7f77ffff7fdffdfdffdd7fffdffdffdffff7fd7ff77fffffdf77dfdff5dfffffff7f7fff7ffdf7dd7ff7ff7ddf7f7ffffffddfffffffdffffffdf5ff7ffdf7fffffffffffffdffd7dd77dfdffffffdfff75ffdff7f7ff7ffffff5f77f7fdffd7fff7ff7dffdffd7ddffffdf77ffddf5ff7f7fdffffdfffff5fffff7ffdffffffffffffdfdd75dffff7dfffffffddf7ffff7ffffdfdff5fffdf7ffdd7fdf7ff5dfffffff5fffffdffff7ff7dfffffdf7fdfff7fff7f75f7ffffffffffffff7fd7dfffff7f7ff7fdfffffdfff7fff7dffdffdffff7f7fffdfffdfff7fdffffff77ff5ffdffff7dff7ffdff7ff7dfdff7dfdf7ffffd7ffffffff77dffd7fdfdfffffddf7ffdf7fff7f7dff7f7fdf5dfdf7dff7fffdf5fffffff7ffffdffdf5ffdfffffdfffffdff7f77ffdf75df7f7ddfffffd77df7ff7dfff7fdffdf7f7fff7f7dff5fffffdffff7ff75ffdffddf7d7fdffdffff7f7ffffffdffdf7fd7fdffff7ffff75dfff7fff5ffdff5df7dfff7fff7f7ddf7f7fff7ff5f7ffffffddfdfffffdf7fd7ffffdfdff7fffffff7dffdff7f77dfff7ddf5f7ddfff7ffffffdf77fffd7df7fff7ff7ff7ffdff7ffffffd7ff7fd7dfffffdf7fdfdffffffff7fffdffdf7dfff7fd77dfdff5ffdf75fffdffdf5ff7ffddfffffffddffffdf77f7fff7df7fffdffffdffd
def rk10:ℕ:=0x1860c185f02ea1700b4858c2b61570a6852828a14309d84d025a12708f046022810d084840c1f80f707903ac1d20e306f03681ac0cf064830c1780b7056829c14409e049823010c08103b81cc0da06702f015c0a204b02380f406e031016009804401a009003000c000
set_option maxHeartbeats 0 in
theorem mask_10:zBM shotPs 40960 4096=m10:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_10:zTR ((2^4096-1)^^^(m10|||0)) rk10=true:=by decide +kernel
def m11:ℕ:=0xfff7fff5dfdf7ffffdffdffdfff7dd7ff7fdf7ff5fffdffffdf7fffffffff7fffdf7ff5ff5ff7fffff5dfdff7ff7d7ff7ddf7fffd7ffffffffffff5dffdffd7fffff77f7fffddffff7f7ffffd7df77fffffdf77d7dff7ffdffdfffffdd7fdfff7ff7fffdffddfffffd7ff7fffdff7ff7ff7f7fffdfffffddf7f7fff7dffffff7fd7fdffff7ff7dfffffdffffdf7dffffffffddfdf7ff77f7dfffdf7f7ffffdffdffdfff7dffff7fd7fdf7ff5ffffffff5dffffdd7fd7fffdfffff5dfff7fdf7ffdff7f7fdffdf7ffff7fdf7dfdf7ddf7fffffff7fffdff7ff5ff7fffd7dffff7fd7ff7ffffdfdf7ddf7f7fdffff7ffdfffdfff7fffdffffffdffd77dfdf77f7fffdf7ffffff5f7fdfffffdffffddffffffffdfffffdfff7fffdffdffdff7dfdfffff5ff5f77ffffffff5ffdf77ffff77ffff7ff77d7fff7ffdf77dfff7fffdff5fffdf7f7fdffffff7ff77f7fdffdf7ffdf77d7ffffff7ff7fffdfffffff5ffdff7fffd7dfffff7d7fdfffffdfdff7ffff7ff75ff7fffdf7dfdfffffff77d7fffdffdff5fffff7dfffffffdff7f7ff7ddf7fffffffffffdf7fffdf7fdffdfdf75dfffffffff7ff77df7ffdfffffff7fdf7ffddf7f7fffdff7fffdfff7fd7fffdffddffdfdff7ffff7df7fdffffffffff7df7ffdff7ffdffdfffdffff5dfdff5ff7ffddfdffff77ff7ffdffffffffdf7fd7fffdfffff5f77d7ffffffff7dfffdf
def rk11:ℕ:=0x1750b785a02c415f0ac054029414409f84e026012b0930480236116088043020a10007d03d41d80e6070035c1a80cd063030017a0b405702ac1500a204e025411e08904181f00ec07103581980be059029813809604401f00e406602d014009003a0160080030008000
set_option maxHeartbeats 0 in
theorem mask_11:zBM shotPs 45056 4096=m11:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_11:zTR ((2^4096-1)^^^(m11|||0)) rk11=true:=by decide +kernel
def m12:ℕ:=0xff7d7ffffffddfdfffd7fdffd7fffdffddffdfdd7fdfdffff77ffffffdfff77fffdfdf77df7ffdffff7fff5ffdf77fffd7ffffdffffddf7fffff7ffdffdff7ffdf7dff5ffdf7fffdf7ffffff7f77fffdffffff77f77dfdff5ffdffdf7fdffdfffffffddffffdffffffffff77f7fdf5fffffffffdfdffdff5fffff7f7ddffdfff7ffffdffdf5dfff7fdf7ffff7dffff7ffffdffd7fdf7fffff7dffdffff7ffdd7ffffdfdffdfffdf7f7dfffff5ff7dfff7fd7fdfff7dff7fffd7fffdffffffd7dfffff7f77dfff7ff7fdf7fffdf7f7dffddfff7ff7ff7fffddf7f7fff7d7dffdffdff5f77d7df7fffff7ffffdffd75ffdfffff7ffff77ffff7dfffd7fdffdfff75dfffffdffdf7ffdd7ffffdfffffffff7fd7ff77ff7ffffffdfddffff5ffdf7ffffdf7ffdfffd7fffdf7fdfdff7dffdfffffffdffddf7ffdffdffff7fff7fffff7ff7ffff77ffff7ffffff7d77dfffffff5f77ff7ffdff7dffffffffd7fffdffff7df7fffff77dfff77fffdfddfdff7ffff77ffdff5fffffff77dfff7ffffffdffff7df7fff5f77f7fdfdf7fdfdfffd77ffdff5fffff7d7fffffffdfff75ff7d7ffffff7ffdf7fffdff7ff7f7ff77dffd77fffffdff7d7ff7fff7ffdfffdffd77fffff7df7ffdff7dfffffffff7fd7fdf5f7fffff7fffddfff77f7fffddffdf5fffd7ffffd77fffff7d7fffff7fdffff5fffdfdfffffff7ff77d7dfffdf5ffdf
def rk12:ℕ:=0x17d0bb85c42d21640ae855c2a214d0a2850027413309804a824a12008c845021e10808183f41ec0f007583901bc0d606683181860bc05a82c81580a50500264128091046021c0fe07c03b01bc0d406502f015809e04902280f806e03101580980400180098038012000
set_option maxHeartbeats 0 in
theorem mask_12:zBM shotPs 49152 4096=m12:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_12:zTR ((2^4096-1)^^^(m12|||0)) rk12=true:=by decide +kernel
def m13:ℕ:=0xfff5ffffffdfff77ff5ff7f7fdffff5ffff7fd7ff7dff7ffdf77f7ff7ff7fdfdffddfff7ff7ddfffffffff7ddf7ffff7df7fdffdf5ff5ffdd7fffdfffdfff7fff7dfdd7fffff77df7ffff7fdf7fffd7fdfff7dff7f77fffffddffff7ff5f7ffffdffffff7fd77f7fdf5ffdff5df7ffdff7df7ffdfffdfdff7dfdff7fffffdfffff7ff7ffffffd77ffdff5ffffffd7fdffff7f77fffdffff7f7fdffd7df7dffffffdffd7ffffffdf7dff7ffff7fffdfffd77dffff5dfdffff7ffffdf7dfdf75df7f7df7fffff7ffffffdffddf7ffdf7fdfdf75fffff7d7fd7fdf7ffdff7fffffff7dffdffff7fdfff7fffdffdfffd7ffffff7ff7fffdfdfffff7f75d7fffdfffff7fffffff7fdf7ffdff5df7dfffffff7f7fff7ffff7fdfdf7fffff7dffddf5ffffffdffdfdffff77dfff7fdfdfffff5ff7fffffddfdffff7fffddfffffff7ff7f7df7fff7fffff7dfddfffffff7df7ffff7fff5f7dfffdffff5dfff77ff7d7fffddfff75dfffffdffffdf7dfffd7ddf5fffffdf77dfff7fff7f77f7fffdf7fdfdffff7fffffffdfffffdffdfff77ff7ff7dffdffffdff7f7fffff7fdffdfffffd7fdfdf7ffffff7f7ff7ff77dffff5f77dffffddfdffff7ff7dfffff7f7ddfff7ffffff7ff5ffff7dffdfffffddfff7ddf7df5ffdd7ffffdffff5fffff7ffff77fffff7fffffdffddffff7f77dffffddffff7dffffff77ffdff7fffd7fd7ffff
def rk13:ℕ:=0x17e0bc85c82d81640af05642a014b0a184f426e1310958488238117089043020e10007d83dc1de0e607083681a20cd064030c17e0b805a02b41500a104e025812208d04382080f807403681900be05802a814009404702080e406602d0140088032015008802800c000
set_option maxHeartbeats 0 in
theorem mask_13:zBM shotPs 53248 4096=m13:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_13:zTR ((2^4096-1)^^^(m13|||0)) rk13=true:=by decide +kernel
def m14:ℕ:=0xfffffdfdf7ffffd7fff7dfff77d7fffffffdf7f7ffffdfdfffff7f7ff7fffffffffdfffd7fdffdfdfffff7f7fffffffdf7f7ff77ffff7dfffffffffdfdff7dfff75dffd7fd7fffdff7ffffffffdff7fffdfff7dff5dffffddf7f7fff7ffdff7fffd7fd7fdf7f7df77dffdffffffffffff7ff7dffdffddffffffffdfdf7fff7ffdfffdfff7fdffffdff7df7ffdfffffddffff7ff5f7ffffff7dfdfffffffffd7dffdff7df7ffff75ff5f7dffffffffddfdffddfff7fffdff7ffdf7ffffdfdffffffff7f7fff7ffffffdfffffdffdf7ff7f7fffdf77ffdf7fff7f7dfffff5f77f7ffffd7ddf7ffffffdfff7ddffff7fffffddffdfffffd77ffdf75fffff5ff7f7df7fdfdff5f7fdfdffffffffffffdfdff7ffff77dffd7fd7fdfff7fff7f7fdfdffff77df7ffdff7dfdf7fd7ffffdf5ff5ffdf7ff7ff77ffff7dfffdfdd7ddfdffffffffffffff7fffffffffd7fff7f7dfffdfdf7fff7ff7df7f7fffddffffff7fffdff5fffff7df7fffdf7dffffff7ffffffddfffffd7fd7ff7fdf7f7fd7ff7fd77fffffdfffdfddfffffffff7ffffff7df5ffdf77f7ddffff5fffd77fffdffff5ff7fffffdf7ddfdf7ff77ffdfffff7ffddffffff77ffff7dfffd7fffdfffff7df7f7fdffffdf7fd77dfdfffff7ffdf77f7ddffdfdff7ff7ffddfddffffffffdfdf7fff7ff5ffffffd7fffff7fdf7ffff7fdfffffff7ffdfffdfdf7fdf7fffd7
def rk14:ℕ:=0x16d0b405882ba15a0aa054429614709f04ec26812e0928488238118089843421210307e03d81e00ec07483901bc0d6068833018c0bd05a82cc1560a504f025412008704302040f607603801b00cc05e02c015809a04701f80e806a0300148088034015008002c00e000
set_option maxHeartbeats 0 in
theorem mask_14:zBM shotPs 57344 4096=m14:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_14:zTR ((2^4096-1)^^^(m14|||0)) rk14=true:=by decide +kernel
def m15:ℕ:=0xfffd7ffffdffff7ffffffd7fdfff77df7ffdffdff7ffddffffff77ffdfffdf7fffd7fdffff7fffffdff7ffff77d77ffff7dffdf77f7fd7fdffff7f7fdffffdd7fff7f7dffffffdffff7ffdff7d7fffdff7ff5f7fffddfffffffdf7fffdff5ffff7fff7ffffffdfdfffdfff7ff75ffffffdf7dfddfdff7ff5ff7ffdfffffffffdfff7fdf7ffffffd7ff7dfffffff77fffdfdfffffffffdf7f7fff5ffff77f7fffffffdf7f7dffffffd7fff7ffdd7ffffff7ffdffff7fdfff77fffffddfff7df7fdffffdffffffdffffdfffdf7dfffffffff7ddffd7fff7ffdf77dffdfdffdffff7dff7f7fdf7df5ffff77f7fd7fffdffdf77d7fd7fdffff7fffdfdf7dfffff7df7ffdf77ffff77fffd7fdffdf5ffdff7dfdf7fdf7ffdd7ff7fffddfffffff7dfffffff7ff5ffff7ffffffdffff77ffdff7dffff7df7f7ffffff5fffffffffd75ff5fffffff7fd7dffff7dfffffddfdff7fffff7f7fffdff7fffdffdfdff7ff7f7ffffdfff77fffff7dfff7df7fdfff7df7fdffff7ffdff7dffffff7ddfff7ddf7f7ffffffff7dfffdffff7fffffff77ffff77ff7f75fffffdfffffffffdfff7df7dff5ffff7ffffff5df5ff7ffff7fffdff7ffddf7f7ffffdf7f7ff77d7ff7dffdfffdf7fffdfffffff7f7fdffff7dffff7dfffffffdfffffdf7ffffdf7dfff7fff7dfdf7fdf7f7df77ffddf7ffff7ffffd7df77fffff7f77ffdf77ff5f7ffffd
def rk15:ℕ:=0x16b0b385842b61560a9052c28413c09c04c8258127091847822a112086842420a0ff07d83d41e00ea073838c1b80d6066831817c0b805902a414209d04c825411e08904181f40f207303781a00c405b02b815009a04a02280f406e02f015809804601d00a803c00e000
set_option maxHeartbeats 0 in
theorem mask_15:zBM shotPs 61440 4096=m15:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_15:zTR ((2^4096-1)^^^(m15|||0)) rk15=true:=by decide +kernel
def m16:ℕ:=0xff7ffffffdffffffffdffff7fffffffff5d7fdfdf77dffff7f77fffff5ffdf77f7ffffffddffffddffffffffffff75ff7f7dffdffff7dd7ffffff7ff5f7fff7f7fdffffffffdf7dfffffff5ff7f7fdfdfffffff7fff7ffff7fdfdf75f7fd7fff7fffffffffd7dfffff7ffdf77fffdf7dfdfffd7ff7ff77ffdff7ffff7dfffff7ffdfffdfff7fffff77f7fdfff7dff5f7ddfffffd77dfffffffff7fdffff7ffff7ffffdffff7ffffffd7fffdfffff7ff7f7dd7ffffffff7fdfff7dffffffd7ff7ff7fff7ff7dffdffff7ffffffdf7f7ff7ddfff77d77fffffdff7f7fff7ffdff7ffdff7ff7dffdf7dfff75f7fdfdff7ffdff7ffff7ffffff7ffff7ff7ff7dffdff5ff7f7ff7fdf7f7ff7ff7ddfddfffffdf7ffdd7dff5ff7f7ffffdffffdf77fffffff7fffdfffd7fdfff7fff7ff5d7ffffd7dffdffddffd7fdfdffff7fffff7dffddfdf7fdffdffff7fffffddfff7fd77ff7f77ffffffdf7dfff7fd7fdffffdffdffdf7ffffff7ff5ff7dffdfdffddfff7ffffffdff7ffdffdfffdfdf7fff5fffdffdfddf7ffdff7f7fffff77dfdffff7fffdff7ffff7ddffd7ff77dffffffffdfdfffff7fffffff7fffdfffffff7ff7ddfdfffffdffffffd77ffdf7ff77ffff7ddfdffffffffdff5ffff7df7ffffd7dfffff7fffdfff7fff7f75f77fffdffffdffdfffdfffffff5ff5df7d7ff7fdffffdf77ffddffdfdff7ff7d7fff7df7f75
def rk16:ℕ:=0x16c0b505a02be1570a9053c28e14209e84dc26a12c0940484236116089842820810107f03e41e60ee07483941ba0d7068032418a0c005c02c81520a4050026412208c04302000f407403801a00c805e02b8148098047022010007803501800a004a01e00c8044014000
set_option maxHeartbeats 0 in
theorem mask_16:zBM shotPs 65536 4096=m16:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_16:zTR ((2^4096-1)^^^(m16|||0)) rk16=true:=by decide +kernel
def m17:ℕ:=0x7dffdff7dffd7dfffff7f7dfffffdd7fdfdf7ff7fdfdf7fffdf7dffffffff7df7ff7dffffdffddfffffff7f7fdf5ff7ffff77fffdf7ff7ffdffff7fff7dfffffffffffdfdfffffffffdfdf7dfffffff7ff7fff5ffff75ffff7ddffdffffddfff7ddffdf7f7ff77dfddf7ff5ff7ffffffff7dffffdfffffff77fffff7df7f7ff7dffdff7d7fdffd77ffff7ddffffffffdffff7f77ffdfffffff7ddffdffd7dfffffff7fdfffffffff77ff7ffdffddfffffdf7ffff7fdf5fffd7ffffd75ff7ffffffffdd7dfffff7ffffffdf5ff5ffddffffdf77ff7ff7ffff7df77ff7f7fff7dfdfffdfdff7ff7d7ff7dffdf7dfffdffd7fffdffdfffdffffdfffff7d77f7dfffff7f7fff7ffdffffffffddfffffdf7ff5ffdff7fffff7ffff77d7fffdff7dfdff7d7ff7fd7fffff77df7d7dd7fdfffffdf7fffff5dfdffddfffffdffff7ffff77dfdf77ffdff7ffffffdfdffdff7ffff7fff7ff7ff5f7fd7fdffdf5ffdfffd7dffdff7ff5ff7ffddf5ffff7ffffffdff7ffdfffdfffffdffdfdfffff7ffff77dffff7ff7d7ff7fffdf7fd7ffffdffdfdfffff7dffd7dfffff5f7ff7fdf7ffffffdffd7dfffff7fffff7dfddffdfdffff7ffffdfddfdf7fff7d7fff5dfff7dfffd7fff5df7ff7ffff7ff7dff7ff7ffff7fdf5df7fffffff7fffdff5ffff7ff7ffffdffff5ff7ffdd7dffdfffffff7ff75fffff5ffffffdffdf7ffdfffdfdfffff
def rk17:ℕ:=0x1770b785a42c415d0ab85442981480a30504276135096049824611c089843c21610408103f01ec0ef075038c1bc0d606783201880bd05c82d41600a8050826012008d04302080f4072035819c0c605d02c014409804602080ec06a02d01300800340150070020008000
set_option maxHeartbeats 0 in
theorem mask_17:zBM shotPs 69632 4096=m17:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_17:zTR ((2^4096-1)^^^(m17|||0)) rk17=true:=by decide +kernel
def m18:ℕ:=0xffdffddfff7fdffdfff77ff7f77d7ff7fd7dfffff7ff7dffffddf7ffff77ffddf7df5f7fff7dfddffff5ff5f7fffff7fff7ff5ffffffff7dfdff7f77f7fff7dffffff7ff7fd75ffdf75fffffdffdff7ffff77ffdffddffffffffdfdffdffdfffff7dffdf7dfff7ff7ffffff5ffdf7fffff7df7fffff7fd7fffff7fdf5ff7fffdffffddf7ffddffffdfffdffffdffff7df7fff5ffff7fffff77dffff7fffdffff5dffff7f77ffdf7dff7f7ffffdffff5ffff7fff7f7fd7fffff7fdfffffff7ffdf7ffffd7ddf7ff7fffdf7ffffffffff75ff7fffdf7ffff77f7fd7fffffffff7f7ffffff5df5f77ff7fffffddf7fffdfffffff7ffdfffdffffdffdfffffddf7dfdf7fffff7ff7fdffd77ffdf77ffff7dffdffdff5f7ffffff7df7ffddffd7df7dff7f7fffff7fffffffffdf7fffff75ff5ffdff7ffdf7fdfdf7fff7fffdffdfdfffdfff7ff77df5fffdffdffd7dffdfffdfffffdffffff77ffffffffddfdffdd7ffffffffffff7fffdfddf7ffff7df77ffddfddfff7ff77dfffffdffff7f7fd7ff7fff5ff5df7f7ff7fffffffdfffffff7ff5ffdff7ffdf7dff7ffff77dffd7fffdffff7fffddfdfffff7d7ffffff5dfff7ddfffffff7df7ffddf7f7ffffdffffff7ff7fdf5dfdffdff7d7fdf7ff7ffffffd7dfffdf7ffff77ffff7ddffff7fffffdffdff7f77fffffff7fdfff7dff7f7fd7fffff77ffffffff7ff7ffdf7fffff
def rk18:ℕ:=0x1700b505882b81550a6051828213a09984b425012408f046422610d084040c1fe0fa07883b01ce0e306e03641a40ce063030417c0b805982ac14c09c04c825011808704001e80ec070037819c0be05a029014009004201e80dc06202c01200780300130070020008000
set_option maxHeartbeats 0 in
theorem mask_18:zBM shotPs 73728 4096=m18:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_18:zTR ((2^4096-1)^^^(m18|||0)) rk18=true:=by decide +kernel
def m19:ℕ:=0x7fffd7fff7ffdfffdf7f7ffffdffff7fffffddfdffdffdff7ffff75ffdffdf77fffd7fdfdff7f7fffffffffdf77d77ffdf7fdfdfffffffffff7dffff7fffdffdfdffffffd7ff7ddf7ff7fffff7f7dff5ffffffffff7dff7ffff75fffdfdff7dffffff7ff7fffddfff7df7ffffd75ff7f75dffdffdffffff7fdffffddf7df5ffdffffffff7ffdfffd7ff7fdf7ffdf75fffdffd7fdfffffdffdfff75df5ffdf7ffffd7dff7f77fffffff7fdffffdff7ffdfffff5fffd7ffffd7fffdfffff7ffff7fffdf7fff7dffdffdfdfffff7f7dff7ff7ff7d7fdffd7fff7ffddf7ffdd7dfffffff77ffffffdf7ffff7ff7fffdfffff5ff7f7df7fffff77fffffff75ffdfffdf7dfff75ffdf7dd7fdfffffdfdffdffffffffffffff5d77fffdffdfffffd77dfddfdffdff7fffd7fdffdf7ffffffffdffdfffffff7fffdf77ff7ff5dfff7ff7fdfdffddfff7fdfdffff77dfff7fffdff5ffffffdfdf7dfffff7d77f7dfffff7f7fff7fffff7ffff77f7fffffffffdff5ffffffffdffdff7fffdfdd7fdffffddfff7fff7ffdf7df77d7fffffffffdfffdfdf7fdf7ffffffffddf7ffff7fff7ffdff7df5fffdffd7ffffdf5ffdff7f7ff7ffffff5ff7fffffdffffffff7ffff7dfffffdf77dffff7dffff7fffdfddffffff7fd7ff7df77dffff5fffdffffdfffff7ffff7fdfdff7ffdff7f7fff7dfdffff7fffddfffffff7dffffff77ffdff7fff
def rk19:ℕ:=0x1680b185782b21510a5851428213c09b04bc258125090846422410a08383fc1f40f107583981c20dd06c03481960c305f82f01680af0528284138096047822c10e08003c81d00dc06703181780b6054026812408a03f01c00c405a02a01200800300140070024008000
set_option maxHeartbeats 0 in
theorem mask_19:zBM shotPs 77824 4096=m19:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_19:zTR ((2^4096-1)^^^(m19|||0)) rk19=true:=by decide +kernel
def m20:ℕ:=0xf7ff7f7fffffffffffffd7ffffdf7ffdffffffffdf77df5ff5fffffdffdfffffff7fffdfffdf7f7ff7ffffd7dffff77ff7d7ff7ddffffdf7ffffdffff7f7ddffffff7fffdfffd77f7fd7fff7ffffffdffdf5ffffffd7fffdff7dfffffffff7ff77dfdf7fdffd7dffffffff7ff7ffdffdffdf7fd77dffffdffdffdff7dffdffff7ff5ff7dfff7ffffff7dffffffffff5ff5fffffff7fff5fffdf7fffffdff7ffdf7ff7dffddf7fffdfff7ddffff5fffffffffdfffffff7f7fffdff5ffdf77fffdfff77dfdf7df7fdfff7dff5ffdffffffd7ffffff5df7f7ffffffff7fff7f7fdf5ff7ff7f7fd7fff7ffff7df77dfffffffdfffff7d7df7ffffffdf7fffff77ffdfffffff7dffdff7f7ff7fffddffdfff7fdffffdfffff7ffddffdfffffdffff5fffdffdffffff7fdffd7fffddfdffdf7ff7fff5dffffdfffffffffdffffdf7ff7fdf7df7f7dff7d7fdf7fffffdfffd7ffffff7ff7fffffdd7fdfff7fd77d7ff77fffffdfffffffffdffffdfffdfddffdf7f77ff7fffff7ffdf7dfffdffff7fffff7fffffdff7ff5f7ffffffff7fdfffffd7ff7df7dffff75ffffffd75fffff7fffffffffdf7fffdfff7ddfdff7ffff77d7fdffff5fffff7f7df77ff5f7dffffffffdffffffdf7ffdffdff5ff7fffffff7dfffff7ff7dffffddf7f75ff7ffddf7ff7f7fdffd7fdfffffffffffffdf7fff7ff5f7fdfdd77ffffffd77ffdff7df5ff
def rk20:ℕ:=0x1620af85682a81500a5851427a13809984b825012508e046022210c08304081fa0f807883b01d20e206d035419c0ca06102f416e0b205702a014809f04d825011e08b04101f40f006f03681a00c405e02c015809a04802280f406e030016009c0440190098040010000
set_option maxHeartbeats 0 in
theorem mask_20:zBM shotPs 81920 4096=m20:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_20:zTR ((2^4096-1)^^^(m20|||0)) rk20=true:=by decide +kernel
def m21:ℕ:=0xf7fffdfffd77f7dfffff7f75f77dffdf7dfff77ffff7fff7dfdff5f7fffff7fffdff7dffd7fdffdfff77ff7f7dfffffffffffffffdfdff5ff5dffffdf7fff7f75f7fffff75ffffffdf7d7dffdff7ffdffff7fdf7ff7ffddfff7df7dff7f7fffffffdffdfff7fdffffddfdfffffdf77ffddf7ffdffffffffdfffdfff77df7dfff77ff5ffdf7fdffffddfdf7ddfffffdffff7ffdffff7fff7dfff7fdf7dfdff7fffff5d77d7ddffff7fffff7dffdfdfffffffffdfff75df7f7fffffffd7fff5ffffffffff7fffff7fdfff7dfffff5f7ffffffff77ff7ffdffff7fffffffff5ff7dffffdffdffffffd7fffddfff7ff7fffffffdfdfffffffffdffdfffffdfff7fdfffffffdffff7ff75ff7ffddffd7fff7ff7ffdf7fffff7ddfdfffdffffdfffff7f7ddffffff7fff7f77fffd7fffddf7f77f7ffffdf5ff5f7fdfffffd77fffff5df7d7fff7df5ffff7fdfdfffffff7fdf7dfff77ffff7fffff7ffffdfff7ddfff7dffddffffdd7ffffff5ff7fffff7d7ffffff5fffdffd7ff77ffff7ff7ffffdfddfffffd7fffdffdffdff7f7ff7fd77ffffffffffffdfddf7f7dfffffdfffffff7ff77ffdff7ffdff7f7fffddffdfffffffffffd7ffffff7ff7f7dffdfffff7d7ffffdfdff7ffdff7dfdffdffff7fdfff7fdfdff5ffdd7fdffff7ff7ffdd77fffdf7dfdf77ffffffdfddfff77f7fdffff7df7ffdd7ffffff7dfdfffffffffd7fd
def rk21:ℕ:=0x16c0b285742ae1510a5051428213a09a04b024c12008e045822210b08203f41f00f207403901ba0d906b034419a0c8062030017a0b905a02b81500a404f825c11e08804001ec0ee07103581940be05a02a813809404702080f007203201680a003e019009003000a000
set_option maxHeartbeats 0 in
theorem mask_21:zBM shotPs 86016 4096=m21:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_21:zTR ((2^4096-1)^^^(m21|||0)) rk21=true:=by decide +kernel
def m22:ℕ:=0x7dfffffffdfffd7ffffffddf5ff7ffff7fff7dfdfffdfffffd7fdfff77f77fffdfddfff7fd7fdfdd7fff7ffff7fffff7fff5fffff7fffff5fffff7ffff7fff5ffff7ffffffffffdfdfffff7dffffdffff75dfffffdf7ffff7dd77d7fff7ffffffff7f7ff7fffff7df7fffffffdfdf77ff7ffff75ffff7dd7fd7fdfffffff7ff7f7fdffff7ff7d7fffdff7dfdf7dffff7df7ffffffffffdfdf7ffffff5f7fdfff7dfffff7dffffff75dfdffff7fdffdfdff5ff7ff7dfdfffdfff7dff7f7dff5ff5ffdff7d7ff77ffffffdffdffd7fdf7ffffffffff77ffdff7ff7d7ffffff7ff7dffd7ff75dfdf7ddf7ffdfffdf7ffdffffffdffff7f7ddf7d7fff7ffdff5dffffdff7fffff7f77fffff7dffffff7fdfdfffffdf7dffffffd7ddf7f77fffdffdffffffffdf7fffffddfff7fd77dffffdff7ffddffffdfffff7f7ff7fffdffffffff7f7fdfffffff7f7dd7ffffffdffdfffdfff7dfffffff75dffffdff7ff7ffddf7dfdd7ffffffff7ffffdf7df7f7ffffffddf7dfdfffffff7dff7ffff77d7fd7fd7dfffff5fffd7ffffffffffdfff7fdffdfdffdf7fffff7fff7ffdf77dfff7fffff7fff7dfdff5ffff7fdf7ffffffffdffff7ffffdf7dffff5ffff7ff7dff7ff5ffff7fff7ffffffff7ffdd77ff7ff7fffdfddfffffff5fffffff75dffff7d7ff7dfffffffffdfffffdfdff7f7fff7f7ff7fdfff75f77ffdff7ffdfffff7dff
def rk22:ℕ:=0x1680b185782b21520a4851428013c09d04d8260128091847822c11108584102000fb07b03b81ce0e006c034819e0c905f02e41660ac053828813c096049823011008404001e80e806e034018c0bc055027012c08c04001d00dc06402c0140084038015009003400a000
set_option maxHeartbeats 0 in
theorem mask_22:zBM shotPs 90112 4096=m22:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_22:zTR ((2^4096-1)^^^(m22|||0)) rk22=true:=by decide +kernel
def m23:ℕ:=0xf5ffffffdffdf7fffff7dfdf7ffffff7ffffffff7ffdf7ffffdffffdfffffdff7dfffffdf5fffff7ffdf7dffff7ff77f7ffffffff77f7fd7fd75ffdfffdfffffd7fdf7fffffffffdffff7fffff7ffdfffff5ffffffffdd7fffff75f7fdfdd7fffff7ff7fd7ffffffff77dffdffdf7fffffdff7d7dd7fffffffff7fffff5ffff7fffff7fffdff7fffdffffff7fdf5ff5f7fffff7fdfff7ffffdfdffffffff7fffdfff75dfdff7dfff7dfffff7ffff77ffdffffffffdf77ffff75fffff5ff7f7fdf7dfdff5f7ffffff7dffffff77dffff7fffffffffdffd7dfffffddffffff7fdffffddf7f7fdfddf7f7ff7ff7fffdfffffdfffffdfffdf5f7ffffffddfdffdf77fffffdff5ff7ff7fffd7ff7fdfdffdfffffffffdffff7ffff7dff7fffffddffdffd7fff7ff5ff7fffdf7df7ffff7fdfddffdfffffffff7dff5ff5f7fdffffff7fdf7f7ddf7dffffffffffff7fffddfddfff7dfffdffdfdffdff7f77ffff7fffff77f77dffff5ffdff7dffdfdff7ffdfffffff7ff7fdf7fffff7f7df7ddffff7d7ff7dff7ff5ffdfffffdff7ff7ffff77dfdd77ff7f7ffffffff7dffdf77dfffffffdff5fffdffffff77ffdfffdfffffd7ddfff77f7fffddfddf7fffff7ffff77ffdfffdf7ffffffff5ffffffdfdff7dfff7fdffd7ff75ff5fffdfffffff7dfff7fff7d7df7dfffff5ffff7ffffff5f7ff77dffd7fff7fffdffdfdfffffdff7ff
def rk23:ℕ:=0x1600ad85582a61500a5051027c13809984c025612308f846422410e08584102000fd07a83c01d80e406f03601a80d0064031017c0b805982b41560a504f826012808d04302040f807703781a40ca05d02b014409404402000ec06602d0150090036018008802c008000
set_option maxHeartbeats 0 in
theorem mask_23:zBM shotPs 94208 4096=m23:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_23:zTR ((2^4096-1)^^^(m23|||0)) rk23=true:=by decide +kernel
def m24:ℕ:=0xdfffffff7f7ffffdfdffdfffd7dffffffff7d7fdfddffdfff75f7fdffffdffdff7fffdfff75fffff5f7fd7fff7ff7f77dffd7ff7fdfff7dffff7fdfddffffff7ff7ddf7fffff5dffffff7fdfdffff7ffffd7ddfff77fffdfdffdffff7fdffdfff7fff7f77fffdfdffdfffffdd77ffdff5ffdf7dff7fffdffffdff7f7ff7fff7dfff77ff7dfdff7ffffffdf7d7df7ffffffffffdffd77dfff7fdffd7fdfdfffff5d77fffdfdffff7ff7fffff7dffdff7ff7dfffffdfff7df77ffdf7ffffffffffffdf7fffdf7ff7fd7ff7fffdfffff7dfdfffffff77dffffddffffdffffffdfddffff7fffffff7fd7fdfff75f7fdfdff7ffdff7ff7ffffffdf7f7fd7ff7fff5dfff7fdffffdfffdf7ff7f77ffffffdfffffdf7ffddf7ffdfffd7ffffdffffdf7fffffffdffdfdf7fffff7fff7ff5ffff7fdfffffffdf7fff7dffffddf7ff7ffff7ddf7dfdfffdf7ffff7dffffffdffd7dd7fffdff7ff7dffff7ffff7ff77fffffddf7f77f7ffffd77fffffdff7fffdfffffff7f7ffffdfddf7ffdf77fffd7ffffffdffffffdffdffff5f7fdfdff7fffffff7fdfdfffffdff5d7ff7fdf7ffdf77fffffdffdffff7ddfff7dffdffff7fdf7f7fd7fff5ff5df7ffdd7fffdffdffffffd7dfffff7dffffffffdf5ffdd7ffffdffffdf7ffffd7ff7dfffffdfffffdff5ffff7fdfff7ff7fff7ff7df7f7dff7ffdff7f77fffd7fdfdfffff7ffff75dfff
def rk24:ℕ:=0x16e0b505942bc1570a9052428413d09b04c8256126090046822610d08384041f80f607703a41c60e006d03541a00cb06382fc1760b305702a814809f04d825812408d04281fc0f207503601a40c805e02d815409e04702100f006602e014808803a01800a003400a000
set_option maxHeartbeats 0 in
theorem mask_24:zBM shotPs 98304 4096=m24:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_24:zTR ((2^4096-1)^^^(m24|||0)) rk24=true:=by decide +kernel
def m25:ℕ:=0xff7fffffffd7fdfdf7fdf7ffdf7fffdf77dfdffff7fd7ff77df7ff5dffdffff7fffff5df7fffd7dffff7fffffffdf5ffdf7fff7ffffffffffffd7ff7dfffdfff7df77ffdff7ffdfffdf7f7fff7ff7f7fffffffdffdfffffffffffd7dff7fffdf7fffffdff7f7fdf7ffddfffffff7df7dfffffffff7dfffdfdd7fdfdf77f7fffff7fffdffdfffffff7ddfdff7df7d7fffddf7f77fffffffffdfdf7fd7ff7fd7fff7ff7fffffdf7fffff7dfffffff7fdffffff7fffffffdf7f77ffff7ff7fff7ff7df7ffdfffdf7ffff7ff7fdffff5ffff77fffff5ffdff7dffd7fff7ffdf7df77dfdff5dffff7f7ff7fff7fffffddfff7fffdff5f7dff7ffdfffff7ff7d7ff7fffffffffdffff7dff5ffdfffff7ffff77ff5ffdff7dfffffffff77d7fffff7fffff77dffdffd7fffff77df7fffd7ffffff7df7ffdffdffdf7dd7fd7fd77ff7fffffff7dff7ffdfffff7fffff5dfffffd7fdfff7fffdfffffffffff7ffff77ff7dffdffdf7f7fffff7dfffff7f7ddf7dfddffffdffff7ffffff7ff7ffdf7ffffff5ffdff7d77ffffffdfdfffdfff7ff7fff5ffffffffffffdf7ffdffffffff7df7ffffffdffff7fffff7d77f7fd7fffdf7ffffffff7dffff7fff7ffdfffff5fffd7ffffffddf7ff7fffdffdffff7ffddfffffdf5ffffffffffffffdfffff5df7ffdf77fffffff77ffdf7fffff77f77f7dff7ffff75fffdffffdff7ffddfffffd7f
def rk25:ℕ:=0x15a0aa853c28e13f09c04d026212c092847c23a118089043021210107f03d41e00e807203801ba0d8069033418c0be05b82c81560a60518274130093046821c10007703981b40d406503001600aa051025011408403d01d80c805e02a012808003a018009002c00c000
set_option maxHeartbeats 0 in
theorem mask_25:zBM shotPs 102400 4096=m25:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_25:zTR ((2^4096-1)^^^(m25|||0)) rk25=true:=by decide +kernel
def m26:ℕ:=0xf7dfdd77dfff7fdf7fffff5ff7ff5ffff7fffddf7ff7ffffffffffffff7ffff7fff5ff7ffff7fdfddfdff7ffddffdfffffffff7ffffdfffffffdff7ffffffff7ffdf77f7ff7fff7dfffffff7fffffdffff7dffff7dff7df7f7fdfff7fd75ff5ff7ff7ffddfffffffff7fdffffddffffffffffdff5fffff7fffd7fdffdfdf77ff7ffff7ddffff5ff7fffffdff5fffd7fdfdff7fffffdf77f7ff77dffffff7fdfdff7dffff7ff7ffdfffffdffff7fd7ffffff5ff7ff7d7dffdff7f7dfffffdff7ffdffdfffffdffdff7ffff77d7fd77ffdf7dff7ffdf75dfdf7ffffffff7dffff77d7ffffdfdff7ff7ff7fffd7ffffffdffffffdf7df7ffffffffff7fff7ffddffdfddffdfff75ffffffff5dffff7fffdfdffdfffff5ffff7ff77fffffffffdfdd7fff7f7fff7ffdff7df7f7fd77f7fffdfffff7f77fffd7fffdff7fffdffffddfff7fd77f7fffdff7ffff7fdfff77ffff7dfffdfdf7fdfff75ff7ffffffff7ffddffdfff7dfffff5dfff7df7fff7fffff7dffffdffdf77fffdffff7ffffffffffffd7fffffffdf7ffddfdfffffffffffffffdffffdf77f7fff7ffdfffffff7ddffff7f7fff7fffdfddfff7ff7fffffffdfff77fffd7fdffdf5ffddffffdffdffffffdfff7fff5dfdffdfffdfff77fffffdf77d7dfffffff7ffffdfff75fffff7d77f7ff7dffff77dffdffdf5dfdffdff7d7ffffff7fffffffffff5df7ffffffdf
def rk26:ℕ:=0x15c0a985342901460a004e827013509704b024a11c08c045022010908103f01ec0f0075839c1be0da06b03341880c005c82d41620ad0530284138097049022410807f03c01d00da06803081740ae055028813809204401f80ec06a02f014809403c018008002000a000
set_option maxHeartbeats 0 in
theorem mask_26:zBM shotPs 106496 4096=m26:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_26:zTR ((2^4096-1)^^^(m26|||0)) rk26=true:=by decide +kernel
def m27:ℕ:=0xff7f7fd7fdf5fffffddffd7dfffdf7fffdf7ffffffffffffdf7f7df7fff7fffffff7ff7ffffffdf7ffffff7ffdff7f7ff7fffddfdff7ffffffdfddfff75dffffff7ddfff7ffffffdfffffdf7ddf7fffff5ff7fffdffdffdf7ffdf7dff7ffdffdffdf77f7fffffffffff7dffff7fdffdfff75fffd7fdffff7f75ffffffff7fffffdff7fffff5fffffff7fffff7fdffff5fffffdffddfdfffff7ffdfffdffffdffffffff5ff7f75fffdffd7fffffffff7f7ffffffffffdf7ffddffffdffdd77d7dd77ff7f7df7fffddf5ffff7ff7fd7ff75df7ffdffff7ff7fff7ff7ff7d7ddfdfffffdffff7fff7ff7fffff7f7ff7fff7ff5fffdffffffffffff77fffff7dfff7ffffdffff5ffdf7dd7ff7fff7ffffffff7dffffdfffff7ffffffdffffff7dffffffff5ffdff5f77fffff7df5ff7fffdfdd7ddfff7fdf7f7fffdffff7fdfff7fdfdff7f7dff7fffd7dfffffff7ff7ffffdffffddfff7ddfffffff7dffffdfffff5f7dff7ffdd7dfffff7f7fd7df7fff7fffd7fdfffffdfffffff7f7dffddfff7ff7ff7dffddfffffffff7dffdffdffdd77ffff7fffff77f77fffdffffffffdffffff7ddfff7dfffdfffffff5f7fdfffffd7fdf7ffff77ffffffffdf7fff7d7fdf7ff7ffffffffddf7ff5fffffffffdffdfdffff77f7df75dfdff7fffd7fff7ffdffffffd7df7ffffffdf7fffddffff5ffff7ffffffdfffffff77dffdf7ffdf7df
def rk27:ℕ:=0x15b0aa05342961450a084f4270131096049c24211a08b044421410608103f41f20f507783ac1d00de06a833818e0bf05e02dc1680af054829414209e04b824411008303e01e40e607003381800b8056028812808804201e00e006402c013808c0340140080028010000
set_option maxHeartbeats 0 in
theorem mask_27:zBM shotPs 110592 4096=m27:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_27:zTR ((2^4096-1)^^^(m27|||0)) rk27=true:=by decide +kernel
def m28:ℕ:=0xffffffdf77f7ffffdfdffff77dfddfdffffffdffd7fff7ffdf7ff7ffffdf7ffdffffffffdfffff7f7ddfffffdf7ff5ff7ff7ffddfdffff7ffffffffffdffffddfff7dd7ffffff7d7ffffdffff5f7fff7ffff7fffffffdffdffffddf7f7ddffffffffff5ff5dfff7ffffdffffdf7ff7fdf5dffffff7fd7dfffff5ffdff7f7dff7df7ffff77dffdf5fffff7d7ff7fff7fffff5fffffffffdf7f7ffffd7fdffdf7f75fffffffffffff7df77ffdfffffdfffd7fdfdfffff5ff7ff7fffffdffdff7f7fd7fff7ffdf7fd7fffff77ffffffdf7f7fdfdfffffff7fffdff5dfff7dfffffddfdffdff7dffffdd77ff7f7ffffdfff7fffdfffdf7f7fff7df5ffffffffff7dff7ff7ff7fffd7dffff7dffff7ffffffffffdfff7ffffffdff5d7fffff7fff7f7ff7fdfff77dfff7ff7fffff7dff7ff7f7fdffdffffffffdfff7ddffdfff77ffffffffdff5ffdff7f7fffdff7fffdf7d7fdffffffffff7dfff7fffdfffff7d7fff7ffffffd7ffffff5ff7f75dffd7ddffdf7f7ff77ffdff5df5f7df7fdfdf7fffffffdfff7fff7dffffdf7fffdff5dfdffff7fdfdf7fffff7fdfff7ffffff5ff7ffffffdfdfffff7ffffffff5ffff7df77d7fdf5fffff7ffff7fdffdfff7ff7fdffff7ffff7fd7fffdf77dffff7ffff7ff7ddffffffffd7dffddfffffdf7fffffdffffffdffdffdf7fffff7ff7ffdf7fffdff5fffdfddfddfdf7ffffffdfffff5
def rk28:ℕ:=0x15e0ad054829c1480a304fc27213609784a824e12108d845821e10808003ec1ee0f107683a01c20dc06a834419a0c605f82e41680af054829814609c04b024411a08704101ec0f007303801940b8054028012408803f01e00dc06002a0130080034016008803400a000
set_option maxHeartbeats 0 in
theorem mask_28:zBM shotPs 114688 4096=m28:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_28:zTR ((2^4096-1)^^^(m28|||0)) rk28=true:=by decide +kernel
def m29:ℕ:=0xffd7dffdff7df7f7ffffffdffdfffdfdff5fffff7fffdfdfffffff7fd7fffffffff5ff5ffff7fffddfffffdf7fffdf5dfdffdf7fffddf7fffffffffd7dd7fffff7fff7ffff75fffff7ffff7df77ff7ffff7ff7fd75ffffffdf7fffd7fff7ffdffff7fffdffdfffd7fd7dd7dff7ffddffffff77ff5ffdf7fdffdffffdf7fff7ffdff7ffffffffffffd7fffff7ffffffff7dff7ffdff7fffffdfffffdd7fdffd7fff7ff5f7ff7df7fff7f7fff7dfdf7fffdfffdf7d7fffdffff7fffff7fd7fdf5f7fdf7dfddffff7f7ff77f7ffffffdfffffffffdfdff5ffdf7ff7fff7fffffffffdfff75fffff7fffd7df7ddffffdfffffff75dfdff5ff7f7fdffdf7f7ff77ffddf7df7fffffff7ff77ffdff5fffdfddffff5ffdf7fdfff7dffff77ff7ffff7fdfdf7df7ff7ffffff7f7ffffffdffffffffff77ffdffddf7f7ff7ffffdffff7ff7ffff7dff7dfffffff7ffdff7ffdff7dffdfff77dffffffffdffff7df7ff5ff7fffd7dfffffdf7fffdff5ff7f7fdfffffdf5fffffff7fdffdffff5ff7f77ffddffdfff7fd7ff7ff7fdfff7ffffd7fd7fdf7ff5dffffdf7fdf7ffff7ffffdf7df5fffdffffdff7ffdffffffffff7fffdff5ffffffdffffff77ffffffffdff7ff5d7fffff7fffff7ddf7ffffffff7f77dfff7ffffff5fffff7d7fd77ffdffdff7f7df7ffffffffffffdf7ffffffff77ffdf75df7fffdffdffff7ff7ff7fffd7ff7
def rk29:ℕ:=0x1660af05682aa1520a6051427e13a09a84bc25212308f045421c10a08404142000f907903b01cc0df06b834c19c0cb06302fc16c0af0550288136096048823811008403f81e40ea06e034818c0bc056028012808403d01b80d406202c013008403a015009003400c000
set_option maxHeartbeats 0 in
theorem mask_29:zBM shotPs 118784 4096=m29:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_29:zTR ((2^4096-1)^^^(m29|||0)) rk29=true:=by decide +kernel
def m30:ℕ:=0xff7dffdf7ffff7fdfffffffffffff5f7ff7ff77fffffffffdffffddf7f77dfff7dff7ff7f7ffffffdffdff7fffd7fdffff7fffffff77dfffffdffff7d77dfdffddfff7fdffdfffffdfffffffff7fdfddfff7df77ffffffff7ffdfffdfdd77ff7ff7fffffdfffff7f7ff77ffff7fdffff7ff7ffff7ddf7f77d7fdfffffffff77fffdfdd7dfffff5ff7fffff7fffffffffdfdff7ff5ffdfffffdff7df7ffdf77ffdf77ffdff7f7fd7ff7ddffffdf7fffffffff7ff7ff7fffd7fdffffff7fffdffdffdf7fff7f7ff77ff7fffdfff7fdffff7f77ff7fffdfdffff7ff7fd7ff7ddfff7fffffffdfdff7ff5df7dfdfffffff7fdfffffdffdfff7ff77d7ffffff7fffffff7fd7fdffffffffffdf7fffff77ffff7dff5df5ff7dfff7fffddfff77dfff7ddffffff7fdfffffffdfffffdff7dffff5ffdfffdffffddffdf7ff7ff7ffdd7ffffffffffffff77ff5f75ffffffdf5df7ffdffffffd7fff7fffdfff7dff5ff7fffdf7f7dff5fffffdff7ffff7ffffffffffdffffddfdf77dffffdffdff7f7ff7fffff7fffff7fdffffddfddfff7ff77ffffffdffffdd77f7ff7dfffffdff7dfdfffdf7ff7fffdfdff5ffffffd77ffff7fdfff77d7ff7ffffdfdff7df7f7ff7ddffff5dfffffffdffff7ff77fffdffffdff7ffff7fdffdfdf7ff7ffffdffffff7fff7dfdfffff7f7dffff7fdffff7ffdff7dfffffff7f7ddfff7fdfdfffffff77f
def rk30:ℕ:=0x15a0aa054429c1470a104f0270131096049c24611b08c044c21610607f83f41ee0f0074038c1bc0da06a03401940c305f82e01680af055829c13a096049823c11208204001d80e406c032818c0b805702a013408e04101e00d805e0270118078030015007802c00a000
set_option maxHeartbeats 0 in
theorem mask_30:zBM shotPs 122880 4096=m30:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_30:zTR ((2^4096-1)^^^(m30|||0)) rk30=true:=by decide +kernel
def m31:ℕ:=0x7f77fffdffff7ff5fffff7dfddffdfffffff7ffffffffffffdfff7fff5ffdffdf77ffff77ffdfffffffffdfffffff7df7dfffffdf5f77d7fd7ffffffdff7fffffdf7fff7f7ddfffffdf7dfdffdff7f7fff7ff5ff7ffff7fd77ffdf7dfffffff77fffff7ff7d7dffdffff7ff7fd7fff7ff7fffff7ffff7dfffff7ff7f7ddffdf7f7fff7dffff7fffffff77f7dfffdffff5fffdfdf7fffffffdffdfffffffff7fdfffffdf7dfdffddfff7ff7ffffffff7ffffff5ff5fffff7ffdd7dffffffdfff7dd7fdfdff5f7ffffdfddfdf77ffff7fff5fffff7fffdfff7dffffffdffffdd7ddfff7fffffffdf5ffdffddf7fffdffffffffff7d7dfffdfdf7ffffdffdffdfff7ff7fdfdf75ff5ff7f7fd7fff7ffff7fffff7dffddffffdd7ff7dfffffffffff7dffd7ffffffdfffffdff7dfdf75ffffffdfdffff77f7ffffff7ff5ffffffd7fdffffdf7ddf7dffdffdf7fffd7ff7ddffdffffff77d7ff7dff7ffff77ffdfffdffff5fffdfdff5ffdfffdfff7df7ffffff7d7ff7ffffffffffdf7ffdffdfffffdffff7dfffff7ffff7fdfdffffffffddf7f7fdf7dffff5ff7fffffdffff7fff7f7df7fdf5f7ff7fd7fdf7dfdf7dffffffd7ddf7f77ffffffdfdffdfffff7ffdf7dffffffdf7fffff7ffff77fffffdff7ffff7ff7fdffffddf5ffdf7fdffd7dfffff5ff7fffdffffff7dffff7dff7ffff7ffffd7ffffff7ffdd7fffffffffdfff
def rk31:ℕ:=0x15f0ac054c2a414c0a3851027613709884a824811e08b844821c10708183f81f20f507783b01ce0e106c834819a0c706102f416e0b3055029013c09b04b023c11408503e81d80de06a032017c0b6057029813808e04301d00cc05802701180780320110068020008000
set_option maxHeartbeats 0 in
theorem mask_31:zBM shotPs 126976 4096=m31:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_31:zTR ((2^4096-1)^^^(m31|||0)) rk31=true:=by decide +kernel
def m32:ℕ:=0xffff7ffff7ff7fffdffdffdffff7fdf7ffdff5ff7f7fdfffffffff77fffff5dfdfffff7ffdf7fdf7ff5fffffff7fffdffdfffffdffdff7fffff7f7fff5dfdfffffff7ffffffdffdd77dffffffffffffffffdf77ffdffff7ffffff7dffffdfffd7ffffff5f77dffd7df7fffffffd77fffdf7dfff7fff7f7df7fff7ffdf7fdfdfffffdffffffffdd7ddffff7df7f7dffffffff7dffd7ff77ffdfffffff7fffffffffddffffdff7ff7fffd7fdffffdffdffffffffdff7df5ffdf7fffddffdfdfffd7fffffffdfff7ff7ff7fff5fffff7ffff7dffdfffffff77f7ffffdfff7ff77f7ffffff5ffdff7d7fff7ffff75f7fdfdffdffffffdffdfff77ffdffddfffffffddfdf7dff7ffddffff7ff7dffffdfffffdffff77dfdd7fffdffff7fffdf7fffff75f7fffdfffdfffffffffffff5df5ff7fffdffd7ddfdff7ff7dfff7fdf7f77f77fffdffffffffff7dfdd77ff7ff7f7ffffdfffffff5fffdffdf7ffff7ff77dfff7fff5fffdfff7ff77ffff7dff7dfddfffffff7fffffddffdf7ffdfffffddf7fffffff7ff7fd7ffffff7fffdfffffffdff7ff7d7df7fffdff7d7ffffffdffdff5fffffffffdfff75f7ff7fdf7ff7fffd77dfff7fff7ffffffd7ff7fdf7ffff7fdffffdffff7fffff7ff7ddfdff5ffffffd7ddf7fffdfffffffdff7f7dffffffffddf7f7ddffffff7fff5ffff7fdfdff7fffffff7ffffdf7ffdfffd7fdfffffff
def rk32:ℕ:=0x1520a7852428613e09c04d026012a093048c23c11a089043420c10007d83d41de0ed074038c1ba0d7069833c1940c405f02dc1660ae053828c136098049023010a07d03d01c80dc068031816c0b0052027012c08803f01c80cc05c0280128078030014006801c008000
set_option maxHeartbeats 0 in
theorem mask_32:zBM shotPs 131072 4096=m32:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_32:zTR ((2^4096-1)^^^(m32|||0)) rk32=true:=by decide +kernel
def m33:ℕ:=0xfffffdfffffffffd7ff7fdfdffffffffdff5ffdffff7ff7ff7fffffffdffdffffffffffdff7f7ffffdfff7dffff7ddf7ffdf7ffffdffdfdfffff5dfffffff7fffff7f77ffffffffff77fffdfff7ddfdffdffff7ff7ddf5f77ff7ffffffdf7ffddfffffdfdff5fffdf7ffff75ffdfffd7ffffdffdfff77f7ffffdf7fffffff77d7ffffffdffdf7fd7fff7dfff77fffffdf7dfffff5f7ff7dffdffffffff7f7dff7fffffdff7dfdf7fff5ffffffffdd7fffdffff77fffff7ff7ffdf7ffffff7dfff7fdf7f7fffffffff7dfff7dff7fffffddf7ffdf7ffffffdffff7ff7fff7f7dfffffdf77dfffffdfff7df77ffdf77dffd7fffdffff7fffff7dfffff7ff7ffff7fdfddf7f7dfffffdf77ff7ff5ffffffd7fdfffffffffffdfffffff7d77f7dff7ff5f7ffffffffffdfdf77fffd7fdfdffffffd7fffffffdfdfffd7ff7df7fff5fffd7fffffffdf5ffffffdfff75ffffffdfff7ff7ddf7f77f7fdffff5ff7f7fdf7fffdfddfff75dfff7dffdff7f7ddf7f7fdf7fffffddffdfff7fdfff7dff7ffddffdfff7fffff7dfffff7ff7dfffffd7fdfff7fdf7ffdffffffff5fffffffffdfdfffd7ff7df7ffffff7f7fdffdfffffff7ff7dfffffdfff7ff77d7fffddffffff7fdffd7fdfff7ddf7d7ddfdff7ff7fffffdfffff7ffdffff7fd75ffdfffd77fffdf7ff5fffff7ffdd7fffdff7fffdffff5df7ffdfffdffffdff5ffddffdfdf
def rk33:ℕ:=0x1600af05682a81510a7051c28413e09d84d0258127090846822a11008504141fc0fa07a03bc1d60e607103741ae0d206683141820bc05a82bc1580a5050826812c08f04502180fc077037819c0c205b02b014409804902180fc0760340168090042018009803400e000
set_option maxHeartbeats 0 in
theorem mask_33:zBM shotPs 135168 4096=m33:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_33:zTR ((2^4096-1)^^^(m33|||0)) rk33=true:=by decide +kernel
def m34:ℕ:=0xdfffffddfffffffff77dffff5dfdf77fffffffffdffffdffff7fffddfffffd77ffdfffffff7fdffffffffffffffdffd7ddf7ffdff7fffffff77dfffffd77fffffddffffff7ff7fd7fff7ff5fffffdfffff7ff5fffffdfffdfffffffff7fd7dff5fffdf7f7df77dfdffffffdfffffffdfffdffffdf7dffff7ff7fdffdffdfffffff7f7ffffdffffff7fffffffdf7f7df7fffddf7ffdff5f7ffffff7ff7ff5fffffff7ddfdff7f7ff7ff7fff7ffff7fd7fffddf7ffdff7ffffffff7f7fd7fffddffff7f7fdffffdd7dfffffff7ff7fd7fdfdff5f77ffddffdfdf77dffdfff7ffffffff7ff7fdffff5ff5fffdffffdffff77fffffdff7dffffff7ff7dffffffff7f77dffff7dfdf7dfffdfdff5ffdff7fffd7fffddffffff7fdfff7dfffff7df7dffffdffff7fffffffdf7dfffffffff7fdffffdffdd7ffffd77fffff5f77ffdfffdffff7dffd7fffdff5ffdffffffdf5dfff77ffff7fd7fdf7f7fdf7ffffffdf5fffdf7dffffffffffddffffddf7ffff75f77dffffdffff7ff7ff7dffddffffdfffdffdf7ffdffdff7dfff7fdf7ffdf77f7fff7ffff7ff7fffffffff5ffddffffffffffdff7f77dffd7fffff77fffdfff7dff7f7ff7fdfffffdf7fffdffdfff7ffffff7df7f7fdfdffdf7dfffdffff5ffffffff7f7fdffdf5ffff7fffff7fdffffff7fdfdf77fffff5ffff7fdf7ffdffddf7fffd7dffff77dffffddf5df7fffdf7
def rk34:ℕ:=0x15c0ac854029c1480a2850827a13709884b425012408d046022610f08604181fe0fb07a03bc1d40e406e83601a00ca06283001780b805802a814809e04e025c12208b04281f80ee07103701980c205b02a813809404602000ec06c031015809403e01c00a803c010000
set_option maxHeartbeats 0 in
theorem mask_34:zBM shotPs 139264 4096=m34:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_34:zTR ((2^4096-1)^^^(m34|||0)) rk34=true:=by decide +kernel
def m35:ℕ:=0xf5fffffff7fdfddf7ffdfffffdf7dff7ff7f7ff7ddf7ffff7fdfffffd7dff5ffdffff7fff7ff7ff5fffffff7fdfdf7fdffffff7fff5ffff7ffffd77dfffffdffdfdffddfffffd7fffffffdfdf7ddfff7ff7dfffffdff7fffdf7fffff7fffdffff5dfdfffff7f7ffffdfdf7ffffdffff7ffff77ff7d7dffffffffdffffffdffdfff7dff7fffdf5ffdff7ff7fffff7dfdff5f7fffdfffffdff7fffdfdff7df7fffdffdffffdfffffdffff7dfffdfff75f7fffdff5ff5ffff77fffd77ffdfffd7ffffff7dffff7fffdfffffffdf77ff7f7ffffdf7ff5dfffffff5ffdf7fff7d7fffdffff7ddfffffff5ffdffdffffffd77ff7ffdd7fdfff7fdf7f77f7fdfdff7dffff7f7fdffffdffdffffffffff77ffdf7fff7f7dffffffff7df7ffdfffdfffffffff7dffdffdffff7ffffdf7ffff7df7fdffd7fffff7fdf7dffffdff7ffdffff7fd77ffffffff7f7fdffdffffff7ff7dff7df7ffdf7ff7fdfdfffffff77f7ffffffdffff7fffddf7dfdf7ffffd7ffffff7ffdfffd7fffdff7ff7ff7ffdd7fffff77ffffffdfdffff7ff77f7fdffff7ff7df7dffff7ffff7ffffffdd75fffff7ffffffff7ffffffd7fdfffffdf7fffdfff7fffddf7fffdf7ffffffffdffffffd7dfffffffffd77dfdf7fdf7ff7ffffffff7ffdff7f7ff7ff7fdfdfffd7ffffdffdfdfffdffffdd7fff7ffdff7f7ddf5ffdf7dff7dffff7fffff7dffdfff7ffffff
def rk35:ℕ:=0x1560a8052828813d09b84c825c1290918474232115087842820810107d03d41e00ea073037c1b00d206703241880bd05b82c81560a304f026812c092046822010207d03c01cc0d806803101780b0053027012008603d01d00d806002c013808c03a0170090024008000
set_option maxHeartbeats 0 in
theorem mask_35:zBM shotPs 143360 4096=m35:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_35:zTR ((2^4096-1)^^^(m35|||0)) rk35=true:=by decide +kernel
def m36:ℕ:=0xdffdf7f7dff7f7fff7df7ffff7fffddf7fffffdf7fd7ffffdfff75ffffffff7ffdff7dffffdf75dfffffdffdffdffff5f7ddffdffffdfffffff7fffffffdf5fffff7ffdd7fff5ff7ff7d7ffffffdff7ff7dfddf5ffdfffff7ffdf7ffffffdf7ff7fd7fffff7ffffdfff7fdfffffffff7fdfffffffdf77fffd77ff7ff7f7fffdff7dfff7dfffffdffffffff7f77ffdf7dffff75dfffffff7ffdf7ffffd7ff7fffffffff7f7fff5df5f7ddfffffdffff7ffff7fffff7fdf5f7dff7dfdffdfffffff7fdfdfffff5fffdfff7fffdff5ff7dffffdf7dfffff5ff7fffff7ff7ffff77f7fdffff5ffdd7ffffdffffffffffffffd77ffff7fffff7fff5ff7f7fd7fd7fff7df5fffffff7fffdffff75f7ff7dffddf7ffff7fdfdff7ffdffdff7fffdffdf5ff7fffffdfffdfff7fdffd7dff7fffff7d7fd7ff7fdfdff5dffffdf7dff7ffdf7ffffffddfdfffd77dfdfffff7fffdf7d7dfffffdffdfffffdff5ffff7fff7ffff75ff7fffd7ffffd77fffff7df7fffdfffffff7dfffffdffdf7ffddffdffff7ff5ffdffff7fdffff7f77ff7dfff7dfffff7f7ffffff5fffff7ffffffdf7ffdfffff7d7dfffff7ffdd77f7fff7fffffff7ff7dff5fffffffffdfdfffdffffdffffffdffdffff7ffffffffdffff77dffffff7fff7ff7df7f7ddfdffff77ff7fffdf7ffdfffd7fdfff7fffdffddf7fffff7ff7ffdf77dfffffdfff7fff7dfffffd
def rk36:ℕ:=0x15f0ac054829a1480a004ec26c132095849823e11a08a844821c10708103f01ee0f207583981c00db06a833c1920c505f02f41700b0055028813a096049823410607d03b81c40d806703081680ae051026011408203d01c00c805a0290130088038016008002c00a000
set_option maxHeartbeats 0 in
theorem mask_36:zBM shotPs 147456 4096=m36:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_36:zTR ((2^4096-1)^^^(m36|||0)) rk36=true:=by decide +kernel
def m37:ℕ:=0xfffff7dffdff7dffd7fdffdffff5fffdffdfdffffffdffdfdff7ffff7fdfff7ff75df7ffffffffdf7fdfff77f7ffffdffff7ffff7ff7fdf5ff7ffff77dfdfffdffff7fffffff75ffdfffff7ffff7fdfdf7ff7fdfffffffff7ddf7ffffffdfff7dd7ffffdfdffff7fff7f7fd7fffdfffdf7ffdf77fffff7f7fdffd7fffff7ffffd7dfffff5ff7d7ffffff7ffff7ffffdfdf7ffffff7ffff7fff7dfdfffff7ffddffff7ff7dffdfdff7ff7ff5ff7ffff77ffdfffd7ffffff5fffff5dffffff7fff7ffdff7d7df7ddfff7fff7fffffddf7ffffffffdd7dffdfffd7ffffd7fdf7ffffffdfffffdfffffffffffff7dfdf77dfff7fffdffdfffffffffdfdffff7ff77fffdffffff7dfffffddf5ff5ff7ff7fffdffdfdf7dff7dffd7ffffff7f7ff7dff7dffff7dffffff7ddf5ff7ff7fffffffffffff7fffffffff7ffddffffdf7fffdffdd77f7fffffffffffffdfddfdfffff7df7d7ffffffdff5ffff7ffffdf7f75dffd7fdffff7f7dff7ffdfffffdf7dffffffffdff7ffdfffd7fdf7dffff5fffffff77fffff7d7ff7fffdfffffffffd7fff5ffdf75ff7ffddfddfff7ffffffffffff7ffddf7ffff7fffdff7f7ff7dff7dfdf7ffffffff7fffff7ff7fffdff5dfff7ffffd7fd7fdfff7fffffffd7ffffff5ffffffdf5dfff7ff7ffffd7dfffffddfff7ff77ff5ffffffffddffdfff7fdf7dfdf7fff7f7df7ffffd77dffff7dffdfd
def rk37:ℕ:=0x1590aa053429214409f04e026412c094048c24011a08a043821010407e03e41ea0ef075038c1bc0da068833018e0c105f82e416c0b1057029813c099049823811a08704101f80ec06f03481900c005a02a014409004502000e406c030014809404001a00a8038010000
set_option maxHeartbeats 0 in
theorem mask_37:zBM shotPs 151552 4096=m37:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_37:zTR ((2^4096-1)^^^(m37|||0)) rk37=true:=by decide +kernel
def m38:ℕ:=0xf5fffdfff7ddfff7fd77ffffffff5f7dffffffdffff5f7fdffd7fffdffff77f7fffddf7dffffdf7fdfff77ffdffffffdffd7fdffff7f7fffdf7ffffffffffffdf77ffdff7d7ff7fd7ddfffffffff7dfffdffff7dfff7ffffffff7ddffffdffdfffff7fffdfff77ffdffffffdfff77ffdf7fffffffff7ff7ffdf7fd7fd7fff7fffffff7ffffffff7dff7ffdffddf7ffdf7fdfdf77ff7ffdff7f7ff7fffdfffffffffdf7ffdff7ff7ffdfffff7f75f7fdffdffffff7fdfffffdfdffff7fd77fffdfdffdffffffdffff5ffdfffdffffffffdf7fffff7fffdffdfdf77f7fffffffff7fffd7fffff7ddfdffdff7fffffddf7f7fdfff7dfffff5fffff7f7dffdffffffffff7fd7fffdff5ff7fffffffffff7f7fd7fff7ffff77dfffffdf7dffffdfffffdd7fff7fffdfffffff7ff5fffff7dfff77ff7ff5d7ff7df77ff5ff5f77fffdfddfff7ffffdfdf7fffdf7ffffdffffddf5ffdffff7df7ffffff7f77fffff5ffffffdffd7ff7ffffffffffdfdff7dffff5fffdfffffffdfffdf7f7ff77ff7f75f7ff7fffdff7f77fffdfddffdfffffffff7fffdff7fffd77ffff7ffffffdfffd7fffffffffff7fdfdf7fffdff7ff7ffffffffdff5dffdffd7fdffffffffffffffdf7ff7f77f7fdffffdffff7fd7fffdfffff7f77ffffffffffffffffffffdffffffd77fffff5ff5fffdffdffdfddfff7ddffffff7dff7f75ff7f7ddffff7f7ddf
def rk38:ℕ:=0x14f0a4050427813609804ac24c12308d845822410d08484102020fa07b83c41d40e607083681ae0d006683241880c005c82d015c0aa0520284136097049023410807b03a81c00d406503081740b2050025011808003c01c80d405c02d013008403c01d00b003c010000
set_option maxHeartbeats 0 in
theorem mask_38:zBM shotPs 155648 4096=m38:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_38:zTR ((2^4096-1)^^^(m38|||0)) rk38=true:=by decide +kernel
def m39:ℕ:=0xfffff7f7ffffdfdff7fffdffdfddfffffffdffff7dffdffff7ddf7dfdffdffffffdf7dffff7fffffdfffffff75dfdffffffffdfffdf5f7fdffffff77ff7ffdff7dffd7fffffffffff7fdf7ffff7ff7ff7dffdff5ffff77fffd7fdfdfffffffffff5ffffffff7d7fff7dfdfffd7fffff7fdffffdff7dffdfdfffff7df7f7fdf5fffffff77f7ffffff5ff7f77ffddf7ff7f7df7ffffdfdffdf7ff7fdfdfffdfff7ddfffffd77dffff7dffffdfffdf7ff7ffff7dfffff5fffffff7fff7fffffffffffdd7fdfdf7df7ffffdfdffdffffffffffffffff7fffff7fdffff7ff7ffff7dffffffffdf77f7fff7df5ffdff7fffff5ff7ffffffd7ddfffffff7f7fffff7fffff77d7fdfdff5ff5ffdffffffff7fffff7fffd7ff7fff7ff7f7fffddf5ffff7ff77dfff77fffffff7fd7dffffffffff77ffff7fdfff7ffffd7dff7ffdf7ffffdfff77fffffddffdffffdffffffff7f7fdfddfff7ffffffdf7fff7ff7df7f7dfffdfdffdfffdffd7fffffffdffffff77ffff75fffdffffdffdffddf7fffdfdfffffdd7ff7fff7ff5ffdff7dffdf7ff5ff5ff7d7fff7ff7f77fffffdffdffffffff7f7fff5ffffffdffdffff7ffdf7dff7ffdf7fdfff7fffff7ddfffffffffffffdff7ff7ffdff7dffff7ffdf77fffdfffffdfffffd77d7dfffffdfffd7ff7fdfdfffff5fffffffffdf7ffff7ff7ffffff5ffddfff7dfffff7ff7d77f7ddf7ffff
def rk39:ℕ:=0x1510a6852028813d09c84cc25a129092848023211508804282080fd07d03c41d60e506f03641aa0d3065832018c0c105e82d41600ad0518284138095048022c10e08003d81e00e606c033018c0bc058028812808203f01d00d006002d0138088036015009003c010000
set_option maxHeartbeats 0 in
theorem mask_39:zBM shotPs 159744 4096=m39:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_39:zTR ((2^4096-1)^^^(m39|||0)) rk39=true:=by decide +kernel
def m40:ℕ:=0xffffdf7ff7f77f7dff5ffffffffffffdfdfffff5f7ff7ff7fffdffff7ffffff7dfff7ffffdfdf75ff7ffddffffffffffff7dfffdfffffff7f7ff7ffffdf5dfdf7fdf7ffdffdfffffffffd7fdffdf5fffffffffd7dffdffffffdfdfffdf7ffddfff7fdfffffff5df7f7ff7ddf7ffff77f7dff5dfdfffff7f7df7fffdffff7ff7fdfffffffff77dfdd75ffff7fff7f7fff5fffffffffd7fff7ffff7fdfff7fd7fdfff7ff77f7ddf5dffffff77dffffdfffffffffffff7fff7ffdffffffdffdfdf77dfffffff7df5fffffff7fff5dfdfffdfff7ff7fdffff7ff7fffdf7ffdffdf77fffffffffff7fffdffff7ffff7ff77dfdfffffff7ffffdfff7dff7ffffffdfff77dffffdfffffddffdf7ff7ffff7ffffffdffffffd7dd75ffffffdf7ffdffffffffdf7fdffd7fffdff7d7fdfdf77ff7fffffff7fdf7dfdf7dfffffffffdf7f77ff7fffdf7ff7ffdd7fffdf7fffffffff7ffddffff7f7ffffdfdffdffffffdfffffff7ffdf77ffff7fd7ddffffffffd7ff7fffff7fdffffffffff7fffdffdffffffffff5f7fdffdffffdffff77fffff7ffdfffff7dffff7dfff7fdffffff75dffff7ff7dffdfffffffff7fffdff7fffffdf7ffffd77ff5ff7dffffff7fdf7f7dfffdffffdffdff7f7ff7ff7fff5ff7d7ffffdfdff7f7fdfffffd7ffffffddffffddffff7ffdf7ff7fff7ff7ffdd77d7dfffffffffff7fffdfdffff7ff7fd7df7d
def rk40:ℕ:=0x14f0a4051427e13c09a84c825c127091047023011208604141fa0f807903b01ce0e106c03501a40cd063830417a0b605a02bc1580a8051027812c09304682140fe07a03a01c40d806803181740b4057029013809204301f80f006802e014808803a0190098028010000
set_option maxHeartbeats 0 in
theorem mask_40:zBM shotPs 163840 4096=m40:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_40:zTR ((2^4096-1)^^^(m40|||0)) rk40=true:=by decide +kernel
def m41:ℕ:=0x77dffdfdfffffffffffff7fdfdf7dffffffdfddfdf7ff7fffff77ff7f77dfffffff5dfffffdfff7df7fdffff7d7ff7dffddfdffdffffffff7ff7ff7dffd7fdffdffffff7fdfdd7fffdff7ff7fffff5ffff7fffffffffdffdffdffff7dfffff7f7fd7fffdfffffff7fffff7fd75fffffff7ffffff7ff7ff5fffffdd77ffdf7fff7ffffffff7ffddffffff7dfffff7ff7dfdfffdf7f7dff7ffddfdfffffddf7d7fdfdfffffff77dffdffffdfffff7dfdf7fffdf7fffff7ffffdf7ff5ffffffdf7dfff7fdffffff7dffffffdffffddf7ff5f7fd77dfff7ffffff7dfff7ff77ffdf77f77ffdf7fdfdff7ff7fffffdffff7ff7fd7fffdffff7dff7fffdfdffff7ff77ffffffdf7f7ddfff7ddffff5fffffff7fff7df7f7dffffffdf7dfdfffd7fffdfffffdfffd7fdfff7ddfdff7df7ffff7fff7f7fff7ffdfffff7f7ffffdfddf7ff7ffdfffffff7fffdff7fffffddfdffff77ff7d7df7fffff7fffff7fdf5fffff5ffff7fffddffff7f7ffffdffff7ffddfff7fd77ffdfffffff7fd77ff7ffdffffffff7dfffffdffd7df7fffdf7ff7fffffffffff7ffffdffdfdffff7df7ff7dfffdffffddfffffff7ff5ffdfffd7fffffffff7fffdfdf77fffff7f7fdffff7df5fffdfffffdffff7ffffffffdf7fff7f7ffffffdffddfdf7fdf7ffff7fff7ffddffffffffff7f7fff7fffdffffdf7ff77fffff7dfdf7fdffffff7fff7fffdffff
def rk41:ℕ:=0x1500a5851828013a09a04b425212208e045c22811008584182020fb07b83c81d80e406f03641ac0cf065831417e0b805802b414e0a104e025812208a04281f80f407403801b00c805e02d01540a004a022810007a03701980b805202200f806c02c0100070020006000
set_option maxHeartbeats 0 in
theorem mask_41:zBM shotPs 167936 4096=m41:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_41:zTR ((2^4096-1)^^^(m41|||0)) rk41=true:=by decide +kernel
def m42:ℕ:=0xf7fffffffd7dffff7fd77dffff5dfffffd7ff7fff5ffdff5ffff7fdffdf7fffdfff7dff7dfdffff7ffffff5fffff5dffffff77ffdff7f77ffdff7ffdfffd7fdffffdffffffdfffffff7ffff77ffff7dffdffff7fdf7ffdfffff7f7fd7ffffffdffdfffdf7fffdf7ff7ffdff7dfffffffdffff7ffffffffffffffffdffdffffff7ffffd7fd7dfffff7fffffdff7ff5fffffff7fff7ff5ffdff7dfdfffdffff7f7ffffdfdfffff7fffffdf75ffdffdfffdffff7fffff7dfff7ddffdf7ffddfff7fff7ff5ffffffffdf7ffffffff77dffd7fdfff7ff7fffdf7fffdfffff7ffff7fdf5ffff7ff7fdfdffff75fffdffffdfffffdffffffdffdfdf7dfffdffffdff7ff5f77dffd7ffffff5ff7ffdffddfdffffffffdff7dfdffdf7fffff7dff7ff7ff7f7ff7fffff75dfffffff5ffdfffdf7f7ff77ff5ff7f77fffdffdffff7fffffdffdffdf77f7ffffffddf7f7fdffffffffff5fffffffffffffffff5ff7ffffffffdffdd7fffdf77ffdfffffff7fd7fff5f7dffffffdfddfffffffff7ff7dfffff7dfff7fff5fffff7df7dfddffffffffdffffffffffff7df77f7ddffffdfffff7dfff7ffffff7f7fdffffddfdfffff7dfdff7dfdf7fdfff7ff77dfdf7fdffdfdffdfffff5ff7fffdfffffffffffd7df75ff7ff7fffffdfffdf7f7ff7fdfdf7fdfff77ffff7fff7ffff75dfff7fffdff5ffddf7ffff7ffffffddfff7fdffffdffff
def rk42:ℕ:=0x14d0a4850427213409704a424611d08d845822210c083840c2020ff07c83d01de0e9073037c1b60d4068032818a0c105d82d81640ad052027c132094047022010207d03c01cc0e206e03301840b8058029013409204301f80e406602b01300800380150088024008000
set_option maxHeartbeats 0 in
theorem mask_42:zBM shotPs 172032 4096=m42:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_42:zTR ((2^4096-1)^^^(m42|||0)) rk42=true:=by decide +kernel
def m43:ℕ:=0xdff7ffffffd7fffdfffffdfffffffffdffffdd7fffdff7ffff7fff7d7fdfdffdffdd77f7fff7dfdf75fffffffffffdfffdf7d7df7dfffff7ffffffdf7dffff5fffffdd7fff7ff5f7fffdff7ffff7fd7fd7dff7ffdfffdf7f7ffffdfff77f7fdfdffddfdffff77ffdff5ffdffdf7fffff7ddfffffff7dffdfdffff7fdffffddf7ffffffdf7dffff7fffff7f77f7fdf7fffffdf7fdfddfdffffffff7ffdfffff7ff7d7fdffd77dfdffddfff7dfffff7ff5df7f7dffdfffffddfffffffffffffdd7fdfffffffff77ff7dfddf5dffffff77d7ffffdf7fffdffdffd7dffdfffff7d7ffffdfff7ddfffffffdff5fffdf7ffff7dffdffffffd7fd7fff7f7fff7ffff77ffdffff7fdfff7fdfff7fd7ffffd7ffffff5fffdffffdfffff7ff7ffddf7ffdffddf7ffdd77fffffffffd7fff7ff7ffdf77fffff5ffff77fffffffffff7ff5fffffff7fffff7ffffdffdffffffffdfff7dfffff7fffdf7dfdf7fffffffd77dffdffffff77fffffff7fdfff77fffdffff7ffdffdffff7fff7df5ffffffffdf7ffffffff77ffddfdff7fffffffffff7fffff7d77fffdf7dffffff7fffdf75ffff77ff7ffffffdfdfffffff7fd7fdf5ff5fffffdf7dffffffd7ff7ffffdffffff7fdffdffff5ff5f7fffdfffdf5ffdf7fdffd77dfdfffff7d7ffffff7ff5dffdffdf7ffdffddf7ffdd7ddfff77ffffffffdffff7dff7dfdf7dff7ff7fffd7dfffffd
def rk43:ℕ:=0x1620ae856c2ac14f0a3850c27613609784a824611d08b044421610508083ec1ea0f207483881b60d806a032c18c0bf05d82d415e0aa0528280138096047822810808103f01ec0ea06f036019c0c405e02c015c0a004902300f807203501780a004001a008803400c000
set_option maxHeartbeats 0 in
theorem mask_43:zBM shotPs 176128 4096=m43:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_43:zTR ((2^4096-1)^^^(m43|||0)) rk43=true:=by decide +kernel
def m44:ℕ:=0xffdffff7ff7d7ff7fffdff7ffff7ff7fd7dfffffddffffdfffdf7fffff7dfdfffdfff77f7fffdf77fffff7d7ff7fdf7fffff5ff7fffffddf7fffffffffdf7ffdffdffffffff5fffffffffffdd7fdf7f7ffffdfffffdffffff7fffdf7ddf5ffffffffff77ff5f75ff7f7dffdff7ff5fffffffffdfdf7ddffdffdf7ffdff5ff7d7fdf7ffff77ff7ffffffffff7ff7fffff7fff7fffffff7ffffff5fffff7f7ff7ddfff7fffff7fffdffdffddffffdd7dfffff7df7ffff7fdf7ff7fffdfdff7ffdff7dffffff7fffffffd7fdfff7dfffff5dffd7ff7fdfff77df7f7fffdffdffdffff7fdf7ffdfffd77ffdff7ff7f7dffffffd7fffffffdffd7dfffffdffdffff7fffdffff77dfffffdfdfffff5ff7f7fffdff5f7ff77d7fdfffffff5ff7dffd7fff5ffdfffdfff7fdfff7ff77f7dff7ff5fffd7fffffffdfffffdfffffd7fdfff75f7ff7fdfddf7fffdfffffd7ffffff7ffff7fd77fffffffffffddffdfff7fdffd7fffffffff5ffff7fffdffdff5ff7fffffdffffffffffffff5dfff7ddffffdff7fffff7d7fd7dff7fffffdfffdffff7ffffffff7dffff5fffff7f7ff7fff5ffffffffff7fdffffffffff7fffff7ff7fffff7ffffffff7ff5dfff7dfffff5ffff7ffffffdfffff7ff7ffff7fffdf7dfffffffffffdf7fff7d7dfffff7f7df7fffdff7fffffdffff7dfffff7ff7f7fdfff7fdf7ffdf77fffd7dffff77ff7d7dff
def rk44:ℕ:=0x14d0a3850c27a13809884ac24c12208f846422e11008484081f80f407783b41d40e407003641a60ce06583101780b705802ac14c0a204e826011e08904181ec0f0073035819c0c605e02d01500a604c022810407a03801b00cc06202a013808803e01800a003c010000
set_option maxHeartbeats 0 in
theorem mask_44:zBM shotPs 180224 4096=m44:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_44:zTR ((2^4096-1)^^^(m44|||0)) rk44=true:=by decide +kernel
def m45:ℕ:=0xff7dffdffffdff7f7fffdff7df7f77f7fdfdffdffdffffffffffffdfdff7f7ff7ff77dfffffff7ffffffffffffffffffdfddf7fffff7ffdff7ff7ffff77dffd7fdfff7df7fdffff7ffff7ffffffdf7fffff7ff7ffffffdff7ff7ff7fffdfdff7ff5d7fffffffdfffffdfff7ff7fff7fffdf7ffffffdf5f7ffffdfdff7dfdfffdf7f7df7dffdff5ffffffff7fffffddffffffffdfff75f7fffddfddf7f7ffffd7dd77ff7ffff7fdfdd7fffdf7fff7fffdf7ffffffffff7ff7ffffffdffffffdf7df5ff7fffdffffffffff7dffffdff5dfff7fdf7fffd7dffdff7f7fffdd7fffdff7fffdfff75ffdffff7ffffffffffffffffd7fdffff7ffdffff7ffffdf7ff5ffffffff7fffffdf7fd7fff7ff7ff7df7f7fd7fff7ffff77fffff5dfdfffffff7df77dffffff7ffffdfddfff77df7ffdf7fff7ff5f77fffff7dfff7ddffffddffffdfffd7fd7dfffdfdfffff7ffdd7fdfff7ff77f7dff5dffffff7fdffffdfffff7dfffffd7fdf7f77d77f7ffffff7f7dff7fffffdffdffffffdfffffff5f77fffffff77ffdf77f7fffff7fffff7fdffdfffffffdf7dff7dfddffdf7f7fffff7fdffdf5f7df7fffff7dfffff5dfffffd7fdfdffffffffdff5fffff7ffff7fff7df5f7ffffffffffdfffffdffffdf7dff7f7fdf7fffdffff5fffd77fffd7ffffffdf77f7dfffffff7df7ffffd7fdfff7fff7dfffffdfdfffffffffdffff7ffddffd
def rk45:ℕ:=0x1560a8852428a14109e04f026c12f094849824611d08c045021c10808003f41f00f007403881be0dc06b83441940c405f02f41700b305802a414609d04c024011408403e81dc0de06c03201740b4055027812c08a03f01c00c805a0290128080034014007002400a000
set_option maxHeartbeats 0 in
theorem mask_45:zBM shotPs 184320 4096=m45:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_45:zTR ((2^4096-1)^^^(m45|||0)) rk45=true:=by decide +kernel
def m46:ℕ:=0xfff5ffffffff5fffffff7fffff7fff7f7ddffffff75ffff75ff7ffffffff7f77f7ff7ddffffffffd77ffdffdffdfffdffdfdff7df7ffffffffdf77dfdfffdf7f7ffffdfdfffdfffffdffff7f77ffffffffdfffffdd77fffff5ff7f7fdfffffd7ffffffdff7f7ddffdf5ffdfffffff7dfffff7ffff7fff5ff7ffdd7ff7fd7fdf7fffdf7d7dd7dffffffdffffffffffffffdffd7fffffffff5fffdfffffff5ffdf77ffffffffdfffdffdffff5dfff77ffff7fdffff7ffdff7f7df7dfffffdffff7fffffffffffffdfddfdff5ffff7ffffff7dfdf7ff77ffdf77ffdf77dffffffffdf5ff7ffffffd7fdfdff7dffffdf7fff7f75dfffffff7dfdf7fff7ffffffff7ffffffffffffffdf7ff77fffd7fdffff7f7fdfdffddfff7ff7fdffdf7ffffffff7fffffdfffff7ff7fffdfdfffffddfffffff7ff7ffff77ffffffdfdf7dff7dffd7fffdfffdffdfff7ddffff7d7ffffff7dffff5fffffff7fdfff7fdffffdffddf7ffff7fdfdff7fffff5dfff7dff7fffff7ff7fffdf7dfdfffd7ff7df77fffff5dffdfff7dff5ffdfffdfdd7fdffffff77ffffffff7ffdd7ff7fdf7fffff7ff7fffdffff5ff7ff7ffffffffffffff7dffff5fffff5f7ff7fff7fffffddffd7df7fff7ffff7ffffdf5dfff7fd77fffffdff7ff7ff7ffdfffffdff7f77dfdf7ddfffffdffffdffdffdf7fffff7fff7ffffffdf7f7ffffff7f7fdfff7fff7df7ffd
def rk46:ℕ:=0x1510a6852828613d09c04c825a1260910478232112086841c2060fa07903c41d80e807203781b20d306883301880bf05c02cc1560a80530280134096049023811408403f81e40e806e034818c0ba057027012408603e01c80dc06202b013807c036012007002c00c000
set_option maxHeartbeats 0 in
theorem mask_46:zBM shotPs 188416 4096=m46:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_46:zTR ((2^4096-1)^^^(m46|||0)) rk46=true:=by decide +kernel
def m47:ℕ:=0xffdfff77fffdffdf5ffff77fffd7ffffdffff7dfff7fdffffffffff7f7fffffffffdf7fffff77ff7ff5f7fffff7ffffffffffdfdf7ddf5ff7ffff7ffffdf7fffff7dfdfffff7f77dfffffff7df7ffdd77ffffffff5ff7df7ffdf77ffdf7ffffffffffdfdffff77dffffdff7f75d7ffffdffdf7ffdffff7ffffffffffffff7dffdfffffffffd7ff7fff7ffddfff7fdffdfff7fff7ffdf7dffdfffffff7dff5ffdff7f7ffffffddf7ff7dffdffdffffff7ddfffffff5dffffdf77dffff7ffdffdf7fffdd77ffdf7fffffffdfddfff7ffffffdfffdf7ff7f7ffffd75fffff7ff7f7ddfffffffff77fffdffffdf7ddf7ffff75ff7ff7df7ffffffffdffff7fdffdffffff7fff7dfff7fffff77f7ffffff7ff7fffdffffffffdf7fffdfffffff7ffdfffffffffd77fffff7ffffffff7dffff7ff7fffdfdfffff7dffdfdf77ff5ffdfffffff7fdfff7fdfff7ffffdf7f75fffffffffff7f7dd7fd7ff7dffffffd7ff7ddffff7f7df7fdfff77ffff7fffff7fff7ffdfffffff7ff75dffffddfff7fdfdffffffdf7ffdfffffdf7ff77dfdff7ffffffdf7d7df7fdffffdff7fffffdffff7ffffdfff77fffffffffdffdf5ffff7fdf7f7dfffffffffdffffdfffdf7f7ff7fffddf7ff7ff5f7fdffdffff7f7dffffffd77dffff7df7ffdfffdf7ff7f7fdfff7fdfdf7dfffffffffdffffdff7ffffffdf5ffdd7fdfff75ff7ffddf7f7fdffff
def rk47:ℕ:=0x14f0a5051027e13d09c04d025a129091047022c11108604142000fe07d03d01de0e9072037c1b20d306603201860bc05c02c81560a7051827c13609804a824411808504081ec0e806e03401900bc05802a813808e04302000e806c031014809403a018009804000c000
set_option maxHeartbeats 0 in
theorem mask_47:zBM shotPs 192512 4096=m47:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_47:zTR ((2^4096-1)^^^(m47|||0)) rk47=true:=by decide +kernel
def m48:ℕ:=0xf7fdffff7ffdffff7ffffffdffdf77f7ddfffffffffffffdfffffff7fff7dffff7dfffffff7dffff5ff7f7df7fdffdf7fffffddffffdfffdffffdf77fffffdff7f7df7ff7dfffff7ffdfffffff7fffff7ffffdfddf7dfdf77fffffff7dffffffd7fdffdffffdffddffffdfffff7ff7d77f7fff7dfffffd7fd7fdfdfffffdff7f7ddffdffffdfffdffff5ffff7fff7f7ffffffff7ffffd7fd77fffffddf7fffdffdf7f77ffff7dfffdfff7dfffdfdfffffdfffff7dfff7ffffffff77ffdffdffffffd7fffffffffdf7ffffdfffffffdff5dffdfffffdffffdf77f7dff5dfdffffffd7fffffffff7f7fd7dd77df7fffffffffdfdffffffdfff7fffdffdfffdfff7ff7ddfff7fdfff7ddffff7fffdffffddffffff7ff7ff7fdf5fffff5ff7ffddffdf7ffdffffffd7fdfff7fdffdffffddffff5f7fdffff5fffffddfff7dffffffff7ff7fffdffdf7f7fdffffff77ff7ffddffffffffff5f75ff7ffdf7dffdfffd77fffffffffffdf7fffff77fffff7df7f7dffdffffffd7ff7fdf7dffffff77dffffdffdff5fffffdd7fff7ff7fffdfff7ffffff7fffffdffdffff77ffffffdf5ff5ff7ff7d7ffffff7ff5dfff7ddfddfff7fdffdfff77fffffffffd7ff7fdfff7dfffdffdf7dfff77fffffdff7ffdf7fd7ffffffdffffffff7f7ff7dfffff7d7fffdfffdf7ffdffff7ffffff5ffff7ff7ff7fdfdff7ff7dffff5dfff7ffffffdf
def rk48:ℕ:=0x14e0a5051028213e09d04c425a129091048023011508704242060fd07b83c81dc0e807103741b20d5069033c1920c105e82d41640ad053028413a096048022c10a08103d81d80e006903301840b6055027812808e04201e00cc05c0290110074036014008002c00a000
set_option maxHeartbeats 0 in
theorem mask_48:zBM shotPs 196608 4096=m48:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_48:zTR ((2^4096-1)^^^(m48|||0)) rk48=true:=by decide +kernel
def m49:ℕ:=0xdd7fdfffffff5fffdfff7ff7ffffff7ff7fffffdffff7fdffd7ff77ffff7dffffffffddf5fffff7dffffdffff75f77ffffffdffffdf77d7dfffff5ff7f7fd7fffffffffff7fffdffffffffffffffdff5ff7f7ddffffff7dffffffff7f7ff7fffff77df7f7fdffdf5fffdf7fffffdff5ffdfffffddffdfff7ffffdffd7fffdfffd77dfffffffffffdffffffffffdf75dffdfff7fdffffff7ff7fdf7ffdffff7ffffffffffffffffd7fdffff5ff5fffffdf75ffff7fd7fd7fff5df5fffdfff7ffffffdfffdf7dfdd7fffff7fdfffffffdfffffdffffffffffffffdf7ff7fff7df7ff7ff7dfdf7fffdfffd7fdfff7fffdff5ffff7fffdffff7dffff7ffffdffffdd77ffddffdfffffdfff7ff7dfffff5ff7dfdfffff7ffdff7fffdffffdff7fffffdffdff7ffffffdfffffffdf7fdf7dffffddfff77ff7fffdffff5ffdffffffff7ff7ff7fffdfff77ffffffffffffd7dffdff7ff7ffff75ffdffff7fdffffddffff7dffdfdf7fdfff77f77ffddfdffffffff7ffdd75ffdffdf77dffd7fdfff7ff7ffffdfdffff7fdf7dfdfffffdf7ff7ff7fdfddffffdff7ffffffdf7ff5d7fffdfffff5ffdfffffdff5ffdfffffff7ffffdfdfffff7ffff7dfffffff77ffdfffff5f7fdffffff77ff7ff7fffd7ff7dffffffdfffffdffdf7ffff77fffd77ff7fffffffffd7fffdf77f7fdffd7dffff7ffffffff7fdfdff7f7fffffffff7f7fdff
def rk49:ℕ:=0x1490a184fc27613509784a424411c08d045c22210e08284001f60f707903b41d20e407103701a80cd063030c1840bc05b02c41560a7050826c12c093047822810808003d81e00e206d03301800b0050025811808003901a80c405802901180740320130070020006000
set_option maxHeartbeats 0 in
theorem mask_49:zBM shotPs 200704 4096=m49:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_49:zTR ((2^4096-1)^^^(m49|||0)) rk49=true:=by decide +kernel
def m50:ℕ:=0xf5ffdffffffff7dfffffff7f7ff7ffffff7ffff7fdfdfffff5ff7ffdf7fdffffff77fffdffff5ffdfffffdfffffdff7d7fd7ddffffdf75fffdfdfffffdfffd77f7ff7ffffffddfff7fdffff7f75fffdfdfffff7f7ddf7fffdffffffffff7d7fdfdff7ff7fffffdf7fdfdffdffffffdf5dfffffd77ffdf7dff7f7ffffffffffdfdfffff7ffdffdff7ff5ffffffdf7ffff7ffffd7fdfffffff7d7fdfdff7ffdff7fffffddffffdf7ff77dffff5df5ffdf7fd7fdf7dfff7fdfffffdfdfffffdf77fffff5ff5fffff7dfdf7fffdffdfffd7ff7ffffff5f77fffdfffffff7ff7dfdffffffff7dffdffffddfdffddffffdfffffffffd7ff7dff7df5ffdff7f7ffffffffffff7d7df77ffff77ffffffdffffffffffff7fffffffffff7fd7ff77ffff7ddffffffffff7f7fff7f7fffdffdf7dff7dfff7ffffff7d77f7fff7ffdffff77dfffffffff77f7fd7dff7ff5ffddffdffdf7df7f75fffffdfffffff7fffffffff5dfdffff77f7df7dffdfffd7fdfff77df5ffdfffffdfffffff77fffffff7fdfff7dffffffff7ffff77ffffffffdffff7fffffffff5df7fffdf7f7ff77ffdfffffff7ddffdfdff7ff7ffdf77dfff7fdffdfdf75dffff5f7fffffffdffff7ff7f7ff7fdfffffff7ffdfffdfff7fd7fdfff7fff7ffdf7fdfddffff7f7dfffdffdf7ffff7fd7ff7ffffffff77dffffff7fff7f7ddffffff7fff7ff5ffffffffdffff7
def rk50:ℕ:=0x1570a9053c29614509f84ec26412c0940484236116088842c20810107e03e01e80ec07403781ae0d206603181800bc05c02cc15a0a8051027c13c09604a023410e08103d81d00da06a031016c0ae053027813008e04201d80d005802801200780300120070024008000
set_option maxHeartbeats 0 in
theorem mask_50:zBM shotPs 204800 4096=m50:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_50:zTR ((2^4096-1)^^^(m50|||0)) rk50=true:=by decide +kernel
def m51:ℕ:=0xf7dffdfffffffffff7dfdf7dfffdfdd7fff7f7dff7fffffdff7ffdffffffffffffffffffdffff7df5ffff7fffdf7fffffffdf7f7dffddffffffffffff7dfffff7ff7dfdf7fdfff77f7ffffff7ffdfffdfffffffffffffddffdfffffffff77ff7fffd77ffff7fff7dffffdff7f7dffff7fffdfffffdffff7fdfffffffdffff7fdffffdf7fd77ffffffff5ff5df7f7fffffffffdf7fdffdfddfffffff7dfff77ff7fffd7fdffff5dfff77ffff7ffffdfff7fd7ff7fff7ffffffff7d7dfffffdffdfffdfdf7fffff7ffffffddffffdff7dfff7dfffdf7f7ff7fffff7dff5ff5dfff7df7fdfffffd7ffffdfffffffddffffdf75ff5ff7fffffff7fffffffff7dffff7ffdf7fd77dfffffffdffddfff7ff77ff5f7ffffffdffdfffff7f7ff7ddfffffffff7ff7fff7ff7ff7fffd7fffffffffdfffffdf77fffff7f77dfff7dfffffdfffdfff75ff7ffffffd7ff7fffff75ffff7fff7dfff7dff7dfddffffdfffd77ffddffdfff77f77ffddfddffffff7fffdfffdf7ff7f7fffff77df7ff7dfff7fd7fdfffffff7fffffddf7ffdfffd7ddfdffdffff77fffff7fffff5ff7dfff7fffdff7ff7f7fff5fffffdfffd7fd77ffdf7fdfff7ffffdffffdf7ff7fdfdff7ffffffdfdffdff7ff5df7ffdf7fdf7ff7ffffffd77dfdfffdf7dfdff5ffdff7dfff7ff7fffff7fffffffdffff7f7fffff7fdfdfffffdd7ffffff5ffffffd77ffff7ff
def rk51:ℕ:=0x14f0a6050c27c13c09c84d025c12c092048023c11a08a043c21810808183f01ec0f2075839c1c40dc06c034c19a0c606002f016c0b3056029814209c04c025412008a04281fc0f007203501940c005802a013409204301f00d806402d01280800300110070028008000
set_option maxHeartbeats 0 in
theorem mask_51:zBM shotPs 208896 4096=m51:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_51:zTR ((2^4096-1)^^^(m51|||0)) rk51=true:=by decide +kernel
def m52:ℕ:=0xfdffdffdfffffdf7fffff5ff7fffdf7ffff7ffffff5f7fd7ffffdffff7f7fdffdffffff7ff77d7fffddf7f7ff7ff7fff7fffff7fffdfdd7dfffffdff7ffffffdf5fffd7ffffff7ffdfffdffdfffffff7ffff7fdffffddffff7d7fffff7fffdff5ffffffdffffff77fffffdfffdf7fffffff7dfffdfdfffdf7f7df77ff7ffff7fdfffffdfff7fffffffff5fffff7dfff7ff7dffdff7dfffffff7df7f7fdf7fffffddffffff77ffdfffdfff7ffffffdd7dfffff7dffffffffdfffffff7ffdff7fffffff7fdfff77dfff7ff7fd7ff77fffffdffff7ddfdfffff7d7ffffdffdfdffdffff7dffdffdff7fffffffffdf7f77fffdfdff5ffff7ffffffff7fdfff7ff7fffffffffffffdf7ffff7fffff77fffffdfffff7f7fff7ffddffff7ffdf77fffd77ff7f77fffdfddf7fffffff7fffdf77df7ff7f7fffff77ffdffffffd7fffdff7ff5ff7f7fff5ffdf7df7ff7dffffffff7f7fdfdff7ff7fffffffffdffdfff7fffff7fff7dffff7d7ffffdffdfff7fff7dfddfffffffff77fffdf7ff7f7fd7fdffd77ffdffddffffdd77ffdff7fffdfff7dfffff7ff7ffdf7dfffff7f7fffffffff7ffdff7dfdfffffffffffff7fdfddfff7fd7ff7fdfffffffddfff7dff7fffffff7fdfff7dffdffffffffff7fdf7f7ffffd7fdffdfdff7ff7fffd7dffff7fdf7fffdf7dfdf7fdffdfdfffffdff7d7ff7ffffdf7ff7ff7fffff7ffdf77ffff7f
def rk52:ℕ:=0x1450a004ec26a131095849423c11b08b044821c10908204041f80f507903b41d00e206e835c1a80d106603181820ba05a82c41580a8053028813a097047822810a08003c81d00dc06b03281840b8055027012008403f01d00d806202c013808c03a017008002800a000
set_option maxHeartbeats 0 in
theorem mask_52:zBM shotPs 212992 4096=m52:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_52:zTR ((2^4096-1)^^^(m52|||0)) rk52=true:=by decide +kernel
def m53:ℕ:=0xffd7ff7fffffffffffffdfdf77df5ff7ff7fffffdfffffffffffdffffffff7d7ff7ff75dfdff5dffd7fffdfffffff77ffddf7ff7ffdff7fffffdffdff7ff7dfdf77fffffffffffdfffffdff7dfff7dff7dfdfffd7fffffffff5fffff7fffffdff7f77f7fffddfddf7fffdf7ffff7dff7ff7ffffffff7fffffdffffffdffdfdf7ff77dffff7ffffffffffffff7dffffffffd7ddffffff75f7ff7dff5df7ffdf7ffffdfdff7ffff77f7fdf7ffdff5ff7ffff75dfdffff77dfff7fffdf75ffffffd7fffdff7df7f7ff7fdfffffff7ffddf7dfff7ff7fffff77ff7ffddfffffd7fffdffdf7fdfdfffffffffd7fdfdffddffffff7ffffff7dfffffff7fffdffffff7fdfff7fff7df7f7ff7ff7dffdff7ff5fffdfdd7fff5f7fff7dffff7ffffffff7ffdfffdfdf77dfff7fdffdfff7ffffdffdffdfff75f7ffffffddffffdf7fdffd77ff7ff7f7ff7ffffff5ffff77dfddfffffff7fffd7df7fdfff75fffdffdfdff7f7dfffffffffffffffff7f7ffffffdfffdf7ffdfffff7ffff7ffffdf7df7ffdf77ffff75dfdfffff7fffffdffff7ffffd7fdfffffffddfffffd7dffffffffff7fdffffdf7ffffffdffdff7fffff7f7df7fdffffdf77dfff7dffff7fffff7fffffffff5dffd7fffffffff5ffff7fdffffff7dffff7fdfdff5ffdff7fffd75ff7ff5dfff7dd7ffffffff7fffdffdffdf77ff7d7ffffffdf7dffffffffddf7fffff
def rk53:ℕ:=0x1530a8052028c14209c84d025c1280928480236117087842420e10207f03f01e80ec07383801b00d206583181820bc05b82c415c0ab052827812c093046022010407b03b01bc0d206203001740b2053026012408804001e00dc06002d014009003a0160078024006000
set_option maxHeartbeats 0 in
theorem mask_53:zBM shotPs 217088 4096=m53:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_53:zTR ((2^4096-1)^^^(m53|||0)) rk53=true:=by decide +kernel
def m54:ℕ:=0xffff7dfffdfff75dffffffffffff75dfdf7fdfff7fdffffdff5ff7dfffffdfff7ffffffdfffdfdffff77fffdfdff5ffdf7fdffdf7fffffff7fffdfffdffffff7ff7fff7dfdffdf7ff7fff7dfdffffffffddffdf7f7ff7ff7fdf7ffffffff7ffdffdff7fffdf7dffdf7ffdf7ffffdfffffffff77f7fffff7fdfdf77f7fffff7dff7ff7dffdffdfddffffdf7fffddffff5fffdffdfffffff5ffdff7dfdf7fff7ff7ffffffdf7fffff7fffd7fff7ffffffffffffdf5df5f7fffffffffdfffff5df7ffffffff7ffdfffd7ff7ffffffddffdfffffffdffdffffffd77ffdfffff7ffdffdffdf7ffffd7fdf7ffff7ffffdfff7dfffff5f7ff7dff7ff7f7ddfff7df75ffdff5f77fffffffffffff7fffddffffff77ff7fffff5ff5ffdffff7fd7fff7ff5ff7ffdf7dff7ff7dfffffff7dfff7dfffd7fff7fffff7d77f7dffffffffff7fffdf7ffffff7ffff7ff77fffff7dffdfff7ffffffddffffdf7fff7ff7dfffffffdfffffdffff7fff7ffdff7ff7dffd7fdfdf7df7fffddffffdfffff7fffffffffff5dfffffff5ff5ffdff7ffdd7fffffffdf7f7fff5ffdf7ff77f7fd7ffffffdd7fdfffffffdffff7fffdfffffdffff77ffdf7fdfffffdffffff7fdfdf75df7ffffffdf7ff5dfffffff5ffff7fff7dfff7fffdff5ffffffdffdfdffdf7fdfdf7fffffffd7fd7dffffffffffffffff7fdf7f7ffffdffffdff7ff7df7f7fdf5dfff
def rk54:ℕ:=0x14e0a3850c27a13809a04b425212508f846c22811008504182040fb07a03b81d40e407003741ac0d1067032418e0c105d82d81600a7051027c13009104502180fe07c03c01cc0de06b03381800b4058028813008a03e01d00d806402a01280800360140078034010000
set_option maxHeartbeats 0 in
theorem mask_54:zBM shotPs 221184 4096=m54:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_54:zTR ((2^4096-1)^^^(m54|||0)) rk54=true:=by decide +kernel
def m55:ℕ:=0xdfffff7f7ffffdffdffffff7fff7dfdd7fdfff7ddfff7fdfdff7ffddfff7df77ffffffdffdffffffffffdff7fffff7ffdf7ffffd7dfffffdf7fd7fdfff75ffdff7df7dffdfffffff5dffffdfffdf7ffdd7fffdf7ffffffdfffffff7fdffff5f7fdfdf7ddffff7ffff7fff5df5fffffff7fdfddf7f7fff7d7fdffffff7fffff7dffddf7ffff77d7fffdfffffdf7fffdff7ff7f75fffdffffffffff7f77ffdff7dffffdfffdffdffffff7fdffffddffdffffff77ffffffffffffdffffddffffdfffff7ffffffdfdfffffffffff7ffdff7ff7f7dfffff7f7fd7ffffd7fff5f7ddffdffd7dfffffdd7ff7fffddfdfffd77f7dfffff7ff7ff7f7df7fdf7f7ffffffffffffff77fffdfff7fdf7fffd7ff7ff7fff5ffdff7f7df7fff7fffd7fffddfdffffffdffffff7fff7ffff7fffffffffff7dfffffdf75fffffff7ffffff7ffff75dfff7fdf7dfdfffdffdffffffffffdf7ffffdf7dfdf7df7fdffdfdfffffff7fffdd7fff7ffff7fffff77ffff7fd7fffdf7fffdffdfffd7ff7fdffffdfffffdf7fffff7fff7fffffdff7ffdfffd7fdf7ffdffffffdfddf7ffff77ff7fffff7ffffffff7ffdf7dffdf7dfffdffdf5ff7ff7ffffffdffff7ff7ffff7fdfdffdffffffd7fd7fff5fffdffdfffffdfdf7ff7fffffffdfdff7d7fdffff5ffdfffffffffd77ffdf77dfff7fffddffffff77ffffffffff7fd7fffdd75ffffffff7f7fd7f
def rk55:ℕ:=0x1500a6051827e13709a84c825812408f846022610e08404081f20f507703a81c80de06d83581a80d006683281860bc05a82b414e0a304f826412408c044822010407d03b01cc0d806803181740b0053028012808a04101e00d406202d0130084036018008003000c000
set_option maxHeartbeats 0 in
theorem mask_55:zBM shotPs 225280 4096=m55:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_55:zTR ((2^4096-1)^^^(m55|||0)) rk55=true:=by decide +kernel
def m56:ℕ:=0xffffffffdfff75ff7ffffffff7ffddf7dffd77fffffddfff7ff7fff7ff7f7fdffffdffff7fdffd7fff5fffffddfffffff7ff5fffffffffffdffffffff7fffff5fffffdffff7ff7dff7ffdf7fdfdf7fffff77f7fdfffffdfffffd7fdfffffff5ff7fffdffdf7ffff7fdffdfff7fdf7ffff77fffdffffff7fdfff7ff7ffffff5f7ff7dfffdf5ffff7fdfff77dfffffdffffff77ffffffffff7fffffffffdff7fffd7fff7fffdfffffdffdfdf7ff7fd7dfffff5ffffffffdf77ffffffff7dfff77ffff77fffdfdfffdf7ff7fffd7ff75ffdff7ffff7ffffffffffffff7fdfdfffffdfffdffff7ff7fffd77f7fdffff7f77f77ffddffffff7fdffd7fff5ffff7fd7ff7fdfffffff7ff7f7fd7fff7f7dffff7ddffdf5ffffffdffff7fffffdffffffdfffffffff7ffffd7ffffff7ff7ffdffdff7ff5fffd7ffffdfdff7fffd7ddfffffffff7fffdff5ffdfffdf7f7ff7ffffff7d77dffff7ffdff7fffffdff7ffff7fdf7ffffffff7ffdfffffff75ff7ff7fffffff7dfffff7f77ffddffff7ffffffffdd77ffdffddffd7ff7fff5f7ff7fdfdfffdffff7df7dfdff7ffdfffffffffdf7dfff7dff7dffdfddfff77ff7ffffffdfff7ffffd7fff5ffdff5ffffffff7dfffffffffffd7ddffff7dfff7fffddf5f77d7ff7ff7fdf7f77dffdffffffffff5f77ffdffdff5f7ffffdfdd7fffdff7ff7f7ff7fffdff7fffffdff7ffdf77dffff
def rk56:ℕ:=0x14a0a3050427613509804b0252125090846c22c111086041c2040fd07b83c81de0ed07403841b80d8069832c1920c606102e81680ad054828813809904b024811808604081f40ec07203701a40c806102c014409604802000ec06c0310168094038018008802800c000
set_option maxHeartbeats 0 in
theorem mask_56:zBM shotPs 229376 4096=m56:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_56:zTR ((2^4096-1)^^^(m56|||0)) rk56=true:=by decide +kernel
def m57:ℕ:=0xf7fff7ffffffffdfffff7ffff7fffffffffffffdfdfffff7dffdffff7ff7ff7dffdfff77df7ffdfffffdfffdfff7fffff7dff5df7f7dfffffffffff5fffd77ffdff7fffff7f7fffdff5ffffffff7ffffffdfdffdd7fd7fd7ffffffffffffdf7fffff77d7ffffdffdfdf7fdf7d7fffdfffff7dffdfff7fffdffffffffdff7ffdfffff7f7ff77fffff5f7fdffdffffdfffff7f7ff7ddfffffffff7ddf7fffffddf7fffffdfffffff7ff7fd7fffffffff7ffdff7ffdffff77ffff7fdfdf7fdfffffffddffffdffff7ff7fff7fffff7f7fffdff5ffdf7ffffdffffffffd7fffdd77fffffff77fffff7fffff7ffff7dff5fffffffffdfff7dff7ffdffff7dffddfff77dffffddf7ffffffff7d7fffffffffdffffffdffffdffdffffffd7fffdfffdfffffff5ff7ffff7ff7fffddf7ff7fffffffffdf7ff7f7ffffdffdf7f7ffffffdd77ffdff5ff7d7ff7fff7ffdff7ffdfffffdf7ff77ffdfffff5f77f7fdffdffffdf7fdf7dfdfffffff7fdfff7dfffffdfffdfff7fd7fff7fffff7d7fd7fff7ff7fffffdf75dffffff7fffffffffff7ffffdffff5ff7f75fffffdf7dff7ff7ffff7ffffdf7f7dd77dfff7dffdff7f7fdffff7ffdf7fff7fffff7ffdfffff7ffdff7ffdffffffd7fff5df7ffffffd7fffdff7ffdffffffffffffffdffff7ff77ffffffdffffdd77ffdf7ffffdffffddfdff7f7fffffffdf5fffffffffdffffdffdf
def rk57:ℕ:=0x13909b04d026212b0928488234115088043420810207e03d41e00ed074838c1bc0d806a83441980c706182fc1720b305802ac14e0a104e026012a091046822010807e03a81c40d806502f81680aa04e024811c08003b01900b005002400f006402e0130068020006000
set_option maxHeartbeats 0 in
theorem mask_57:zBM shotPs 233472 4096=m57:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_57:zTR ((2^4096-1)^^^(m57|||0)) rk57=true:=by decide +kernel
def m58:ℕ:=0x7ff7f77ffffffff5dfdfffff7d7fff7dffffdd7ffffdffffdf7fdffdffdfdffffffd7ffffff5ffff7ddf7dfdff7ff7ffff7fd7ddffffdfffff7fffff7dfdffffffdfff7fdfffffdfff7fd7dff5ffdff7ffdfffdfffffff7f7dff7ffffffdfff7dff5ffdff7dffdffdffff7ffdffffffdf7ffff77df7f7ff7dfffffdffff7fffdff7f7fff7f7fd7fff7ffff7fffffffdfdf7ff7ff7dffffffffddffdffffffffff7f7fffdd7dfffff7fffffff77ff7f75fffffffffffdf7dfffffddffff7ff7f7fffddfdffdfffdfff7fd75fffffdf77f7ffffdfff7dff7ffddffffffffdfff7dfffdf5f7ff7fffff77ffff77fffffdfffdf7fffd7ff7fdffff7ffffffdfdff7ff7ffdff7f7ff7fdfff77f77dffdffffdffffffdffffdff5f7dffffffd77fffffdff7ffddfffffffdff7ffdff7ff7f7dd7ffffffdfffff7f77ffff7fdffff7fffffff7dffdfffdffffff77dffffff7fffff7fffdf77fffd7ffffdfff75ffff7dffddfdffffffdffdfdfffff7ff7fffd77ffdf7ff7fdfdfffdfdff7ff7ffffffff7fffdffffff7fff5ff7ffff7fffddf7f7ff7ff7fff7dffffdfffffddf5fffff7f7fdfdf7fff7fffff7dfff7fdfdf7fdf7dffffdff7f75f7fdfffffffdf77dffd7fffffffff5f7ff7fdfddffffdd77f7ffffffdffff7fdffff7dffff5f7ffffffdfffffff7fdfff77ffdffddffffff7dff5f7fdffffffffff7ff7ff7fffffdff7
def rk58:ℕ:=0x1510a5851028013a09b04b8250124090046022a11008484141fc0fa07a03c41d80e907183701b20d4067831c1840bd05c02cc15a0a90518270130093047021c10607f03d81dc0e206b03301800b4057029013409004201e80d805c028011806c030013007002400a000
set_option maxHeartbeats 0 in
theorem mask_58:zBM shotPs 237568 4096=m58:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_58:zTR ((2^4096-1)^^^(m58|||0)) rk58=true:=by decide +kernel
def m59:ℕ:=0x7df7dffff77f7ffffff5ff7fffdfff7fd7dffffffd77fffff5ffffffdf7d7dffdfffffdd7fffffffdffff5f77fffdf7ffffffffff7fffddffff7f7ff7fdfddf7fffffffffdffffff7dd7ffffdffff5fffff7ffff77ff7fffffff7ddf7fffffdfffffffffdfff77ffffffffddfdffddffd7fff5dfffffdffffff7dfffff7df7ffdffdff7f7ff77fffd7ffffff5dfff7fff7dfdf7fff7dfdf7fffdfffff7ffdffdff7f7df7ffffdf7ff7f77dffd7ff7fdf7ff7dffffdff5df7ffffffdfdf77fffff5ffff7ffffdffff5ff7dffdfdffdffff77ffffffffff7fdffdffdf7ffdfffdffffdfffff7ffdf7ffffdffff7f7df7ff7fdffffdff7ff7dffdffffffffffffffd75ffffffd7fffff77ff7f7fdfffffd77dfffffdfff7df7ddfffffff7f7ddfdfffffdd7fdffff5ff7fffff7fffff7fffffff7fdfffffffff77ffff7df7fffdf7dfffffff7ddfdffdfffd7fdfdff7ffddffffffffff7ffff7ff7fdffff7ffffffffff77ff7fffff7ffdf77ffffffffff7df7fdfdff7dffffff7fff5fffdfffffdfddffff7ff7f7ddfddfff7ff7fffffffff7fffdffd7fdffff7f77ff7ffdd7dfffff7dfff7dfffdf7ffdffffffdffffdfffffff7dffddfff7fff7fffffddfffffd7fdfff7fffdff7fffdfdff7ffdff5fffffffffffdfffdffd7dff7ff7ff7f7fd7ff77ffff7ddf7dfff7fffff7df77ffdff5ff7fffffff7ff7fff7ffff77f7ff7
def rk59:ℕ:=0x1500a4851027c13709984b0252122090846822c11108704242060fe07c03c81d40e607003601a00cc064030417a0b805a02bc1520a8051026c12808e044021410607c03b01bc0da06a03301880b8057028013008e03f01c80d806202e0140088040018008002800c000
set_option maxHeartbeats 0 in
theorem mask_59:zBM shotPs 241664 4096=m59:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_59:zTR ((2^4096-1)^^^(m59|||0)) rk59=true:=by decide +kernel
def m60:ℕ:=0xdffffdf7fff7ffdffff7fff7ffdffdff7dffff7fffffdf7ff7ff7fffffffff7ffddf7ffff7ffffd7dffddfff75ffffffff7ffdff5df7d7ffffdfff7dff7fffffdffdffdf7fffff7ffffffddffffddffdf7ff7ff7dfffffffff7fd77ffff77dfdff7ffff7ffffdffffdfffffff7dff7ffffffffffffffdf7fd77f7fd7dff7ff7ff7dfdfffdfdf77fffffddffdfff77ff7dffff7fffffdfffd7ff7dffdffddf7f7fdffffff7ddfffffdffffff7ddffdfff7dff7fffff7dffdffff7ffdf7ffffff7dfdff7d7fffff7fdfff7ff7ffffff5ffdff5ff7dffffddffff5ffff7fdffdf7f7df7fdfdffdfffff5d7fffffffdfff77fffffdffdffdff7dffffdf7fffdfffd7ff7fffdff5ff7ffff7fdffdf7ffdd7fffffffff5fffdffffdd75ff7ff7fffffdf7fff5ff7fffdfffffffff7ff7ff7dffdffdfffd7fdffdf7ffff75ffffffdfdfffff7ffff7fdfdffdf7ffffdfdff7fffffffffdffffffffff7ff7ffdd7ffffffff7fffff7dfffff7f7fffff7ddf5f77df7f7fdffffffffffff7dfffdf5f7fdf7dfddfffffff7f7fffdd7fffdf7ffffdffff5dfffffd77f7ffffdfdffdffff7ff77ff5ffdfffffddfffffff7ffffffff7ff7ffff7fdffdf7ffdff5ffffffdffdf7ffff77dffff7dfdf7fdf7ffdf7fff7fffd7fd7ffffdfffffdfffffdfffffffdf7ffffdf5dfff7ffffdfffffff5ff5fffdffff7ff5ffffffdfffffffdf7ff7ff
def rk60:ℕ:=0x1500a5851c28413f09c84cc256127091047423211108704282100ff07c03c81dc0e607103741ae0d306603201820bb05a82b81520a404f826012a08d04402100fa07803a01bc0dc06903281700b2051026011807e03b01a00c805a028010806c02c0130068020008000
set_option maxHeartbeats 0 in
theorem mask_60:zBM shotPs 245760 4096=m60:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_60:zTR ((2^4096-1)^^^(m60|||0)) rk60=true:=by decide +kernel
def m61:ℕ:=0x5ffdffff7fd7dfffff7f77ffdfffffff77f7fdffd7fdfdf7ff7fdfdfffdfff7ffffd7fffdff7ff5dffffdd7dffffffdf7ffdff7df7fffff7dfdffdffdfffff7f7df77dfffffff7dffd7dffdf7ffffdfff7fffffffdffffff77ffdfffffffffffffffff5dffffdfffffdf7ffffdffff7ffdffffffffdff7ffff77f7ffffdffdffff7d7ff7df7ddfdfffffffffd77dfffffffff7ff7dfffffdf77ffddffff7fffff7fffffdfffffdf77fffdf7fffff7fffdfdfffffdffffffdffff7dfdf7ff7ff7fdfdff7f7fffff7fffdffff77dffffddf7dfffffdffffdff7ffdfffdffdfddf7df7f77ffffffffdfffff7fffffffffdfdffddffdffff7ff5fffff7d7ffffdfff7ddf7f7fffddfff7fd7ffffdffff5ffffffdfffffdfffffff7dfffffdfff7fdfff7fff5ff5ffffffffff7dffff77df7f7dffdff7f7ddf7fffff7df5ffdfffffdf7ffffff7df7fffff7fffffdf77fffff5dfffffd7fd7fff5df7ff5f7ff7fdf7fffffdffff7ff7dff7f75f7fffdfffffff7fdfff7fd77ff5fffffff7ffffffdffff77ffdffddfdfffdf7f7df7fdfffffd7fd7ff7dffdf7fdf7dfdfffffff7fffff7ffffffff7fffffffff7fffffffffd7fdfffffffff7fdfdff7ffdf7fffffffffdffff7ffffffff7dfffff7ff7f7dfffffffffffff7ffffffdfffdf7fffff7ffdffff7fffdfffdf5f7df77ffdf7fffdfffd77ffff77ffff7ff7ffffffdff7f75
def rk61:ℕ:=0x1470a004f026612e0938488238117088042821010508083f41f40f507603a01c80df06d835c1a60cd064030817c0b705902c01520a504e826012c09104602180fc07803a01c00ce05f02d815409a04b02280f806c03201800b4052026011807803a019009803000c000
set_option maxHeartbeats 0 in
theorem mask_61:zBM shotPs 249856 4096=m61:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_61:zTR ((2^4096-1)^^^(m61|||0)) rk61=true:=by decide +kernel
def m62:ℕ:=0xffff7f77fffffdd7dffffffdf7fffffdffff7fdfff7fd75dffffdfffffffffdf7f7ffffffffffff7ffdd77fffd7fff7ffdffff7ff7fff7ffff7ffffffdfffff7ffff7fff5dfdfffdfff7ff77dfffffff7d7fffdff7fffd7ff7fffdff7ffddf7dfdff7ffdff7fffd7ffffffdffdf7fdffffdffff7fff7f7dfffdfdfffdffffffffdfff7ffffdfff7fdffff7f7ffffff5ffdffddffffffffff7fffdffd7ffffff7ffdffffffff5fffff7ff7fffffdff7f77ffffffdf7ffdff5ff7dffffdfffffdffff7ddf7ff5ffffffdffff7ffffffd7ffffdf7ffdffdfffffdf7dfffff7ffffffffffffff7f7ff7fd7dffdf7fff7ffddfddfffffdfff7ffffdfdfffd7fd7ffffffdffdd7fdfff7fffff75ff7ffff7fdfdff7f77d7ffffffff7ffffffff77dfff7fdffffddfffffff7ff7f7ddfddffffddfffffd7fff7ffff7ffffff7df7f77ff7ffdd7fdfff7fffff7dfffffff7ff7fdffdffffdfffdfffffffffffff7d77f7ffffdfdffdd7fd7dfffffdffddf7dfff7fdfff7df7fffddf7ffff77ff7ffdf7fdf7f77fffdffd7fff7ff7ff7f7ddffdfffffd77fffff7ff7f7ddffffdf7dff5fffdfff7ffffffff77ff7ffff77ffffffdffffffffdffffdffff7ffffff5ffffffdfff7fdfffffdf7fffdf7dfdfffffffffdfffffff7f7fd7ffffdfdffffffffdd7fdffff7fffdfff7dfffff7ffffffff7ff7fffdf7d7ff7dffff77df7fffdffff
def rk62:ℕ:=0x14009d04d825c12c094848823c11b08a844421410307e83e41e80f107683a01ca0e006e83601a40ce06403101800bc05c82c415a0a7050826c12a091046821410207b03a81c00da06803001680a604d023810007603301780ac0520260108074030014007803000a000
set_option maxHeartbeats 0 in
theorem mask_62:zBM shotPs 253952 4096=m62:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_62:zTR ((2^4096-1)^^^(m62|||0)) rk62=true:=by decide +kernel
def m63:ℕ:=0xf7df7dff5f7fffff7fdffff5fffff7ffff7fffff7dd7ff7fffffffffdfffffff7dffffffff7fffff7fffff7f77ffdffddffff7fffdfdf7fdfffffdfffffff5df7ff7fffdfdf7ddfff7dffffffdf7ffdffffffffff77ff7ff7d77ffff7fffdff7fffffdf7fdfdf7ffffdffffdff7ffff7fdffdf7ffffffffffffd7fffffffff7fffffdffdffdf7fd7fff7ff7ffdd7ff7ff77ffdff7f7fdffffdffffffdfff7dff5dfdfffffffffd7fff7fffdffdfdf7fffff7ddffffffffdf7ffff77fffdffffdfffff7dfddffff5f77ff7ffffffffdf7fff7dfdffdfffff5d7ff7ff7fffff7fffff7fdffdfffffffffffdf7fffffff7fffdd7dff5ff7f7fffffffdffffff7ffffdfdffffffff7fffff7df5f7fd7fffff7fffdf7ddffffff7fffffffff7fffffddfdf7fdffdffff5ff7ffff7fffdff7dffffdf7fdfff7fdfff77f77d7fff7ffff7dfffffff7fdf7ffdff7f7fffffffff7d7ffffdfdff7ffdff7d7fffffffff7fffdffdfffffffdf7fffffffffdff7d7fdffff7dfdf75f7ffffff5fffff7fffffffffffffffdfff7fdfdff7f7df77f7fdfffffff5fffffff7fff7fffff7ffff7fffdf7fff7f7fff7ffff7ddffdfff77df7ffddfff7ffffdf7f7dd77fffffdffdf7ff7ff7ff7dfffff7f77fffdffffdf7dfffdfdf77ffdfffdffffdfffdf5ff5ffff7fff7dfffffdffdfdfffff7ffdfffffdffddfff7ff77f7dd7dffffffff7dfff
def rk63:ℕ:=0x14209d84d826012f096049824011c08a844021a10608083f41f40f707883ac1ca0e106d83581a40cd06383081780b705a02c41520a7052027412e095047022410807d03c01d00dc06a03301840b405702a013009204602080e406802c0138084036015008003400a000
set_option maxHeartbeats 0 in
theorem mask_63:zBM shotPs 258048 4096=m63:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_63:zTR ((2^4096-1)^^^(m63|||0)) rk63=true:=by decide +kernel
def m64:ℕ:=0x7fffdfffffffff7dffff7dfffdfdffdf7ff7ddf5fffff7d77fffd77ffdf7fff7fffffddffffffffdfffffff7f7fd7fdfff7dff7ff7df7ffff7dfffffdff7f7fdffdf5f7fffffffffffffffffffd7df7ffffff7f77dfff75ffffffd7fffdff7ff7ff7f7fffff77dfff77fffdffffffffff5dffffdffffffffdd7fdffd7dff7fffff7ffdfffffdf7df7fdffdf7dfffffd7ff7fffffffffdfffdfff77df7ffdfffd7fdffff7ff7ffff7ddfdff7fffffff7fd7fff7fffd77f7fdf7dfdf77f7fffffffdfffffffff7fff7df7ff7fffd7fffddffff7dfffffd7fffffffff7fffff7ffff7dffffffff7ff7ffff7ff7ddf7ff7f7ffffdffdf7ffdf7fffffffffdff7fffffff7fd7ffffff5df7ffdffdff7f7ff7ff7dfffff5fffdf7fffff7fffffdd7fdfdf7fff5ff7fffdffd77ffdf7fff7d7fff7fffffffffd7ffffdfdf7ffffffffffdffffdf77fffffdff5ffdf7fffdf7dfffffddffd7dff7ff5fffffffffff7dfdf7ff7fd7ff77ffdfffffffffff7ffff7fdf7ffdd7fdffff7ff7ffddfdff7f7ff77ffffffffdff7f7fdffdf7df7f7fff7fffff7ffdffffffdfffffdfdffdffffffdfddfff7dfffffdffffffff7ff7fffff5ffffffff7d7dff7ffdffddffdfffffdf5f7fff7dfffffdfff7fff7ffdff5fffff7d7fdffdffffdff7fffffdfffff7ff7f77fffdffff5ffdf7fdfdff7fffffff7fdfdfffdf7ffdfffffdf7fffffffd77
def rk64:ℕ:=0x14c0a4050c27413309804ac24a11f08d845c22010c083040c1fe0f707903ac1d20e206e83601a00ca06383001780ba05b02bc1540a8051027012c091045820c10007d03c01c40d206602f81740ac04f025811008203e01c00d805e02a012007c032016007802c00a000
set_option maxHeartbeats 0 in
theorem mask_64:zBM shotPs 262144 4096=m64:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_64:zTR ((2^4096-1)^^^(m64|||0)) rk64=true:=by decide +kernel
def m65:ℕ:=0xfdf7ff77f7ff7fff5ffffffd7fdf7dfdffff7fffff77dfff7fd7fdfffffdfffffd7ff7ffffdf5ffffffdfff7dffffffdf7f7fff7fffffdf77f7ffffff7ffffffffffffff7f77fffdffdfdffff77dffdffff7ffff7ff7fdffff7dffffdffff7dffdffff77ff7f7dfffffffffdffdffffdff5ff7dffffdd77dffffff7fdfdf7fdffffffffdfffffdf7ffdf7fd7fdfdffdf75ff7fffffdff7ffdffffffdffffdf7dfffd7fdf7fffff5dfff7ddfffffffdff7dfddffdfff7ffffdffff5ffff75d7ffffdf5df7ff5ff7ffddfdffffffdfffffffdffff7dfffffdf7fffffffdffffff7fdf5ff5ff7dfdf7ffffff7ffff7ffffffff7ffffffffffffff7ffffffffffdf7f7ff77ffdfffdffffff77f7fdffff7fffdffffdff7fffffff7ffffdf7ffdf7ffffffdff7fffffffffd7fffdffdfffdf7d7df7fdfff7dfffffddffff7f7df7fdffff7ffdff5ff7d7dffffffff5f77dffd77dfdfffd7fdfdf7dffdffdf7fdffff5df7ffddffd7fdffff7ff7d7ff7dff5ff5fffdffffdffdfffffdff7d7ffffdf7ff7fffffdd7fdfff77df7ffff7fffff77d7fffffffdfffffffffffdffdffffdffff7dff7df7ffddf7ffdf7dffdff5f7fffff77fffff5fffdffffddfffffff7f7fffffffff7f7fdffd75df7f7fff7dfdfffffff77ff7ffffffffdffffffdfffffff5ff5ffffffd7ffffffdf7fdffffdffdff7d7fffdffffffffdd7fdffdfdfffff
def rk65:ℕ:=0x1540a7051828413d09b84cc25c12b093848423a118089043c20c10107f03dc1e20ec07283841b60d3065831c1860c005b82d41680b1056029c14809f04e825c12008904081ec0e406b03201700ae051025811408403f01b80c0056027011806802e015007802800c000
set_option maxHeartbeats 0 in
theorem mask_65:zBM shotPs 266240 4096=m65:=by decide +kernel
set_option maxHeartbeats 0 in
theorem ranks_65:zTR ((2^4096-1)^^^(m65|||0)) rk65=true:=by decide +kernel
open Finset
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def rankDigit (r i:ℕ):ℕ:=(r>>>(13*i))%8192
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem tally_step {w r i:ℕ} (h:zTR w r=true) (hi:i < 64) :
    rankDigit r i+popPrefix (w>>>(64*i)) 64=rankDigit r (i+1):=by
  have H:=List.all_eq_true.mp h i (List.mem_range.mpr hi)
  exact beq_iff_eq.mp H
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem tally_sound {w r:ℕ} (h:zTR w r=true) (h0:rankDigit r 0=0)
    (i:ℕ) (hi:i ≤ 64):rankDigit r i=countSpec w (64*i):=by
  induction i with
  | zero => simp [h0,countSpec]
  | succ i ih =>
    rw [← tally_step h (show i < 64 by omega),ih (by omega),popPrefix_eq,
      show 64*(i+1)=64*i+64 by omega,countSpec_shift]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def blockPrefix (w r n:ℕ):ℕ:=rankDigit r (n/64)+popPrefix (w>>>(64*(n/64))) (n%64)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem blockPrefix_sound {w r n:ℕ} (h:zTR w r=true) (h0:rankDigit r 0=0)
    (hn:n ≤ 4096):blockPrefix w r n=countSpec w n:=by
  unfold blockPrefix
  rw [tally_sound h h0 _ (by omega),popPrefix_eq,← countSpec_shift]
  congr 1<;>omega
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def flatBit (w:ℕ→ℕ) (n:ℕ):Bool:=(w (n/4096)).testBit (n%4096)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def bitRank (C:ℕ→Bool) (n:ℕ):ℕ:=∑ i ∈ range n,if C i then 1 else 0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem rank_split (w:ℕ→ℕ) (b r:ℕ) (hr:r ≤ 4096) :
    bitRank (flatBit w) (4096*b+r)=(∑ i ∈ range b,countSpec (w i) 4096)+countSpec (w b) r:=by
  have hblock (j k:ℕ) (hk:k ≤ 4096) :
      (∑ i ∈ range k,if flatBit w (4096*j+i) then 1 else 0)=countSpec (w j) k:=by
    unfold countSpec
    apply sum_congr rfl
    intro i hi
    have hb:i < 4096:=(mem_range.mp hi).trans_le hk
    have hd:(4096*j+i)/4096=j:=by omega
    have hm:(4096*j+i)%4096=i:=by omega
    rw [flatBit,hd,hm]
  have main (j:ℕ):bitRank (flatBit w) (4096*j)=∑ i ∈ range j,countSpec (w i) 4096:=by
    induction j with
    | zero => simp [bitRank]
    | succ j ih =>
      rw [show 4096*(j+1)=4096*j+4096 by omega,bitRank,sum_range_add,hblock j 4096 le_rfl,sum_range_succ]
      rw [← bitRank,ih]
  rw [bitRank,sum_range_add,hblock b r hr,← bitRank,main]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def wordRank (w r:ℕ→ℕ) (n:ℕ):ℕ :=
  (∑ i ∈ range (n/4096),rankDigit (r i) 64)+blockPrefix (w (n/4096)) (r (n/4096)) (n%4096)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem wordRank_sound {w r:ℕ→ℕ} {n:ℕ}
    (h:∀ i ≤ n/4096,zTR (w i) (r i)=true∧rankDigit (r i) 0=0) :
    wordRank w r n=bitRank (flatBit w) n:=by
  rw [show bitRank (flatBit w) n=bitRank (flatBit w) (4096*(n/4096)+n%4096) by congr 1<;>omega,
    rank_split _ _ _ (by omega),wordRank]
  apply congrArg₂ (·+·)
  · apply sum_congr rfl
    intro i hi
    obtain ⟨h1,h2⟩:=h i (by simpa using (mem_range.mp hi).le)
    exact tally_sound h1 h2 64 (by omega)
  · obtain ⟨h1,h2⟩:=h _ le_rfl
    exact blockPrefix_sound h1 h2 (by omega)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem countIoc_eq_rank (C:ℕ→Bool) (a b:ℕ) :
    ((Ioc a b).filter (fun i => C i=true)).card=bitRank C (b+1) - bitRank C (a+1):=by
  classical
  have hc (n:ℕ):bitRank C n=((range n).filter (fun i => C i=true)).card:=by
    simp [bitRank,← sum_filter]
  rw [hc,hc]
  rcases le_or_gt a b with hab | hab
  · let A:=(range (a+1)).filter (fun i => C i=true)
    let B:=(range (b+1)).filter (fun i => C i=true)
    suffices h:(Ioc a b).filter (fun i => C i=true)=B \ A by
      rw [h,card_sdiff_of_subset]
      intro i hi
      have H:=mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (by have:=mem_range.mp H.1; omega),H.2⟩
    ext i
    simp only [A,B,mem_sdiff,mem_filter,mem_range,mem_Ioc]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩
      exact ⟨⟨by omega,h3⟩,fun h => by have:=h.1; omega⟩
    · rintro ⟨⟨h1,h2⟩,h3⟩
      have hn:¬ i < a+1:=fun h => h3 ⟨h,h2⟩
      exact ⟨⟨by omega,by omega⟩,h2⟩
  · have h:Ioc a b=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have:=mem_Ioc.mp hi
      omega
    rw [h,filter_empty,card_empty,Nat.sub_eq_zero_of_le]
    apply card_le_card
    intro i hi
    have H:=mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (by have:=mem_range.mp H.1; omega),H.2⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem complemented_sieve {P:List ℕ} (hp:∀ p ∈ P,2 ≤ p) {b i:ℕ} (hi:i < 4096)
    (hq:(4096*b+i).Prime) :
    (((2^4096-1)^^^(zBM P (4096*b) 4096|||(if b=0 then 3 else 0))):ℕ).testBit i=true:=by
  have hm:(zBM P (4096*b) 4096).testBit i=false:=by
    cases e:(zBM P (4096*b) 4096).testBit i with
    | false => rfl
    | true => exact (blockMarks_sound P hp _ _ _ e hq).elim
  have hz:(if b=0 then (3:ℕ) else 0).testBit i=false:=by
    by_cases h:b=0
    · subst b
      have hh:=hq.two_le
      have hi':¬ i < 2:=by omega
      rw [if_pos rfl,show (3:ℕ)=2^2-1 by decide,Nat.testBit_two_pow_sub_one]
      exact decide_eq_false hi'
    · simp [h]
  simp [Nat.testBit_two_pow_sub_one,hi,hm,hz]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mTable:List ℕ:=[m0,m1,m2,m3,m4,m5,m6,m7,m8,m9,m10,m11,m12,m13,m14,m15,m16,m17,m18,m19,m20,m21,m22,m23,m24,m25,m26,m27,m28,m29,m30,m31,m32,m33,m34,m35,m36,m37,m38,m39,m40,m41,m42,m43,m44,m45,m46,m47,m48,m49,m50,m51,m52,m53,m54,m55,m56,m57,m58,m59,m60,m61,m62,m63,m64,m65]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mAt (i:ℕ):ℕ:=mTable[i]?.getD 0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def rkTable:List ℕ:=[rk0,rk1,rk2,rk3,rk4,rk5,rk6,rk7,rk8,rk9,rk10,rk11,rk12,rk13,rk14,rk15,rk16,rk17,rk18,rk19,rk20,rk21,rk22,rk23,rk24,rk25,rk26,rk27,rk28,rk29,rk30,rk31,rk32,rk33,rk34,rk35,rk36,rk37,rk38,rk39,rk40,rk41,rk42,rk43,rk44,rk45,rk46,rk47,rk48,rk49,rk50,rk51,rk52,rk53,rk54,rk55,rk56,rk57,rk58,rk59,rk60,rk61,rk62,rk63,rk64,rk65]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def rkAt (i:ℕ):ℕ:=rkTable[i]?.getD 0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def words (j:ℕ):ℕ:=(2^4096-1)^^^(mAt j|||(if j=0 then 3 else 0))
set_option maxHeartbeats 0 in
theorem psTwo:∀ p ∈ shotPs,2 ≤ p:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem wordAt_eq (j:ℕ) (hj:j < 66):mAt j=zBM shotPs (4096*j) 4096:=by
  interval_cases j
  · exact mask_0.symm
  · exact mask_1.symm
  · exact mask_2.symm
  · exact mask_3.symm
  · exact mask_4.symm
  · exact mask_5.symm
  · exact mask_6.symm
  · exact mask_7.symm
  · exact mask_8.symm
  · exact mask_9.symm
  · exact mask_10.symm
  · exact mask_11.symm
  · exact mask_12.symm
  · exact mask_13.symm
  · exact mask_14.symm
  · exact mask_15.symm
  · exact mask_16.symm
  · exact mask_17.symm
  · exact mask_18.symm
  · exact mask_19.symm
  · exact mask_20.symm
  · exact mask_21.symm
  · exact mask_22.symm
  · exact mask_23.symm
  · exact mask_24.symm
  · exact mask_25.symm
  · exact mask_26.symm
  · exact mask_27.symm
  · exact mask_28.symm
  · exact mask_29.symm
  · exact mask_30.symm
  · exact mask_31.symm
  · exact mask_32.symm
  · exact mask_33.symm
  · exact mask_34.symm
  · exact mask_35.symm
  · exact mask_36.symm
  · exact mask_37.symm
  · exact mask_38.symm
  · exact mask_39.symm
  · exact mask_40.symm
  · exact mask_41.symm
  · exact mask_42.symm
  · exact mask_43.symm
  · exact mask_44.symm
  · exact mask_45.symm
  · exact mask_46.symm
  · exact mask_47.symm
  · exact mask_48.symm
  · exact mask_49.symm
  · exact mask_50.symm
  · exact mask_51.symm
  · exact mask_52.symm
  · exact mask_53.symm
  · exact mask_54.symm
  · exact mask_55.symm
  · exact mask_56.symm
  · exact mask_57.symm
  · exact mask_58.symm
  · exact mask_59.symm
  · exact mask_60.symm
  · exact mask_61.symm
  · exact mask_62.symm
  · exact mask_63.symm
  · exact mask_64.symm
  · exact mask_65.symm
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem wordTally (j:ℕ) (hj:j < 66):zTR (words j) (rkAt j)=true∧rankDigit (rkAt j) 0=0:=by
  interval_cases j
  · exact ⟨ranks_0,rfl⟩
  · exact ⟨ranks_1,rfl⟩
  · exact ⟨ranks_2,rfl⟩
  · exact ⟨ranks_3,rfl⟩
  · exact ⟨ranks_4,rfl⟩
  · exact ⟨ranks_5,rfl⟩
  · exact ⟨ranks_6,rfl⟩
  · exact ⟨ranks_7,rfl⟩
  · exact ⟨ranks_8,rfl⟩
  · exact ⟨ranks_9,rfl⟩
  · exact ⟨ranks_10,rfl⟩
  · exact ⟨ranks_11,rfl⟩
  · exact ⟨ranks_12,rfl⟩
  · exact ⟨ranks_13,rfl⟩
  · exact ⟨ranks_14,rfl⟩
  · exact ⟨ranks_15,rfl⟩
  · exact ⟨ranks_16,rfl⟩
  · exact ⟨ranks_17,rfl⟩
  · exact ⟨ranks_18,rfl⟩
  · exact ⟨ranks_19,rfl⟩
  · exact ⟨ranks_20,rfl⟩
  · exact ⟨ranks_21,rfl⟩
  · exact ⟨ranks_22,rfl⟩
  · exact ⟨ranks_23,rfl⟩
  · exact ⟨ranks_24,rfl⟩
  · exact ⟨ranks_25,rfl⟩
  · exact ⟨ranks_26,rfl⟩
  · exact ⟨ranks_27,rfl⟩
  · exact ⟨ranks_28,rfl⟩
  · exact ⟨ranks_29,rfl⟩
  · exact ⟨ranks_30,rfl⟩
  · exact ⟨ranks_31,rfl⟩
  · exact ⟨ranks_32,rfl⟩
  · exact ⟨ranks_33,rfl⟩
  · exact ⟨ranks_34,rfl⟩
  · exact ⟨ranks_35,rfl⟩
  · exact ⟨ranks_36,rfl⟩
  · exact ⟨ranks_37,rfl⟩
  · exact ⟨ranks_38,rfl⟩
  · exact ⟨ranks_39,rfl⟩
  · exact ⟨ranks_40,rfl⟩
  · exact ⟨ranks_41,rfl⟩
  · exact ⟨ranks_42,rfl⟩
  · exact ⟨ranks_43,rfl⟩
  · exact ⟨ranks_44,rfl⟩
  · exact ⟨ranks_45,rfl⟩
  · exact ⟨ranks_46,rfl⟩
  · exact ⟨ranks_47,rfl⟩
  · exact ⟨ranks_48,rfl⟩
  · exact ⟨ranks_49,rfl⟩
  · exact ⟨ranks_50,rfl⟩
  · exact ⟨ranks_51,rfl⟩
  · exact ⟨ranks_52,rfl⟩
  · exact ⟨ranks_53,rfl⟩
  · exact ⟨ranks_54,rfl⟩
  · exact ⟨ranks_55,rfl⟩
  · exact ⟨ranks_56,rfl⟩
  · exact ⟨ranks_57,rfl⟩
  · exact ⟨ranks_58,rfl⟩
  · exact ⟨ranks_59,rfl⟩
  · exact ⟨ranks_60,rfl⟩
  · exact ⟨ranks_61,rfl⟩
  · exact ⟨ranks_62,rfl⟩
  · exact ⟨ranks_63,rfl⟩
  · exact ⟨ranks_64,rfl⟩
  · exact ⟨ranks_65,rfl⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def nearBit (n:ℕ):Bool:=flatBit words n
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem nearBit_prime (n:ℕ) (hp:n.Prime) (hn:n ≤ 270000):nearBit n=true:=by
  have hw:mAt (n/4096)=zBM shotPs (4096*(n/4096)) 4096:=wordAt_eq _ (by omega)
  unfold nearBit flatBit words
  rw [hw]
  apply complemented_sieve psTwo (by omega)
  convert hp using 1<;>omega
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def fastRank (n:ℕ):ℕ :=
  ((List.range (n/4096)).map (fun i => rankDigit (rkAt i) 64)).sum+blockPrefix (words (n/4096)) (rkAt (n/4096)) (n%4096)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem fastRank_eq (n:ℕ) (hn:n ≤ 270001):fastRank n=bitRank nearBit n:=by
  rw [show nearBit=flatBit words from rfl,← wordRank_sound (r:=rkAt) (fun i hi => wordTally i (by omega))]
  unfold fastRank wordRank
  apply congrArg (·+_)
  rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
end Dec02Bits
open Finset
namespace Dec02Histogram
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def pack (B:ℕ) (f:ℕ→ℕ):ℕ→ℕ
  | 0 => 0
  | n+1 => f 0+B*pack B (fun i => f (i+1)) n
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem pack_congr (B n:ℕ) (f g:ℕ→ℕ) (h:∀ i < n,f i=g i):pack B f n=pack B g n:=by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [pack,pack,h 0 (by omega)]
    rw [ih _ _ (fun i hi => h (i+1) (by omega))]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem pack_sum (B n:ℕ) (f:ℕ→ℕ):pack B f n=∑ i ∈ range n,f i*B^i:=by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,ih,sum_range_succ',mul_sum]
    simp only [pow_zero,mul_one]
    have he (i:ℕ):f (i+1)*B^(i+1)=B*(f (i+1)*B^i):=by rw [pow_succ]; ac_rfl
    simp only [he]
    ac_rfl
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem digit (B n:ℕ) (f:ℕ→ℕ) (hB:0 < B) (hf:∀ i < n,f i < B)
    (i:ℕ) (hi:i < n):pack B f n / B^i%B=f i:=by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [pow_zero,Nat.div_one,pack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf 0 (by omega))]
    | succ i =>
      rw [pack,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt (hf 0 (by omega)),zero_add]
      exact ih _ (fun j hj => hf (j+1) (by omega)) i (by omega)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def raw (B:ℕ) (xs:List ℕ):ℕ:=(xs.map (fun d => B^d)).sum
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem raw_pack (B n:ℕ) (xs:List ℕ) (hx:∀ x ∈ xs,x < n) :
    raw B xs=pack B (fun j => xs.count j) n:=by
  induction xs with
  | nil => simp [raw,pack_sum]
  | cons x xs ih =>
    have hxn:x < n:=hx x (by simp)
    simp only [raw,List.map_cons,List.sum_cons] at *
    rw [ih (fun y hy => hx y (by simp [hy])),pack_sum,pack_sum]
    have sub (j:ℕ):(x::xs).count j*B^j=xs.count j*B^j+if j=x then B^x else 0:=by
      by_cases hj:j=x
      · subst j; simp [add_mul]
      · simp [hj,Ne.symm hj]
    simp_rw [sub,sum_add_distrib,Finset.sum_ite_eq',mem_range.mpr hxn,if_true]
    ac_rfl
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem raw_digit (B n:ℕ) (xs:List ℕ) (hx:∀ x ∈ xs,x < n) (hl:xs.length < B)
    (i:ℕ) (hi:i < n):raw B xs / B^i%B=xs.count i:=by
  rw [raw_pack B n xs hx]
  exact digit B n _ (by omega) (fun j _ => (List.count_le_length).trans_lt hl) i hi
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem weighted (n:ℕ) (xs:List ℕ) (hx:∀ x ∈ xs,x < n) (f:ℕ→ℕ) :
    (xs.map f).sum=∑ i ∈ range n,xs.count i*f i:=by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hxn:x < n:=hx x (by simp)
    simp only [List.map_cons,List.sum_cons]
    rw [ih (fun y hy => hx y (by simp [hy]))]
    have sub (j:ℕ):(x::xs).count j*f j=xs.count j*f j+if j=x then f x else 0:=by
      by_cases hj:j=x
      · subst j; simp [add_mul]
      · simp [hj,Ne.symm hj]
    simp_rw [sub,sum_add_distrib,Finset.sum_ite_eq',mem_range.mpr hxn,if_true]
    ac_rfl
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem histogram_sound (B n:ℕ) (xs:List ℕ) (hx:∀ x ∈ xs,x < n) (hl:xs.length < B)
    (f:ℕ→ℕ):(xs.map f).sum=∑ i ∈ range n,(raw B xs / B^i%B)*f i:=by
  rw [weighted n xs hx f]
  apply sum_congr rfl
  intro i hi
  rw [raw_digit B n xs hx hl i (mem_range.mp hi)]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def ix (b d:ℕ):ℕ:=let sh:=d.log2 - b; sh*2^b+(d>>>sh)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def ish (b k:ℕ):ℕ:=k / 2^b - 1
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def ibase (b k:ℕ):ℕ:=k - ish b k*2^b
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def lower (b k:ℕ):ℕ:=ibase b k*2^(ish b k)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def upper (b k:ℕ):ℕ:=(ibase b k+1)*2^(ish b k) - 1
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem sh_inverse (b d:ℕ):ish b (ix b d)=d.log2-b:=by
  let s:=d.log2-b
  have hB:0 < (2:ℕ)^b:=pow_pos (by decide) _
  have hs:d.log2 ≤ s+b:=by dsimp [s]; omega
  have hu:d < (2:ℕ)^(s+b+1):=by
    have H:=Nat.lt_pow_succ_log_self (by decide:1 < 2) d
    rw [← Nat.log2_eq_log_two] at H
    exact H.trans_le (pow_le_pow_right₀ (by decide) (by omega))
  have hq:d/2^s < 2^b*2:=by
    apply (Nat.div_lt_iff_lt_mul (pow_pos (by decide) _)).2
    rw [pow_add,pow_add,pow_one] at hu
    convert hu using 1<;>ac_rfl
  unfold ish ix
  change (s*2^b+(d>>>s))/2^b-1=s
  rw [Nat.shiftRight_eq_div_pow,add_comm,Nat.add_mul_div_right _ _ hB]
  by_cases hz:s=0
  · have H:=(Nat.div_lt_iff_lt_mul hB).2 (show d/2^s < 2*2^b by simpa [mul_comm] using hq)
    omega
  · have hsb:d.log2=s+b:=by dsimp [s] at *; omega
    have hd:d ≠ 0:=by intro hh; subst d; exact hz (by simp [s])
    have hp:=Nat.pow_log_le_self 2 hd
    rw [← Nat.log2_eq_log_two,hsb,pow_add] at hp
    have hd':2^b ≤ d/2^s:=(Nat.le_div_iff_mul_le (pow_pos (by decide) _)).2 (by simpa [mul_comm] using hp)
    have H1:=(Nat.le_div_iff_mul_le hB).2 (show 1*2^b ≤ d/2^s by simpa using hd')
    have H2:=(Nat.div_lt_iff_lt_mul hB).2 (show d/2^s < 2*2^b by simpa [mul_comm] using hq)
    omega
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem base_inverse (b d:ℕ):ibase b (ix b d)=d / 2^(d.log2-b):=by
  rw [ibase,sh_inverse]
  simp [ix,Nat.shiftRight_eq_div_pow]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem bounds (b d:ℕ):lower b (ix b d) ≤ d∧d ≤ upper b (ix b d):=by
  simp only [lower,upper,sh_inverse,base_inverse]
  exact ⟨Nat.div_mul_le_self _ _,(Nat.le_sub_one_of_lt ((Nat.div_lt_iff_lt_mul (pow_pos (by decide) _)).1 (Nat.lt_succ_self _)))⟩
open Finset
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def digit17 (w i:ℕ):ℕ:=(w>>>(17*i))%131072
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def hist17 (b:ℕ) (l:List ℕ):ℕ:=l.foldl (fun w d => w+(1<<<(17*ix b d))) 0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem hist17_eq (b:ℕ) (l:List ℕ):hist17 b l=raw 131072 (l.map (ix b)):=by
  rw [hist17,raw,List.map_map,List.sum_eq_foldl_nat,List.foldl_map]
  congr 1
  funext w d
  dsimp [Function.comp_def]
  rw [Nat.shiftLeft_eq,one_mul,pow_mul]
  rfl
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem hist_app (b:ℕ) (a c:List ℕ):hist17 b (a ++ c)=hist17 b a+hist17 b c:=by
  simp [hist17_eq,raw,List.sum_append_nat]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def compressed (nd b w:ℕ) (edge:ℕ→ℕ→ℕ):List (ℕ × ℕ) :=
  (List.range nd).filterMap fun k =>
    let c:=digit17 w k
    if c=0 then none else some (edge b k,c)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem compressed_eval (nd b w:ℕ) (edge:ℕ→ℕ→ℕ) (f:ℕ→ℕ) :
    ((compressed nd b w edge).map (fun (d,c) => c*f d)).sum =
      ∑ k ∈ range nd,digit17 w k*f (edge b k):=by
  unfold compressed
  rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
  generalize List.range nd=l
  induction l with
  | nil => simp
  | cons k ks ih =>
    by_cases h:digit17 w k=0<;>simp [List.filterMap_cons,h,ih]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem compact_hist (nd b:ℕ) (edge:ℕ→ℕ→ℕ) (f:ℕ→ℕ) (l:List ℕ)
    (hx:∀ d ∈ l,ix b d < nd) (hl:l.length < 131072) :
    (l.map (fun d => f (edge b (ix b d)))).sum =
      ((compressed nd b (hist17 b l) edge).map (fun (d,c) => c*f d)).sum:=by
  rw [compressed_eval,hist17_eq]
  have he (k:ℕ):digit17 (raw 131072 (l.map (ix b))) k=raw 131072 (l.map (ix b)) / 131072^k%131072:=by
    rw [digit17,Nat.shiftRight_eq_div_pow,pow_mul]; rfl
  simp_rw [he]
  rw [← histogram_sound 131072 nd (l.map (ix b)) (by simpa using hx) (by simpa using hl)]
  simp [List.map_map,Function.comp_def]
end Dec02Histogram
open Finset
namespace Dec02Sieve
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def roughSet (w x:ℕ):Finset ℕ:=(Icc 1 x).filter (fun n => n.Coprime w)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def zRC (w x:ℕ):ℕ:=(roughSet w x).card
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem roughMem {w x y:ℕ}:y ∈ roughSet w x ↔ 0 < y∧y ≤ x∧y.Coprime w:=by
  simp [roughSet,Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero,and_assoc]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem rough_count_dvd {w x d:ℕ} (hd:0 < d) (hc:d.Coprime w) :
    ((roughSet w x).filter (fun n => d ∣ n)).card=zRC w (x / d):=by
  have he:(roughSet w x).filter (fun n => d ∣ n) =
      (roughSet w (x / d)).image (fun n => d*n):=by
    ext n
    rw [mem_filter,roughMem,mem_image]
    constructor
    · rintro ⟨⟨hn,hnx,hnw⟩,⟨k,rfl⟩⟩
      rw [Nat.coprime_mul_iff_left] at hnw
      exact ⟨k,roughMem.mpr ⟨Nat.pos_of_mul_pos_left hn,
        (Nat.le_div_iff_mul_le hd).2 (by simpa [mul_comm] using hnx),hnw.2⟩,rfl⟩
    · rintro ⟨k,hk,rfl⟩
      obtain ⟨h0,hx,hw⟩:=roughMem.mp hk
      exact ⟨⟨Nat.mul_pos hd h0,by simpa [mul_comm] using (Nat.le_div_iff_mul_le hd).1 hx,
        Nat.coprime_mul_iff_left.mpr ⟨hc,hw⟩⟩,dvd_mul_right _ _⟩
  rw [he,card_image_of_injective _ fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h]
  rfl
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem prod_dvd_iff_all {S:Finset ℕ} (hp:∀ p ∈ S,p.Prime) (n:ℕ) :
    (∏ p ∈ S,p) ∣ n ↔ ∀ p ∈ S,p ∣ n:=by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hn ih =>
    have hp0:=hp p (mem_insert_self _ _)
    have hpS:∀ q ∈ S,Nat.Prime q:=fun q hq => hp q (mem_insert_of_mem hq)
    have hcop:p.Coprime (∏ q ∈ S,q):=Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hp0 (hpS q hq)).mpr (by rintro rfl; exact hn hq)
    rw [prod_insert hn]
    constructor
    · intro h q hq
      rcases mem_insert.mp hq with rfl | hs
      · exact dvd_trans (dvd_mul_right _ _) h
      · exact (ih hpS).1 (dvd_trans (dvd_mul_left _ _) h) q hs
    · intro h
      exact hcop.mul_dvd_of_dvd_of_dvd (h _ (mem_insert_self _ _))
        ((ih hpS).2 fun q hq => h q (mem_insert_of_mem hq))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem rough_filter_prod {w x:ℕ} (S:Finset ℕ) (hp:∀ p ∈ S,p.Prime)
    (hc:∀ p ∈ S,p.Coprime w) :
    ((roughSet w x).filter (fun n => ∀ p ∈ S,p ∣ n)).card=zRC w (x / ∏ p ∈ S,p):=by
  simp_rw [← prod_dvd_iff_all hp]
  apply rough_count_dvd
  · exact prod_pos fun p h => (hp p h).pos
  · exact Nat.coprime_prod_left_iff.mpr hc
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem choose_two_large (k:ℕ) (h:2 ≤ k):k ≤ 2*k.choose 2:=by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le (show 1 ≤ k by omega) with hh | hh
    · subst k
      decide
    · have hp:(k+1).choose 2=k+k.choose 2:=by
        rw [Nat.choose_succ_succ,Nat.choose_one_right]
      rw [hp]
      have:=ih (by omega)
      omega
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem one_sub_pairs (k:ℕ):(if k ≤ 1 then 1 else 0:ℤ) ≤
    1 - (k.choose 2:ℤ)+2*(k.choose 3:ℤ):=by
  rcases le_or_gt k 1 with h | h
  · interval_cases k<;>decide
  · rw [if_neg (by omega:¬ k ≤ 1)]
    have hb:∀ n:ℕ,2 ≤ n→n.choose 2 ≤ 1+2*n.choose 3:=by
      intro n
      induction n with
      | zero => omega
      | succ n ih =>
        intro hn
        by_cases he:n=1
        · subst n; decide
        have hs:2 ≤ n:=by omega
        have hc:=choose_two_large n hs
        have hp:=ih hs
        have h2:(n+1).choose 2=n+n.choose 2:=by
          rw [Nat.choose_succ_succ,Nat.choose_one_right]
        have h3:(n+1).choose 3=n.choose 2+n.choose 3:=Nat.choose_succ_succ _ _
        rw [h2,h3]
        omega
    have hb':(k.choose 2:ℤ) ≤ 1+2*(k.choose 3:ℤ):=by exact_mod_cast hb k (by omega)
    omega
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem zero_sub_single (k:ℕ):(if k=0 then 1 else 0:ℤ) ≤
    1 - (k:ℤ)+(k.choose 2:ℤ):=by
  cases k with
  | zero => decide
  | succ k =>
    simp only [Nat.succ_ne_zero,if_false]
    have hp:(k+1).choose 2=k+k.choose 2:=by
      rw [Nat.choose_succ_succ,Nat.choose_one_right]
    omega
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem card_sieve' {α β:Type*} [DecidableEq α] [DecidableEq β]
    (S:Finset α) (R:Finset β) (P:α→β→Prop) [DecidableRel P] (k:ℕ) :
    (∑ x ∈ S,(((R.filter (P x)).card.choose k):ℤ)) =
      ∑ D ∈ R.powersetCard k,((S.filter (fun x => ∀ y ∈ D,P x y)).card:ℤ):=by
  classical
  have h (x:α):(R.filter (P x)).powersetCard k =
      (R.powersetCard k).filter (fun D => ∀ y ∈ D,P x y):=by
    ext D
    simp only [mem_powersetCard,mem_filter]
    constructor
    · rintro ⟨ds,hc⟩
      exact ⟨⟨fun y hy => (mem_filter.mp (ds hy)).1,hc⟩,fun y hy => (mem_filter.mp (ds hy)).2⟩
    · rintro ⟨⟨ds,hc⟩,hp⟩
      exact ⟨fun y hy => mem_filter.mpr ⟨ds hy,hp y hy⟩,hc⟩
  calc
    _=∑ x ∈ S,∑ D ∈ R.powersetCard k,if ∀ y ∈ D,P x y then (1:ℤ) else 0:=by
      apply sum_congr rfl
      intro x hx
      rw [← card_powersetCard k (R.filter (P x)),h,← sum_filter]
      simp
    _=∑ D ∈ R.powersetCard k,∑ x ∈ S,if ∀ y ∈ D,P x y then (1:ℤ) else 0:=sum_comm
    _=_:=by simp [← sum_filter]
open Finset
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def oneBound (w x:ℕ) (R:Finset ℕ):ℤ :=
  (zRC w x:ℤ) - (∑ D ∈ R.powersetCard 2,(zRC w (x / ∏ p ∈ D,p):ℤ)) +
  2*(∑ D ∈ R.powersetCard 3,(zRC w (x / ∏ p ∈ D,p):ℤ))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def zeroBound (w x:ℕ) (R:Finset ℕ):ℤ :=
  (zRC w x:ℤ) - (∑ D ∈ R.powersetCard 1,(zRC w (x / ∏ p ∈ D,p):ℤ)) +
  (∑ D ∈ R.powersetCard 2,(zRC w (x / ∏ p ∈ D,p):ℤ))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def dividesAmong (R:Finset ℕ) (n:ℕ):ℕ:=(R.filter (fun p => p ∣ n)).card
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem transferChoose {w x:ℕ} (R:Finset ℕ)
    (hp:∀ p ∈ R,p.Prime) (hc:∀ p ∈ R,p.Coprime w) (k:ℕ) :
    ∑ n ∈ roughSet w x,((dividesAmong R n).choose k:ℤ) =
      ∑ D ∈ R.powersetCard k,(zRC w (x / ∏ p ∈ D,p):ℤ):=by
  unfold dividesAmong
  rw [card_sieve' (roughSet w x) R (fun n p => p ∣ n) k]
  apply sum_congr rfl
  intro D hD
  have sub:=(mem_powersetCard.mp hD).1
  rw [rough_filter_prod D (fun p h => hp p (sub h)) (fun p h => hc p (sub h))]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem oneBound_sound {w x:ℕ} (R:Finset ℕ)
    (hp:∀ p ∈ R,p.Prime) (hc:∀ p ∈ R,p.Coprime w) :
    (((roughSet w x).filter (fun n => dividesAmong R n ≤ 1)).card:ℤ) ≤ oneBound w x R:=by
  classical
  calc
    _=∑ n ∈ roughSet w x,if dividesAmong R n ≤ 1 then (1:ℤ) else 0:=by simp [← sum_filter]
    _ ≤ ∑ n ∈ roughSet w x,(1 - ((dividesAmong R n).choose 2:ℤ)+2*((dividesAmong R n).choose 3:ℤ)) :=
      sum_le_sum fun n _ => one_sub_pairs _
    _=_:=by
      rw [sum_add_distrib,sum_sub_distrib,← mul_sum,transferChoose R hp hc 2,transferChoose R hp hc 3]
      simp [oneBound,zRC]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem zeroBound_sound {w x:ℕ} (R:Finset ℕ)
    (hp:∀ p ∈ R,p.Prime) (hc:∀ p ∈ R,p.Coprime w) :
    (((roughSet w x).filter (fun n => dividesAmong R n=0)).card:ℤ) ≤ zeroBound w x R:=by
  classical
  calc
    _=∑ n ∈ roughSet w x,if dividesAmong R n=0 then (1:ℤ) else 0:=by simp [← sum_filter]
    _ ≤ ∑ n ∈ roughSet w x,(1 - (dividesAmong R n:ℤ)+((dividesAmong R n).choose 2:ℤ)) :=
      sum_le_sum fun n _ => zero_sub_single _
    _=_:=by
      have H:=transferChoose (w:=w) (x:=x) R hp hc 1
      simp only [Nat.choose_one_right] at H
      rw [sum_add_distrib,sum_sub_distrib,H,transferChoose R hp hc 2]
      simp [zeroBound,zRC]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def sig (m:ℕ):Multiset ℕ:=m.primeFactors.val.map m.factorization
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem sig_six:sig 6=1 ::ₘ 1 ::ₘ 0:=by
  have p3:Nat.Prime 3:=by norm_num
  have h:(6:ℕ).primeFactors={2,3}:=by
    rw [show (6:ℕ)=2*3 by norm_num,Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.prime_two.primeFactors,p3.primeFactors]
    ext; simp [or_comm]
  have hf:(6:ℕ).factorization=Finsupp.single 2 1+Finsupp.single 3 1:=by
    rw [show (6:ℕ)=2*3 by norm_num,Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.prime_two.factorization,p3.factorization]
  simp [sig,h,hf,Finset.insert_val_of_notMem (show (2:ℕ) ∉ ({3}:Finset ℕ) by norm_num),
    Multiset.map_cons,Finsupp.single_apply]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem sig_semiprime {m:ℕ} (hm:m ≠ 0) (h:sig m=sig 6) :
    ∃ p q:ℕ,p.Prime∧q.Prime∧p < q∧m=p*q:=by
  have hc:m.primeFactors.card=2:=by
    have he:=congrArg Multiset.card (h.trans sig_six)
    change (m.primeFactors.val.map m.factorization).card=_ at he
    rw [Multiset.card_map] at he
    exact he
  have he (p:ℕ) (hp:p ∈ m.primeFactors):m.factorization p=1:=by
    have hmem:m.factorization p ∈ sig m :=
      Multiset.mem_map.mpr ⟨p,hp,rfl⟩
    simpa [h,sig_six] using hmem
  obtain ⟨p,q,hpq,hset⟩:=Finset.card_eq_two.mp hc
  have hp:p ∈ m.primeFactors:=by simp [hset]
  have hq:q ∈ m.primeFactors:=by simp [hset]
  have hprod:m=p*q:=by
    calc
      m=m.factorization.prod (·^·):=(Nat.prod_factorization_pow_eq_self hm).symm
      _=∏ a ∈ m.primeFactors,a^m.factorization a :=
        Nat.prod_factorization_eq_prod_primeFactors _
      _=p*q:=by simp [hset,Finset.prod_insert,hpq,he p hp,he q hq]
  have pp:=Nat.prime_of_mem_primeFactors hp
  have pq:=Nat.prime_of_mem_primeFactors hq
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · exact ⟨p,q,pp,pq,hlt,hprod⟩
  · exact ⟨q,p,pq,pp,hgt,hprod.trans (Nat.mul_comm _ _)⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def pairIdx (P:Finset ℕ) (x:ℕ):Finset (ℕ × ℕ) :=
  (P.product P).filter (fun pq => pq.1 < pq.2∧pq.1*pq.2 ≤ x)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def singlePart (w x p:ℕ) (R:Finset ℕ):Finset ℕ :=
  ((roughSet w (x/p)).filter fun n => dividesAmong R n=0).image (p*·)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem coprime_wheel {B:Finset ℕ} (hB:∀ p ∈ B,p.Prime) {p:ℕ} (hp:p.Prime)
    (hpB:p ∉ B):p.Coprime (∏ q ∈ B,q) :=
  Nat.coprime_prod_right_iff.mpr fun q hq => (Nat.coprime_primes hp (hB q hq)).mpr (by rintro rfl; exact hpB hq)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem primeDivProd {p q r:ℕ} (hp:p.Prime) (hq:q.Prime) (hr:r.Prime) (h:r ∣ p*q) :
    r=p ∨ r=q:=by
  rcases hr.dvd_mul.mp h with hd | hd
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp).mp hd)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr hq).mp hd)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem one_left {R:Finset ℕ} (hR:∀ p ∈ R,p.Prime) {p q:ℕ}
    (hp:p.Prime) (hq:q.Prime) (hnot:p ∉ R ∨ q ∉ R):dividesAmong R (p*q) ≤ 1:=by
  unfold dividesAmong
  rcases hnot with hn | hn
  · calc
      _ ≤ ({q}:Finset ℕ).card:=card_le_card (by
        intro r hr
        obtain ⟨hrR,hrD⟩:=mem_filter.mp hr
        rcases primeDivProd hp hq (hR r hrR) hrD with rfl | rfl
        · exact (hn hrR).elim
        · simp)
      _=1:=card_singleton _
  · calc
      _ ≤ ({p}:Finset ℕ).card:=card_le_card (by
        intro r hr
        obtain ⟨hrR,hrD⟩:=mem_filter.mp hr
        rcases primeDivProd hp hq (hR r hrR) hrD with rfl | rfl
        · simp
        · exact (hn hrR).elim)
      _=1:=card_singleton _
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem zero_left {R:Finset ℕ} (hR:∀ p ∈ R,p.Prime) {q:ℕ}
    (hq:q.Prime) (hn:q ∉ R):dividesAmong R q=0:=by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro r hr
  obtain ⟨hrR,hrD⟩:=mem_filter.mp hr
  exact hn ((Nat.prime_dvd_prime_iff_eq (hR r hrR) hq).mp hrD ▸ hrR)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem partition_card (x:ℕ) (B R:Finset ℕ) (hB:∀ p ∈ B,p.Prime)
    (hR:∀ p ∈ R,p.Prime) (hBR:Disjoint B R) :
    let P:=B ∪ R
    let w:=∏ p ∈ B,p
    (((Icc 1 x).filter (fun n => sig n=sig 6)).card:ℤ) ≤
      (pairIdx P x).card+oneBound w x R+∑ p ∈ B,zeroBound w (x/p) R:=by
  classical
  dsimp only
  let P:=B ∪ R
  let w:=∏ p ∈ B,p
  let T:=(Icc 1 x).filter (fun n => sig n=sig 6)
  let A:=(pairIdx P x).image (fun pq => pq.1*pq.2)
  let C:=(roughSet w x).filter (fun n => dividesAmong R n ≤ 1)
  let D:=B.biUnion (fun p => singlePart w x p R)
  have dis:=Finset.disjoint_left.mp hBR
  have hRC:∀ p ∈ R,p.Coprime w:=fun p hp => coprime_wheel hB (hR p hp) (fun h => dis h hp)
  have single {p q:ℕ} (hp:p ∈ B) (hq:q.Prime) (hqn:q ∉ P)
      (hpx:p*q ≤ x):p*q ∈ D:=by
    have hb:q ∉ B:=fun h => hqn (mem_union_left R h)
    have hr:q ∉ R:=fun h => hqn (mem_union_right B h)
    have hx:q ≤ x/p:=(Nat.le_div_iff_mul_le (hB p hp).pos).mpr (by simpa [mul_comm] using hpx)
    exact mem_biUnion.mpr ⟨p,hp,mem_image.mpr ⟨q,mem_filter.mpr
      ⟨roughMem.mpr ⟨hq.pos,hx,coprime_wheel hB hq hb⟩,zero_left hR hq hr⟩,rfl⟩⟩
  have hsub:T ⊆ A ∪ C ∪ D:=by
    intro n hn
    obtain ⟨ht,hs⟩:=mem_filter.mp hn
    obtain ⟨h0,hx⟩:=mem_Icc.mp ht
    obtain ⟨p,q,hp,hq,hlt,rfl⟩:=sig_semiprime (by omega) hs
    by_cases hpP:p ∈ P<;>by_cases hqP:q ∈ P
    · exact mem_union_left _ (mem_union_left _ (mem_image.mpr
        ⟨(p,q),mem_filter.mpr ⟨mem_product.mpr ⟨hpP,hqP⟩,hlt,hx⟩,rfl⟩))
    · by_cases hpB:p ∈ B
      · exact mem_union_right _ (single hpB hq hqP hx)
      · apply mem_union_left _; apply mem_union_right _; apply mem_filter.mpr
        have hqB:q ∉ B:=fun h => hqP (mem_union_left _ h)
        exact ⟨roughMem.mpr ⟨Nat.mul_pos hp.pos hq.pos,hx,
          Nat.coprime_mul_iff_left.mpr ⟨coprime_wheel hB hp hpB,coprime_wheel hB hq hqB⟩⟩,
          one_left hR hp hq (Or.inr fun h => hqP (mem_union_right _ h))⟩
    · by_cases hqB:q ∈ B
      · exact mem_union_right _ (by simpa [mul_comm] using single hqB hp hpP (by simpa [mul_comm] using hx))
      · apply mem_union_left _; apply mem_union_right _; apply mem_filter.mpr
        have hpB:p ∉ B:=fun h => hpP (mem_union_left _ h)
        exact ⟨roughMem.mpr ⟨Nat.mul_pos hp.pos hq.pos,hx,
          Nat.coprime_mul_iff_left.mpr ⟨coprime_wheel hB hp hpB,coprime_wheel hB hq hqB⟩⟩,
          one_left hR hp hq (Or.inl fun h => hpP (mem_union_right _ h))⟩
    · apply mem_union_left _; apply mem_union_right _; apply mem_filter.mpr
      have hpB:p ∉ B:=fun h => hpP (mem_union_left _ h)
      have hqB:q ∉ B:=fun h => hqP (mem_union_left _ h)
      exact ⟨roughMem.mpr ⟨Nat.mul_pos hp.pos hq.pos,hx,
        Nat.coprime_mul_iff_left.mpr ⟨coprime_wheel hB hp hpB,coprime_wheel hB hq hqB⟩⟩,
        one_left hR hp hq (Or.inl fun h => hpP (mem_union_right _ h))⟩
  have hT:T.card ≤ A.card+C.card+D.card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hA:A.card ≤ (pairIdx P x).card:=card_image_le
  have hC:(C.card:ℤ) ≤ oneBound w x R:=oneBound_sound R hR hRC
  have hD₁:D.card ≤ ∑ p ∈ B,(singlePart w x p R).card:=card_biUnion_le
  have hD:(D.card:ℤ) ≤ ∑ p ∈ B,zeroBound w (x/p) R:=by
    have hc:(D.card:ℤ) ≤ ∑ p ∈ B,((singlePart w x p R).card:ℤ):=by exact_mod_cast hD₁
    apply hc.trans
    apply sum_le_sum
    intro p _
    exact (by exact_mod_cast (card_image_le (s:=(roughSet w (x/p)).filter (fun n => dividesAmong R n=0))
      (f:=(p*·))):((singlePart w x p R).card:ℤ) ≤ _).trans (zeroBound_sound R hR hRC)
  change (T.card:ℤ) ≤ (pairIdx P x).card+oneBound w x R+∑ p ∈ B,zeroBound w (x/p) R
  have hT':(T.card:ℤ) ≤ A.card+C.card+D.card:=by exact_mod_cast hT
  have hA':(A.card:ℤ) ≤ (pairIdx P x).card:=by exact_mod_cast hA
  linarith
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem sumOfLists (R:List ℕ) (hR:R.Nodup) {M:Type*} [AddCommMonoid M]
    (f:ℕ→M) (k:ℕ) :
    ∑ S ∈ R.toFinset.powersetCard k,f (∏ p ∈ S,p) =
      ((R.sublistsLen k).map (fun S => f S.prod)).sum:=by
  have hval:R.toFinset.val=(R:Multiset ℕ):=by rw [List.toFinset_val,List.dedup_eq_self.mpr hR]
  unfold Finset.sum
  rw [show (fun S:Finset ℕ => f (∏ p ∈ S,p))=(fun s:Multiset ℕ => f s.prod) ∘ Finset.val by
      funext S; exact congrArg f (Finset.prod_val S).symm,
    ← Multiset.map_map,Finset.map_val_val_powersetCard,hval,Multiset.powersetCard_coe]
  simp [List.map_map,Function.comp_def]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def ds (R:List ℕ) (k:ℕ):List ℕ:=(R.sublistsLen k).map List.prod
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def positiveRail (B R:List ℕ):List ℕ :=
  [1] ++ ds R 3 ++ ds R 3 ++ B ++ B.flatMap (fun p => (ds R 2).map (p*·))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def negativeRail (B R:List ℕ):List ℕ :=
  ds R 2 ++ B.flatMap (fun p => R.map (p*·))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def roughEval (w x d:ℕ):ℤ:=(zRC w (x/d):ℤ)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def listEval {A:Type*} [AddMonoid A] (l:List ℕ) (f:ℕ→A):A:=(l.map f).sum
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem listEval_flatMap (l:List ℕ) (g:ℕ→List ℕ) (f:ℕ→ℤ) :
    listEval (l.flatMap g) f=(l.map (fun p => listEval (g p) f)).sum:=by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [listEval,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at *; rw [ih]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem listEval_append (a b:List ℕ) (f:ℕ→ℤ) :
    listEval (a ++ b) f=listEval a f+listEval b f:=by
  simp [listEval]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem railOrigin (B R:List ℕ) (hB:B.Nodup) (hR:R.Nodup) (w x:ℕ) :
    oneBound w x R.toFinset+∑ p ∈ B.toFinset,zeroBound w (x/p) R.toFinset =
      listEval (positiveRail B R) (roughEval w x) - listEval (negativeRail B R) (roughEval w x):=by
  have hz (p:ℕ) :
      zeroBound w (x/p) R.toFinset=roughEval w x p - listEval (R.map (p*·)) (roughEval w x) +
        listEval ((ds R 2).map (p*·)) (roughEval w x):=by
    rw [zeroBound,sumOfLists R hR (fun d => ((zRC w (x/p/d):ℕ):ℤ)) 1,sumOfLists R hR (fun d => ((zRC w (x/p/d):ℕ):ℤ)) 2]
    simp [ds,listEval,roughEval,List.sublistsLen_one,List.map_map,Function.comp_def,Nat.div_div_eq_div_mul]
  simp_rw [hz]
  rw [sum_add_distrib,sum_sub_distrib,oneBound,sumOfLists R hR (fun d => ((zRC w (x/d):ℕ):ℤ)) 2,sumOfLists R hR (fun d => ((zRC w (x/d):ℕ):ℤ)) 3]
  simp only [positiveRail,negativeRail,listEval_append,listEval_flatMap,List.sum_toFinset _ hB]
  simp only [listEval,roughEval,Nat.div_one,ds,List.map_map,Function.comp_def,List.map_singleton,List.sum_singleton]
  unfold roughEval
  ring
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def lnEval {A:Type*} [AddMonoid A] (l:List ℕ) (f:ℕ→A):A:=(l.map f).sum
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem lnEval_flat {A:Type*} [AddMonoid A] (B:List ℕ) (g:ℕ→List ℕ) (f:ℕ→A) :
    lnEval (B.flatMap g) f=(B.map fun p => lnEval (g p) f).sum:=by
  induction B with
  | nil => rfl
  | cons p B ih => simp only [lnEval,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at *; rw [ih]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def invN (d:ℕ):ℚ:=(d:ℚ)⁻¹
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem invN_mul (p d:ℕ):invN (p*d)=invN p*invN d:=by
  simp [invN,mul_inv_rev,mul_comm]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem scale_eval (l:List ℕ) (z:ℚ) (f:ℕ→ℚ) :
    lnEval l (fun d => z*f d)=z*lnEval l f:=by
  induction l with
  | nil => simp [lnEval]
  | cons d l ih => simp only [lnEval,List.map_cons,List.sum_cons] at *; rw [ih,mul_add]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem inner_inv (l:List ℕ) (p:ℕ) :
    lnEval (l.map (p*·)) invN=invN p*lnEval l invN:=by
  simpa only [lnEval,List.map_map,Function.comp_def,invN_mul] using scale_eval l (invN p) invN
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem flat_inv (B l:List ℕ) :
    lnEval (B.flatMap fun p => l.map (p*·)) invN=lnEval B invN*lnEval l invN:=by
  rw [lnEval_flat]
  simp_rw [inner_inv,mul_comm _ (lnEval l invN)]
  simpa only [lnEval] using scale_eval B (lnEval l invN) invN
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def eN (R:List ℕ) (k:ℕ):ℚ:=lnEval (ds R k) invN
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem eN_zero (R:List ℕ):eN R 0=1:=by
  simp [eN,lnEval,ds,List.sublistsLen_zero,invN]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem eN_succ_cons (p:ℕ) (R:List ℕ) (k:ℕ) :
    eN (p::R) (k+1)=eN R (k+1)+invN p*eN R k:=by
  unfold eN ds
  rw [List.sublistsLen_succ_cons,List.map_append]
  simp only [lnEval,List.map_append,List.sum_append,List.map_map,Function.comp_def,List.prod_cons,invN_mul]
  simpa only [lnEval,List.map_map,Function.comp_def] using
    congrArg (_+·) (scale_eval ((R.sublistsLen k).map List.prod) (invN p) invN)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def moments (R:List ℕ):ℚ × ℚ × ℚ :=
  match R with
  | [] => (0,0,0)
  | p::rest => let (s,t,u):=moments rest; (s+invN p,t+invN p*s,u+invN p*t)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem moments_correct (R:List ℕ) :
    moments R=(eN R 1,eN R 2,eN R 3):=by
  induction R with
  | nil => rfl
  | cons p R ih => simp only [moments,ih,eN_succ_cons,eN_zero,mul_one]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem eN_one (R:List ℕ):eN R 1=lnEval R invN:=by
  simp [eN,ds,List.sublistsLen_one,lnEval,List.map_map,Function.comp_def]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem rail_inv (B R:List ℕ) :
    lnEval (positiveRail B R) invN - lnEval (negativeRail B R) invN =
      1+2*eN R 3+lnEval B invN*(1 - eN R 1+eN R 2) - eN R 2:=by
  unfold positiveRail negativeRail
  simp only [lnEval,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,invN]
  have he (l:List ℕ):=flat_inv B l
  simp only [lnEval,invN] at he
  rw [he,he,eN_one]
  unfold eN lnEval invN
  norm_num
  ring
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem pair_upper (P:Finset ℕ) (x:ℕ):(pairIdx P x).card ≤ P.card.choose 2:=by
  rw [← card_powersetCard]
  apply card_le_card_of_injOn (fun pq => ({pq.1,pq.2}:Finset ℕ))
  · intro a ha
    obtain ⟨hp,hq⟩:=mem_product.mp (mem_filter.mp ha).1
    have hl:=(mem_filter.mp ha).2.1
    exact mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hp,singleton_subset_iff.mpr hq⟩,by simp [Nat.ne_of_lt hl]⟩
  · intro a ha b hb he
    change ({a.1,a.2}:Finset ℕ)={b.1,b.2} at he
    have ha':=(mem_filter.mp ha).2.1
    have hb':=(mem_filter.mp hb).2.1
    have hac:a.1=b.1 ∨ a.1=b.2:=by
      have hm:a.1 ∈ ({b.1,b.2}:Finset ℕ):=he ▸ (by simp:a.1 ∈ ({a.1,a.2}:Finset ℕ))
      simpa using hm
    have hbc:b.1=a.1 ∨ b.1=a.2:=by
      have hm:b.1 ∈ ({a.1,a.2}:Finset ℕ):=he.symm ▸ (by simp:b.1 ∈ ({b.1,b.2}:Finset ℕ))
      simpa using hm
    have hdc:a.2=b.1 ∨ a.2=b.2:=by
      have hm:a.2 ∈ ({b.1,b.2}:Finset ℕ):=he ▸ (by simp:a.2 ∈ ({a.1,a.2}:Finset ℕ))
      simpa using hm
    exact Prod.ext_iff.mpr ⟨by omega,by omega⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem periodic_discrepancy (f:ℕ→ℕ) {w v:ℕ} (hw:0 < w) (lo hi:ℤ)
    (period:∀ x,f x=x/w*v+f (x%w))
    (H:∀ r < w,lo ≤ (w:ℤ)*f r - (v:ℤ)*r∧(w:ℤ)*f r - (v:ℤ)*r ≤ hi)
    (x:ℕ):lo ≤ (w:ℤ)*f x - (v:ℤ)*x∧(w:ℤ)*f x - (v:ℤ)*x ≤ hi:=by
  have hm:=Nat.mod_add_div x w
  have hm':(x%w:ℕ)+w*(x/w)=x:=hm
  have hh:((x%w:ℕ):ℤ)+(w:ℤ)*((x/w:ℕ):ℤ)=x:=by exact_mod_cast hm'
  have he:(w:ℤ)*f x - (v:ℤ)*x=(w:ℤ)*f (x%w) - (v:ℤ)*(x%w:ℕ):=by
    rw [period x]
    push_cast only [Nat.cast_add,Nat.cast_mul]
    linear_combination v*hh
  rw [he]
  exact H _ (Nat.mod_lt _ hw)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def coeff (v w x d:ℕ):ℚ:=(v:ℚ)*x/(w*d)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem quotient_linear (f:ℕ→ℕ) {w v x d:ℕ} (hw:0 < w) (hd:0 < d)
    (lo hi:ℤ) (H:∀ t,lo ≤ (w:ℤ)*f t - (v:ℤ)*t∧(w:ℤ)*f t - (v:ℤ)*t ≤ hi) :
    coeff v w x d+((lo:ℚ) - v)/w ≤ (f (x/d):ℚ) ∧
      (f (x/d):ℚ) ≤ coeff v w x d+(hi:ℚ)/w:=by
  have wq:(0:ℚ) < w:=by exact_mod_cast hw
  have dq:(0:ℚ) < d:=by exact_mod_cast hd
  have vq:(0:ℚ) ≤ v:=by positivity
  have hdiv:((x/d:ℕ):ℚ) ≤ (x:ℚ)/d:=by
    apply (le_div_iff₀ dq).2
    exact_mod_cast Nat.div_mul_le_self x d
  have hdiv':(x:ℚ)/d - 1 ≤ ((x/d:ℕ):ℚ):=by
    rw [sub_le_iff_le_add,div_le_iff₀ dq]
    exact_mod_cast (show x ≤ (x/d+1)*d by simpa [Nat.mul_comm] using (Nat.lt_mul_div_succ x hd).le)
  have hh:=H (x/d)
  have hlo:(lo:ℚ) ≤ (w:ℚ)*f (x/d) - (v:ℚ)*(x/d:ℕ):=by exact_mod_cast hh.1
  have hhi:(w:ℚ)*f (x/d) - (v:ℚ)*(x/d:ℕ) ≤ (hi:ℚ):=by exact_mod_cast hh.2
  have hfactor:coeff v w x d=(v:ℚ)*((x:ℚ)/d)/w:=by
    unfold coeff; push_cast; ring
  rw [hfactor,←add_div,←add_div]
  constructor
  · apply (div_le_iff₀ wq).2
    have hl:=mul_le_mul_of_nonneg_left hdiv' vq
    linarith
  · apply (le_div_iff₀ wq).2
    have hu:=mul_le_mul_of_nonneg_left hdiv vq
    linarith
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem railsLinear {α β:Type*} (P:Finset α) (M:Finset β)
    (p:α→ℕ) (m:β→ℕ) (f:ℕ→ℕ) {w v x:ℕ} (hw:0 < w)
    (hp:∀ i ∈ P,0 < p i) (hm:∀ i ∈ M,0 < m i) (lo hi:ℤ)
    (H:∀ t,lo ≤ (w:ℤ)*f t - (v:ℤ)*t∧(w:ℤ)*f t - (v:ℤ)*t ≤ hi) :
    (∑ i ∈ P,(f (x/p i):ℚ)) - (∑ i ∈ M,(f (x/m i):ℚ)) ≤
      (∑ i ∈ P,coeff v w x (p i)) - (∑ i ∈ M,coeff v w x (m i)) +
        ((P.card:ℚ)*hi - (M.card:ℚ)*((lo:ℚ)-v))/w:=by
  have hp':=sum_le_sum (s:=P) (fun i hi' => (quotient_linear f (x:=x) hw (hp i hi') lo hi H).2)
  have hm':=sum_le_sum (s:=M) (fun i hi' => (quotient_linear f (x:=x) hw (hm i hi') lo hi H).1)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hp' hm'
  rw [sub_div,mul_div_assoc,mul_div_assoc]
  linarith
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem coeff_eq (w v x d:ℕ):coeff v w x d=((v:ℚ)*x/w)*invN d:=by
  simp [coeff,invN,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_left_comm,mul_comm]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem railLength (B R:List ℕ) :
    (positiveRail B R).length=1+R.length.choose 3+R.length.choose 3+B.length+B.length*R.length.choose 2 ∧
    (negativeRail B R).length=R.length.choose 2+B.length*R.length:=by
  have h (l:List ℕ):(B.flatMap (fun p => l.map (p*·))).length=B.length*l.length:=by
    induction B with
    | nil => simp
    | cons p B ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  simp [positiveRail,negativeRail,ds,h,List.length_sublistsLen]<;>omega
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem dsPos (R:List ℕ) (hR:∀ p ∈ R,0 < p) (k:ℕ) :
    ∀ d ∈ ds R k,0 < d:=by
  intro d hd
  rcases List.mem_map.mp hd with ⟨l,hl,rfl⟩
  exact List.prod_pos fun p hp => hR p ((List.mem_sublistsLen.mp hl).1.subset hp)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem railsPos (B R:List ℕ) (hB:∀ p ∈ B,0 < p) (hR:∀ p ∈ R,0 < p) :
    (∀ p ∈ positiveRail B R,0 < p)∧(∀ p ∈ negativeRail B R,0 < p):=by
  have h (l:List ℕ) (hl:∀ d ∈ l,0 < d) :
      ∀ p ∈ B.flatMap (fun q => l.map (q*·)),0 < p:=by
    intro p hp
    obtain ⟨q,hq,hp⟩:=List.mem_flatMap.mp hp
    obtain ⟨d,hd,rfl⟩:=List.mem_map.mp hp
    exact Nat.mul_pos (hB q hq) (hl d hd)
  constructor<;>intro p hp
  · simp only [positiveRail,List.mem_append,List.mem_singleton] at hp
    rcases hp with ((((rfl | hp) | hp) | hp) | hp)
    · decide
    · exact dsPos R hR _ _ hp
    · exact dsPos R hR _ _ hp
    · exact hB p hp
    · exact h _ (dsPos R hR _) p hp
  · rcases List.mem_append.mp hp with hp | hp
    · exact dsPos R hR _ _ hp
    · exact h _ hR p hp
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem listLinear (l:List ℕ) (hp:∀ p ∈ l,0 < p) (f:ℕ→ℕ) {w v x:ℕ} (hw:0 < w)
    (lo hi:ℤ) (H:∀ t,lo ≤ (w:ℤ)*f t-(v:ℤ)*t∧(w:ℤ)*f t-(v:ℤ)*t ≤ hi) :
    ((v:ℚ)*x/w)*lnEval l invN+(l.length:ℚ)*(((lo:ℚ)-v)/w) ≤ lnEval l (fun d => (f (x/d):ℚ)) ∧
    lnEval l (fun d => (f (x/d):ℚ)) ≤ ((v:ℚ)*x/w)*lnEval l invN+(l.length:ℚ)*((hi:ℚ)/w):=by
  induction l with
  | nil => simp [lnEval]
  | cons d l ih =>
    have hb:=quotient_linear f (x:=x) hw (hp d (by simp)) lo hi H
    rw [coeff_eq] at hb
    have hl:=ih fun p hm => hp p (List.mem_cons_of_mem _ hm)
    unfold lnEval at hl
    simp only [lnEval,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,mul_add,add_mul]
    exact ⟨by linarith [hb.1,hl.1],by linarith [hb.2,hl.2]⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem int_eval_cast (l:List ℕ) (f:ℕ→ℤ) :
    ((lnEval l f:ℤ):ℚ)=lnEval l (fun d => (f d:ℚ)):=by
  induction l with
  | nil => simp [lnEval]
  | cons d l ih => simp only [lnEval,List.map_cons,List.sum_cons,Int.cast_add] at *; rw [ih]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem railLinearList (P N:List ℕ) (hp:∀ p ∈ P,0 < p) (hn:∀ p ∈ N,0 < p)
    (f:ℕ→ℕ) {w v x:ℕ} (hw:0 < w) (lo hi:ℤ)
    (H:∀ t,lo ≤ (w:ℤ)*f t-(v:ℤ)*t∧(w:ℤ)*f t-(v:ℤ)*t ≤ hi) :
    ((lnEval P (fun d => (f (x/d):ℤ)) - lnEval N (fun d => (f (x/d):ℤ)):ℤ):ℚ) ≤
      ((v:ℚ)*x/w)*(lnEval P invN - lnEval N invN) +
      (P.length:ℚ)*((hi:ℚ)/w) - (N.length:ℚ)*(((lo:ℚ)-v)/w):=by
  have hp:=(listLinear P hp f (x:=x) hw lo hi H).2
  have hn:=(listLinear N hn f (x:=x) hw lo hi H).1
  push_cast only [Int.cast_sub,int_eval_cast,Int.cast_natCast]
  rw [mul_sub]
  linarith
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def smallB:List ℕ:=[2,3,5,7,11,13]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def smallR:List ℕ:=[17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem coeffGround :
  (5760:ℚ)/30030*(1+2*(moments smallR).2.2+lnEval smallB invN *
     (1 - (moments smallR).1+(moments smallR).2.1) - (moments smallR).2.1) ≤ 307301478072/10^12:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem countRailGround :
    (positiveRail smallB smallR).length=75291∧(negativeRail smallB smallR).length=2065:=by
  obtain ⟨hp,hn⟩:=railLength smallB smallR
  rw [hp,hn]
  decide
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem linear_ground (x:ℕ) (hx:32575034 ≤ x) :
    (95:ℚ)*((307301478072/10^12)*x+276773236/1001) ≤ 30*x:=by
  have h:(32575034:ℚ) ≤ x:=by exact_mod_cast hx
  linarith
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem rough_add (w x:ℕ):zRC w (w+x)=zRC w w+zRC w x:=by
  have he:roughSet w (w+x)=roughSet w w ∪ (roughSet w x).image (w+·):=by
    ext n; simp only [roughMem,mem_union,mem_image]
    constructor
    · rintro ⟨hn,hb,hc⟩
      by_cases hh:n ≤ w
      · exact Or.inl ⟨hn,hh,hc⟩
      · apply Or.inr
        refine ⟨n-w,⟨by omega,by omega,?_⟩,by omega⟩
        exact Nat.coprime_add_self_left.mp (show (n-w+w).Coprime w by simpa [Nat.sub_add_cancel (by omega:w ≤ n)] using hc)
    · rintro (⟨hn,hb,hc⟩ | ⟨k,hk,rfl⟩)
      · exact ⟨hn,by omega,hc⟩
      · obtain ⟨hp,hq,hw⟩:=hk
        exact ⟨by omega,by omega,by simpa [add_comm] using Nat.coprime_add_self_left.mpr hw⟩
  have hd:Disjoint (roughSet w w) ((roughSet w x).image (w+·)):=by
    apply disjoint_left.mpr
    intro n ha hb
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hb
    have:=(roughMem.mp hk).1
    have:=(roughMem.mp ha).2.1
    omega
  unfold zRC
  rw [he,card_union_of_disjoint hd,card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem rough_period (w x:ℕ) (_hw:0 < w) :
    zRC w x=x / w*zRC w w+zRC w (x%w):=by
  suffices hh:∀ q r:ℕ,zRC w (q*w+r)=q*zRC w w+zRC w r by
    have hx:x/w*w+x%w=x:=by simpa [Nat.mul_comm,Nat.add_comm] using (Nat.mod_add_div x w)
    conv_lhs => rw [← hx]
    exact hh _ _
  intro q r
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show (q+1)*w+r=w+(q*w+r) by ring,rough_add,ih]
    ring
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem rough_succ (w x:ℕ):zRC w (x+1)=zRC w x+(if (x+1).Coprime w then 1 else 0):=by
  have hn:x+1 ∉ roughSet w x:=fun h => (Nat.not_succ_le_self x) (roughMem.mp h).2.1
  split_ifs with hc
  · have hs:roughSet w (x+1)=insert (x+1) (roughSet w x):=by
      ext i; simp only [roughMem,mem_insert]
      constructor
      · rintro ⟨h0,h1,h2⟩
        by_cases hi:i=x+1
        · exact Or.inl hi
        · exact Or.inr ⟨h0,by omega,h2⟩
      · rintro (rfl | ⟨h0,h1,h2⟩)
        · exact ⟨by omega,le_rfl,hc⟩
        · exact ⟨h0,by omega,h2⟩
    unfold zRC
    rw [hs,card_insert_of_notMem hn]
  · have hs:roughSet w (x+1)=roughSet w x:=by
      ext i; simp only [roughMem]
      constructor
      · rintro ⟨h0,h1,h2⟩
        by_cases hi:i=x+1
        · exact False.elim (hc (hi ▸ h2))
        · exact ⟨h0,by omega,h2⟩
      · rintro ⟨h0,h1,h2⟩
        exact ⟨h0,by omega,h2⟩
    simp [zRC,hs]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem rough_zero (w:ℕ):zRC w 0=0:=by
  have hs:roughSet w 0=∅:=by
    ext x; simp only [roughMem,Finset.notMem_empty,iff_false]
    omega
  simp [zRC,hs]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem rough_wheel13 (x:ℕ):zRC 30030 x=zRC 2310 x - zRC 2310 (x/13):=by
  have hn (n:ℕ):n.Coprime 30030 ↔ n.Coprime 2310∧¬ 13 ∣ n:=by
    rw [show (30030:ℕ)=2310*13 by decide,Nat.coprime_mul_iff_right]
    have hp:Nat.Prime 13:=by decide
    rw [Nat.coprime_comm (n:=n) (m:=13),hp.coprime_iff_not_dvd]
  have he:roughSet 30030 x=(roughSet 2310 x).filter (fun n => ¬ 13 ∣ n):=by
    ext n; simp [roughMem,hn,and_assoc]
  have hsplit:=card_filter_add_card_filter_not (s:=roughSet 2310 x) (p:=fun n => 13 ∣ n)
  change ((roughSet 2310 x).filter (fun n => 13 ∣ n)).card+_=zRC 2310 x at hsplit
  rw [rough_count_dvd (by decide:0 < 13) (by decide:(13:ℕ).Coprime 2310)] at hsplit
  unfold zRC at *
  rw [he]
  omega
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def tbl:Nat:=0x3c1dfeff7fbfdfeff7fbfdfeff7fbfdeef77bbdddeef73b9dcee76fb7dbedf6fb7daed767b3d9ecf67b3d8ec763b1d7ebf5badd6eb757abd5eaf57abd4ea753a9d4ea74fa7d2e974ba5d2e9747a3d1e8f43a1cfe7f3f9fcfe7f3b9dcee77379bcde6f379bcce673399cce673399cbe5f2f97cae572793c9e4f2391c7e3f1f8fc6e371b8dc6e371b8dc6e371b8dc6e37178bc5e2f1389c4e271389c3e1f0b85c2e170b85c2e170b85c1e0f0381c0e070381bfdfeff7fbfdfefb7dbedf6f77bbcde6f379bbddeef77bbddeeb75b9dcee773b9dcee773b9dcee371b7dbedf6fb6db6d76bb5daed76bb5daed76bb5daed369b4da6d369b4da6d369b3d9ecb65b2d96c763b0d86c361afd7ebf5fafd7ebb5dadd6eb75badd6eb359acd66af57abd5eaf57aad56ab55aad56a753a9d4ea753a8d469f4fa7d3e9f4fa6d369b4da5d2e9349a4d269349a3d1e8f47a2d168b45a2d168743a1d0e8743a1d0e8341a0d067f3f9ecf67b3d9dcee773b9dcee73399cce673399cce66f379bcde6f379acd66b359acd66b359acd6673398cc6633197cbe5f2f97cbe5b2d95cae572b95cae532994ca6532993c9e4f2792c96472391c8e432190c8643218fc7e3b1d8ec763b1d8dc6e371b8cc662f178bc5e2f178ac562b158ac562b158ac56271388c46231188c46231188c461f0f86c361b0d85c2e130984c260f0783c1e0f0782c160b0582c160b0581c0e070380c05feff7fbfdfafd7ebf5fafd7ebf5fafd7ebf5f6fb7cbe5f2f97cbe5eef77bbddeaf579bcde6f379bcde2f178bc5deef77bbddeef76bb5daed76bb5daed76bb5daed75badd2e974ba5cee772b95cae571b8dc6e371b8dc6e370b85c2e170b85bedf6fb7dbadd6eb75badd6db6db2d96cb65aed76bb5daed76ab55a6d369b4da6d368b45a2d168b45a2d168b459ecf66b359acd65b2d96cb65b2d92c963b1d8ec763b1d8ac562b1586c360b0582c15fafd7abd5eaf57abd5eaf57abd5daed72b95cae572b95cae572b95badd6ab55aad566b359acd66b358ac562b158ac55eaf56ab55aad56ab556ab55aad56ab54aa552a953a9d4ea753a9d4aa552a954aa551a8d42a150a8542a14fa7d3e9f4ea75369b4da6d369b4ca6532994ba5d2e974ba5d2a954aa552a954aa55269349a4d229147a3d1e8f47a3d1a8d46a35168b45a2d168b45a2d128944a25128943a1d0e8742a150a8542a15068340a0502813f9fcfe7f3f9fcfa7d3e9f4fa7d3e9f4f67b3d9ecf67b3c9e4f2793b9dcea753a9d4ea753a9d4ea75399cce271389c4e271379bcde6f369b4d66b359acd2693399cce673399cce673399cca653198cc6633198cc6633198cc2612f97cbe5f2e974b65b2d96cb2592c964b2592c964ae572b95cae572a954aa552994ca251289449e4f2793c9e4f269349a4d26934964b249249249249248e472391c8a45229148a452291486432190c82412090482411f8fc7e3f1f8fc7e3f1e8f47a3d1d8ec72391c8e46e371a8d46a35198cc6633198cc6633188c46231188c45e2f178bc5a2d168b45a2d158ac562b158ac5229148a452291389c4a25128944a251188c46231188c4221108843e1f0e8743a1d0d86c361b0d86c32190b85c2e170b85c2a150a85426130884422110783c1a0d068341a0d068341a0d0582c12090482412090482412090381c0a05028140a050180c060300804020100803fdfefe7f3f9fcfe7f3f5fafd7ebf1f8fb7dbedf6fa7d3e9f4fa7d3e5f2f97cbe5f2f87c3e1f0f87c3e1f0f77bbddeef67b3d5eaf57abd5eaf47a3d1e8f47a3d1e8f47a3cde6f379bcde6f379bc9e4f2793c5e2f0783c1e0ef77bb9dcee773b5daed76bb5daed76bb1d8ec763b1d8ec763b1d8eb75badd6eb75ba9d4e974ba5d2e8743a1d0e8743a1d0e773b9dcee773b99cce673399cce572b95cae47238dc6e371b89c4e271389c4e170b81c0e070381c0df6fb7dbede6f379bcde6f375badc6e371b8dc6e371b8dc6e36db6da6d369b4da6d369b4da6d365b2d86c361b0d76bb59acd66b355aad56ab55aad46a34da6d369b4da6d269349a4d168b41a0d06833d9ecf67b3d9ece673399cce673359acc6633198cc6632d96cb65b2d96ca6532994ca6532592c964b2190c86432190c763b1d8ec763b1d8ec6633198cc562b1188c46230d86c26130984c160b0582c160b0582c06030180c0602fd7ebf5faf97cbe5f2f97cbe5f2f57abd5eaf178bc5e2f178bb5dae974ba5d2e974b95cae572b95cae170b85c2dd6eb65b2d96cb55aad56ab55aad168b45a2d168b45a2cd66b359ac964b158ac562b0582bd5eaf57abd5eaf57abd5eae572b55aad56ab55aad56ab55aac562ad56ab55aa954a954aa552a8542a150a85429d4ea6532994ca6532994ca6532954aa45229148a351a8d46a351a8944a25128944a25128542a150a8542a050281409f4fa793c9e4f2793c9d4ea753a9c4e271389c4e26d369b4da6d369b4da69349a4d26532994ca6532984c25d2e974ba592c964b2592c964b2552a954aa552a944a251289349a4d269349a49249148a4522904824120904823d1e8e472391c8e472351a8d46a351a8c46231188b45a2d168b45a29148a45229148944a21108844221108743a1d0e8743a190c86432150a844221108844221108844220d068241209048241209048241205028040201007f3f9f8fc7e3f1f4fa7d3e9f4fa7c3e1ecf67b3d9ecf67a3d1e8f4793c9e0f0783c1e0f0783c1e0f0773b9dcee773b9d8ec753a9d4ea753a9d0e8743a1cce672391c8e472391c4e271389c0e070381c0e06f379bcde6f379bcde6e371b8dc6d369b0d86c361acd66a351a8d46a351a8d46a351a8d469349a4d269349a0d0683419cce673399cce6633194ca6532990c86432190c86331988c46231188c46231188c46231184c26130980c05f2f97cbe5e2f178bc5e2f178bc5d2e974ba5d2e970b85c2e16cb65a2d168b4592c960b0582c160b0582c160b0572b958ac562b158ac562b158ac552a954aa552a950a8532994ca65229148a45229144a25028140a0502813c9e4f279389c4d269349a4c26130984c2612c964b2592c964a251249249249249248241209047239188c46231188c46231188c45229148a452291088442211088442210c86432190c8642211088441209008040200fc7e3f1f8fc7e3f1f8f87c3e1f0f87c3d1e8f47a3c1e0f0783c1e0ec763a1d0e874391c8e472391c8e070371b8dc6e371b8d86c361b0d86c351a8d46a351a8d068341a0cc6633198cc6632190c46231188c46230180c0602f178b85c2e170b45a2c160b0582c160b0582c160ac562b158ac562b158ac562b158a85429148a452281409c4e271389c4e271389c4e26130944a25128944a241209048231188844221108442211088442201008040201007c3e1e0f0783c1e0f0783c1e0f0743a1c0e070381c0e06c361b0d868341a0d068341a0d068341a0d06834190c86432180c05c2e170b8582c150a8542a140a05028140a05028130984c26130984824120904422110884422100803c1e0f078381c0e070381c0d06830180c06030180b0582c160b05828140a0502412080402010070381c0e07038180c05028140a050281008040200c0602010080401008040201008040201008040200
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def packed (x:ℕ):ℕ:=((tbl>>>(9*x))%512)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def stepCheck (n:ℕ):Prop:=packed (n+1)=packed n+(if (n+1).Coprime 2310 then 1 else 0)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
instance (n:ℕ):Decidable (stepCheck n):=inferInstanceAs (Decidable (_=_))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def checkRows (base len:ℕ):Bool :=
  (List.range len).all fun i => decide (stepCheck (base+i))
set_option maxHeartbeats 0 in
theorem block0:checkRows 0 64=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem blockHi:checkRows 2245 64=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem blockFull:checkRows 0 2309=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem steps {n:ℕ} (h:n < 2309):stepCheck n:=by
  have b:=List.all_eq_true.mp blockFull n (List.mem_range.mpr h)
  exact of_decide_eq_true (by simpa using b)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem packed_correct {n:ℕ} (hn:n < 2310):packed n=zRC 2310 n:=by
  induction n with
  | zero => rw [rough_zero]; decide +kernel
  | succ n ih =>
    rw [rough_succ,← ih (by omega)]
    exact steps (by omega)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem r5_period (x:ℕ):zRC 2310 x =
    x / 2310*480+packed (x%2310):=by
  rw [rough_period _ _ (by decide),packed_correct (Nat.mod_lt _ (by decide))]
  have t:=rough_succ 2310 2309
  rw [← packed_correct (by decide:2309 < 2310)] at t
  rw [show zRC 2310 2310=480 from t.trans (by decide +kernel)]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def evalR5 (x:ℕ):=x / 2310*480+packed (x%2310)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def evalR6 (x:ℕ):=evalR5 x - evalR5 (x/13)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem evalR6_eq (x:ℕ):evalR6 x=zRC 30030 x:=by
  simp only [evalR6,evalR5,rough_wheel13,r5_period]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def weightedRun (x:ℕ) (ds:List (ℕ × ℕ)):ℕ :=
  ds.foldl (fun acc (d,c) => if d ≤ x then acc+c*evalR6 (x/d) else acc) 0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def dOK (n:ℕ):Prop :=
  let e:ℤ:=30030*(evalR6 n:ℤ) - 5760*(n:ℤ)
  (-100770:ℤ) ≤ e∧e ≤ 106530
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
instance (n:ℕ):Decidable (dOK n):=inferInstanceAs (Decidable (_∧_))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def dRows (base len:ℕ):Bool:=(List.range len).all fun i => decide (dOK (base+i))
set_option maxHeartbeats 0 in
theorem dBlock0:dRows 0 1024=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dBlock1:dRows 1024 1024=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dBlock2:dRows 2048 1024=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dBlock3:dRows 3072 1024=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dBlock4:dRows 4096 1024=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dBlock5:dRows 5120 1024=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dBlock6:dRows 6144 1024=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dBlock7:dRows 7168 1024=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dBlock8:dRows 8192 1024=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dBlock9:dRows 9216 1024=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dBlock10:dRows 10240 1024=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dBlock11:dRows 11264 1024=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dBlock12:dRows 12288 1024=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dBlock13:dRows 13312 1024=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dBlock14:dRows 14336 1024=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dBlock15:dRows 15360 1024=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dBlock16:dRows 16384 1024=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dBlock17:dRows 17408 1024=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dBlock18:dRows 18432 1024=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dBlock19:dRows 19456 1024=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dBlock20:dRows 20480 1024=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dBlock21:dRows 21504 1024=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dBlock22:dRows 22528 1024=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dBlock23:dRows 23552 1024=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dBlock24:dRows 24576 1024=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dBlock25:dRows 25600 1024=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dBlock26:dRows 26624 1024=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dBlock27:dRows 27648 1024=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dBlock28:dRows 28672 1024=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dBlock29:dRows 29696 334=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem dSlice {base len n:ℕ} (h:dRows base len=true)
    (ha:base ≤ n) (hb:n < base+len):dOK n:=by
  have hz:n-base < len:=by omega
  have hh:=List.all_eq_true.mp h (n-base) (List.mem_range.mpr hz)
  have he:base+(n-base)=n:=by omega
  exact of_decide_eq_true (by simpa only [he] using hh)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem dSmall {n:ℕ} (hn:n < 30030):dOK n:=by
  by_cases h0:n < 1024
  · exact dSlice dBlock0 (by omega) h0
  by_cases h1:n < 2048
  · exact dSlice dBlock1 (by omega) h1
  by_cases h2:n < 3072
  · exact dSlice dBlock2 (by omega) h2
  by_cases h3:n < 4096
  · exact dSlice dBlock3 (by omega) h3
  by_cases h4:n < 5120
  · exact dSlice dBlock4 (by omega) h4
  by_cases h5:n < 6144
  · exact dSlice dBlock5 (by omega) h5
  by_cases h6:n < 7168
  · exact dSlice dBlock6 (by omega) h6
  by_cases h7:n < 8192
  · exact dSlice dBlock7 (by omega) h7
  by_cases h8:n < 9216
  · exact dSlice dBlock8 (by omega) h8
  by_cases h9:n < 10240
  · exact dSlice dBlock9 (by omega) h9
  by_cases h10:n < 11264
  · exact dSlice dBlock10 (by omega) h10
  by_cases h11:n < 12288
  · exact dSlice dBlock11 (by omega) h11
  by_cases h12:n < 13312
  · exact dSlice dBlock12 (by omega) h12
  by_cases h13:n < 14336
  · exact dSlice dBlock13 (by omega) h13
  by_cases h14:n < 15360
  · exact dSlice dBlock14 (by omega) h14
  by_cases h15:n < 16384
  · exact dSlice dBlock15 (by omega) h15
  by_cases h16:n < 17408
  · exact dSlice dBlock16 (by omega) h16
  by_cases h17:n < 18432
  · exact dSlice dBlock17 (by omega) h17
  by_cases h18:n < 19456
  · exact dSlice dBlock18 (by omega) h18
  by_cases h19:n < 20480
  · exact dSlice dBlock19 (by omega) h19
  by_cases h20:n < 21504
  · exact dSlice dBlock20 (by omega) h20
  by_cases h21:n < 22528
  · exact dSlice dBlock21 (by omega) h21
  by_cases h22:n < 23552
  · exact dSlice dBlock22 (by omega) h22
  by_cases h23:n < 24576
  · exact dSlice dBlock23 (by omega) h23
  by_cases h24:n < 25600
  · exact dSlice dBlock24 (by omega) h24
  by_cases h25:n < 26624
  · exact dSlice dBlock25 (by omega) h25
  by_cases h26:n < 27648
  · exact dSlice dBlock26 (by omega) h26
  by_cases h27:n < 28672
  · exact dSlice dBlock27 (by omega) h27
  by_cases h28:n < 29696
  · exact dSlice dBlock28 (by omega) h28
  exact dSlice dBlock29 (by omega) hn
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem wheel6Disc (x:ℕ):-100770 ≤ (30030:ℤ)*zRC 30030 x - 5760*x ∧
    (30030:ℤ)*zRC 30030 x - 5760*x ≤ 106530:=by
  apply periodic_discrepancy (zRC 30030) (by decide:0 < (30030:ℕ)) (-100770) 106530
  · intro j
    have hv:zRC 30030 30030=5760:=(evalR6_eq 30030).symm.trans (by decide +kernel)
    exact (rough_period _ _ (by decide)).trans (by rw [hv])
  · intro r hr
    norm_num only [Nat.cast_ofNat]
    simpa only [dOK,evalR6_eq] using dSmall hr
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem smallBn:smallB.Nodup:=by decide
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem smallRn:smallR.Nodup:=by decide
set_option maxHeartbeats 0 in
theorem smallBp:smallB.all (fun p => decide p.Prime)=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem smallRp:smallR.all (fun p => decide p.Prime)=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem qFar (x:ℕ) (hx:32575034 ≤ x) :
    ((Icc 1 x).filter (fun n => sig n=sig 6)).card*95 ≤ 30*x:=by
  have pB:∀ p ∈ smallB.toFinset,p.Prime:=by
    intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp smallBp p (List.mem_toFinset.mp hp))
  have pR:∀ p ∈ smallR.toFinset,p.Prime:=by
    intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp smallRp p (List.mem_toFinset.mp hp))
  have hpart:=partition_card x smallB.toFinset smallR.toFinset pB pR (by decide)
  dsimp only at hpart
  rw [show (∏ p ∈ smallB.toFinset,p)=(30030:ℕ) from by decide,add_assoc,
    railOrigin smallB smallR smallBn smallRn] at hpart
  have hpair:=pair_upper (smallB.toFinset ∪ smallR.toFinset) x
  rw [show (smallB.toFinset ∪ smallR.toFinset).card.choose 2=2080 from by decide] at hpair
  have hpos:=railsPos smallB smallR
    (fun p hp => (pB p (List.mem_toFinset.mpr hp)).pos)
    (fun p hp => (pR p (List.mem_toFinset.mpr hp)).pos)
  have hlin:=railLinearList (positiveRail smallB smallR) (negativeRail smallB smallR)
    hpos.1 hpos.2 (zRC 30030) (x:=x) (v:=5760) (by decide:0 < (30030:ℕ))
    (-100770) 106530 wheel6Disc
  rw [countRailGround.1,countRailGround.2,rail_inv] at hlin
  let E:ℚ:=1+2*eN smallR 3+lnEval smallB invN*(1 - eN smallR 1+eN smallR 2) - eN smallR 2
  have hE:(5760:ℚ)/30030*E ≤ 307301478072/10^12:=by
    unfold E
    simpa only [moments_correct,Prod.fst,Prod.snd] using coeffGround
  have hs:((5760:ℚ)*(x:ℚ)/30030)*E ≤ (307301478072/10^12:ℚ)*x:=by
    calc
      _=((5760:ℚ)/30030*E)*(x:ℚ):=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_right hE (by positivity)
  let C:=((Icc 1 x).filter (fun n => sig n=sig 6)).card
  let P:=(pairIdx (smallB.toFinset ∪ smallR.toFinset) x).card
  let D:ℤ:=listEval (positiveRail smallB smallR) (roughEval 30030 x) -
    listEval (negativeRail smallB smallR) (roughEval 30030 x)
  have hc:(C:ℚ) ≤ (P:ℚ)+(D:ℚ):=by
    exact_mod_cast (show (C:ℤ) ≤ (P:ℤ)+D from hpart)
  have hp:(P:ℚ) ≤ 2080:=by exact_mod_cast hpair
  have hd:(D:ℚ) ≤ ((5760:ℚ)*x/30030)*E+(276773236/1001:ℚ) - 2080:=by
    change (D:ℚ) ≤ ((5760:ℚ)*x/30030)*E+(276773236/1001:ℚ) - 2080
    change (D:ℚ) ≤ ((5760:ℚ)*x/30030)*E+_ - _ at hlin ⊢
    linarith
  have he:=linear_ground x hx
  have hh:(C:ℚ)*95 ≤ 30*(x:ℚ):=by linarith
  exact_mod_cast hh
open Finset Dec02Histogram
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem roughMono {a b:ℕ} (h:a ≤ b):zRC 30030 a ≤ zRC 30030 b:=by
  exact card_le_card (filter_subset_filter _ (Icc_subset_Icc_right h))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem weightedRun_eq (x:ℕ) (rows:List (ℕ × ℕ)) :
    weightedRun x rows=(rows.map (fun (d,c) => c*zRC 30030 (x/d))).sum:=by
  unfold weightedRun
  rw [List.sum_eq_foldl_nat,List.foldl_map]
  congr 1
  funext u p
  obtain ⟨d,c⟩:=p
  simp only [Function.comp_def,evalR6_eq]
  by_cases h:d ≤ x
  · simp [h]
  · simp [h,Nat.div_eq_of_lt (by omega:x < d),rough_zero]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem ixLowerPos (b d:ℕ) (hd:0 < d):0 < lower b (ix b d):=by
  rw [lower,base_inverse,sh_inverse]
  apply Nat.mul_pos _ (pow_pos (by decide) _)
  apply (Nat.le_div_iff_mul_le (pow_pos (by decide) _)).2
  have he:=Nat.pow_log_le_self 2 hd.ne'
  rw [← Nat.log2_eq_log_two] at he
  change (1:ℕ)*2^(d.log2-b) ≤ d
  rw [one_mul]
  exact (pow_le_pow_right₀ (by decide) (Nat.sub_le d.log2 b)).trans he
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem pointLo (b x d:ℕ) (hd:0 < d):zRC 30030 (x/d) ≤ zRC 30030 (x/lower b (ix b d)) :=
  roughMono (Nat.div_le_div_left (bounds b d).1 (ixLowerPos b d hd))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem pointHi (b x d:ℕ) (hd:0 < d):zRC 30030 (x/upper b (ix b d)) ≤ zRC 30030 (x/d) :=
  roughMono (Nat.div_le_div_left (bounds b d).2 hd)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem listEval_le {l:List ℕ} {f g:ℕ→ℕ} (h:∀ d ∈ l,f d ≤ g d) :
    (l.map f).sum ≤ (l.map g).sum:=by
  induction l with
  | nil => simp
  | cons d l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h d (by simp)) (ih fun a ha => h a (by simp [ha]))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem listEval_coe (x:ℕ) (l:List ℕ) :
    listEval l (roughEval 30030 x)=(((l.map (fun d => zRC 30030 (x/d))).sum:ℕ):ℤ):=by
  induction l with
  | nil => rfl
  | cons d l ih =>
    simp only [listEval,List.map_cons,List.sum_cons,Nat.cast_add] at ih ⊢
    rw [ih]
    rfl
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem histRailPos {b nd x:ℕ} {l:List ℕ} {rows:List (ℕ×ℕ)}
    (hp:∀ d ∈ l,0 < d) (hb:∀ d ∈ l,ix b d < nd) (hl:l.length < 131072)
    (hr:compressed nd b (hist17 b l) lower=rows) :
    listEval l (roughEval 30030 x) ≤ (weightedRun x rows:ℤ):=by
  have h:=listEval_le (l:=l) (f:=fun d => zRC 30030 (x/d)) (g:=fun d => zRC 30030 (x/lower b (ix b d))) (fun d hd => pointLo b x d (hp d hd))
  rw [compact_hist nd b lower (fun d => zRC 30030 (x/d)) _ hb hl,hr,← weightedRun_eq] at h
  rw [listEval_coe]
  exact_mod_cast h
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem histRailNeg {b nd x:ℕ} {l:List ℕ} {rows:List (ℕ×ℕ)}
    (hp:∀ d ∈ l,0 < d) (hb:∀ d ∈ l,ix b d < nd) (hl:l.length < 131072)
    (hr:compressed nd b (hist17 b l) upper=rows) :
    (weightedRun x rows:ℤ) ≤ listEval l (roughEval 30030 x):=by
  have h:=listEval_le (l:=l) (g:=fun d => zRC 30030 (x/d)) (f:=fun d => zRC 30030 (x/upper b (ix b d))) (fun d hd => pointHi b x d (hp d hd))
  rw [compact_hist nd b upper (fun d => zRC 30030 (x/d)) _ hb hl,hr,← weightedRun_eq] at h
  rw [listEval_coe]
  exact_mod_cast h
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem qMidAt (lo hi x:ℕ) (hlo:lo ≤ x) (hhi:x ≤ hi) {p m:List (ℕ×ℕ)}
    (hp:listEval (positiveRail smallB smallR) (roughEval 30030 hi) ≤ (weightedRun hi p:ℤ))
    (hm:(weightedRun hi m:ℤ) ≤ listEval (negativeRail smallB smallR) (roughEval 30030 hi))
    (ht:95*(weightedRun hi p+2080) ≤ 30*lo+95*weightedRun hi m) :
    ((Icc 1 x).filter (fun n => sig n=sig 6)).card*95 ≤ 30*x:=by
  have pB:∀ p ∈ smallB.toFinset,p.Prime:=by
    intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp smallBp p (List.mem_toFinset.mp hp))
  have pR:∀ p ∈ smallR.toFinset,p.Prime:=by
    intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp smallRp p (List.mem_toFinset.mp hp))
  have hpart:=partition_card hi smallB.toFinset smallR.toFinset pB pR (by decide)
  dsimp only at hpart
  rw [show (∏ p ∈ smallB.toFinset,p)=(30030:ℕ) from by decide,add_assoc,
    railOrigin smallB smallR smallBn smallRn] at hpart
  have hpair:=pair_upper (smallB.toFinset ∪ smallR.toFinset) hi
  rw [show (smallB.toFinset ∪ smallR.toFinset).card.choose 2=2080 from by decide] at hpair
  have hmon:((Icc 1 x).filter (fun n => sig n=sig 6)).card ≤ ((Icc 1 hi).filter (fun n => sig n=sig 6)).card :=
    card_le_card (filter_subset_filter _ (Icc_subset_Icc_right hhi))
  omega
open Finset
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def zNS (start:ℕ) (rows:List (ℕ × ℕ)):ℕ :=
  match rows with
  | [] => start
  | (_,hi)::rs => zNS (hi+1) rs
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def zGR (test:ℕ→ℕ→Bool) (start:ℕ) (rows:List (ℕ × ℕ)):Bool :=
  match rows with
  | [] => true
  | (lo,hi)::rs => (lo == start) && (lo ≤ hi) && test lo hi && zGR test (hi+1) rs
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem covered {test:ℕ→ℕ→Bool} {start x:ℕ} {rows:List (ℕ × ℕ)}
    (h:zGR test start rows=true) (h0:start ≤ x) (h1:x < zNS start rows) :
    ∃ lo hi,lo ≤ x∧x ≤ hi∧test lo hi=true:=by
  induction rows generalizing start with
  | nil => simp only [zNS] at h1; omega
  | cons r rs ih =>
    rcases r with ⟨lo,hi⟩
    simp only [zGR,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨rfl,_⟩,ht⟩,hr⟩
    rcases le_or_gt x hi with hh | hh
    · exact ⟨_,_,h0,hh,ht⟩
    · exact ih hr (by omega) h1
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def posRest:=[1] ++ smallB ++ smallB.flatMap (fun p => (ds smallR 2).map (p*·))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem posWordSplit (b:ℕ):hist17 b (positiveRail smallB smallR)=2*hist17 b (ds smallR 3)+hist17 b posRest:=by
  simp only [positiveRail,posRest,hist_app]; omega
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem railsP:(∀ d ∈ positiveRail smallB smallR,0 < d)∧(∀ d ∈ negativeRail smallB smallR,0 < d):=by
  apply railsPos<;>decide +kernel
set_option maxHeartbeats 0 in
theorem posLen:(positiveRail smallB smallR).length < 131072:=by decide +kernel
set_option maxHeartbeats 0 in
theorem negLen:(negativeRail smallB smallR).length < 131072:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def foldPRows5:List (ℕ × ℕ):=[(1,1),(2,1),(3,1),(5,1),(7,1),(11,1),(13,1),(640,1),(768,1),(864,1),(960,1),(976,1),(1024,1),(1088,1),(1152,2),(1248,1),(1280,1),(1312,1),(1376,2),(1408,1),(1440,1),(1472,1),(1536,1),(1568,2),(1600,1),(1632,2),(1696,1),(1760,2),(1792,2),(1856,2),(1952,2),(1984,3),(2048,3),(2112,3),(2176,2),(2240,4),(2304,2),(2368,3),(2432,5),(2496,3),(2624,4),(2688,6),(2752,3),(2816,2),(2880,1),(2944,3),(3008,5),(3072,3),(3136,3),(3200,2),(3264,3),(3328,4),(3392,5),(3456,5),(3520,5),(3584,3),(3648,6),(3712,2),(3776,5),(3840,5),(3904,2),(3968,3),(4032,7),(4096,7),(4224,7),(4352,7),(4480,9),(4608,8),(4736,6),(4864,12),(4992,10),(5120,10),(5248,7),(5376,8),(5504,8),(5632,11),(5760,13),(5888,6),(6016,10),(6144,11),(6272,12),(6400,8),(6528,8),(6656,10),(6784,12),(6912,9),(7040,7),(7168,10),(7296,6),(7424,14),(7552,12),(7680,12),(7808,11),(7936,10),(8064,8),(8192,19),(8448,24),(8704,24),(8960,23),(9216,26),(9472,26),(9728,18),(9984,21),(10240,20),(10496,22),(10752,19),(11008,23),(11264,20),(11520,18),(11776,30),(12032,21),(12288,23),(12544,18),(12800,30),(13056,23),(13312,22),(13568,20),(13824,22),(14080,22),(14336,24),(14592,23),(14848,19),(15104,20),(15360,24),(15616,26),(15872,23),(16128,20),(16384,44),(16896,44),(17408,39),(17920,50),(18432,35),(18944,39),(19456,44),(19968,43),(20480,42),(20992,42),(21504,51),(22016,41),(22528,45),(23040,45),(23552,46),(24064,39),(24576,35),(25088,42),(25600,39),(26112,46),(26624,41),(27136,34),(27648,47),(28160,38),(28672,41),(29184,41),(29696,41),(30208,38),(30720,41),(31232,35),(31744,36),(32256,46),(32768,88),(33792,74),(34816,71),(35840,82),(36864,77),(37888,70),(38912,77),(39936,69),(40960,80),(41984,80),(43008,67),(44032,73),(45056,70),(46080,64),(47104,67),(48128,71),(49152,83),(50176,67),(51200,71),(52224,65),(53248,63),(54272,73),(55296,65),(56320,79),(57344,76),(58368,61),(59392,71),(60416,66),(61440,59),(62464,65),(63488,66),(64512,60),(65536,127),(67584,116),(69632,129),(71680,128),(73728,124),(75776,123),(77824,117),(79872,119),(81920,119),(83968,109),(86016,118),(88064,112),(90112,116),(92160,126),(94208,116),(96256,106),(98304,103),(100352,120),(102400,102),(104448,103),(106496,108),(108544,102),(110592,114),(112640,91),(114688,101),(116736,99),(118784,104),(120832,107),(122880,103),(124928,104),(126976,96),(129024,98),(131072,191),(135168,202),(139264,194),(143360,181),(147456,183),(151552,183),(155648,182),(159744,173),(163840,159),(167936,175),(172032,163),(176128,184),(180224,151),(184320,164),(188416,164),(192512,151),(196608,162),(200704,142),(204800,167),(208896,150),(212992,151),(217088,160),(221184,144),(225280,154),(229376,141),(233472,130),(237568,147),(241664,154),(245760,135),(249856,138),(253952,136),(258048,130),(262144,287),(270336,262),(278528,266),(286720,233),(294912,257),(303104,255),(311296,262),(319488,259),(327680,238),(335872,248),(344064,254),(352256,222),(360448,228),(368640,227),(376832,233),(385024,232),(393216,215),(401408,212),(409600,222),(417792,212),(425984,231),(434176,206),(442368,218),(450560,192),(458752,202),(466944,217),(475136,203),(483328,191),(491520,214),(499712,187),(507904,191),(516096,204),(524288,366),(540672,376),(557056,383),(573440,370),(589824,380),(606208,347),(622592,335),(638976,330),(655360,347),(671744,325),(688128,336),(704512,323),(720896,337),(737280,297),(753664,323),(770048,322),(786432,308),(802816,294),(819200,311),(835584,296),(851968,277),(868352,300),(884736,278),(901120,293),(917504,282),(933888,263),(950272,284),(966656,267),(983040,266),(999424,264),(1015808,252),(1032192,252),(1048576,508),(1081344,494),(1114112,459),(1146880,508),(1179648,442),(1212416,465),(1245184,446),(1277952,452),(1310720,406),(1343488,428),(1376256,400),(1409024,416),(1441792,394),(1474560,398),(1507328,382),(1540096,374),(1572864,348),(1605632,376),(1638400,364),(1671168,342),(1703936,346),(1736704,318),(1769472,340),(1802240,340),(1835008,320),(1867776,320),(1900544,308),(1933312,306),(1966080,300),(1998848,310),(2031616,292),(2064384,296),(2097152,568),(2162688,574),(2228224,530),(2293760,534),(2359296,506),(2424832,480),(2490368,510),(2555904,476),(2621440,462),(2686976,446),(2752512,474),(2818048,420),(2883584,422),(2949120,402),(3014656,400),(3080192,400),(3145728,402),(3211264,384),(3276800,360),(3342336,366),(3407872,368),(3473408,316),(3538944,358),(3604480,326),(3670016,330),(3735552,336),(3801088,310),(3866624,298),(3932160,308),(3997696,298),(4063232,286),(4128768,276),(4194304,560),(4325376,544),(4456448,530),(4587520,498),(4718592,484),(4849664,484),(4980736,418),(5111808,468),(5242880,412),(5373952,402),(5505024,398),(5636096,390),(5767168,376),(5898240,364),(6029312,336),(6160384,356),(6291456,318),(6422528,310),(6553600,310),(6684672,296),(6815744,302),(6946816,294),(7077888,268),(7208960,288),(7340032,242),(7471104,248),(7602176,256),(7733248,246),(7864320,224),(7995392,240),(8126464,230),(8257536,204),(8388608,428),(8650752,388),(8912896,376),(9175040,356),(9437184,338),(9699328,324),(9961472,302),(10223616,286),(10485760,282),(10747904,262),(11010048,260),(11272192,232),(11534336,234),(11796480,230),(12058624,214),(12320768,200),(12582912,202),(12845056,184),(13107200,164),(13369344,174),(13631488,146),(13893632,150),(14155776,158),(14417920,118),(14680064,132),(14942208,126),(15204352,100),(15466496,110),(15728640,114),(15990784,84),(16252928,92),(16515072,98),(16777216,166),(17301504,148),(17825792,122),(18350080,114),(18874368,116),(19398656,88),(19922944,86),(20447232,72),(20971520,58),(21495808,56),(22020096,46),(22544384,42),(23068672,38),(23592960,24),(24117248,24),(24641536,18),(25165824,16),(25690112,14),(26214400,6),(26738688,10),(27262976,4),(27787264,4),(28311552,2),(29360128,2)]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def foldMRows5:List (ℕ × ℕ):=[(34,1),(38,1),(46,1),(51,1),(57,1),(58,1),(62,1),(69,1),(75,1),(83,1),(85,1),(87,2),(93,1),(95,2),(107,1),(111,1),(115,1),(119,2),(123,2),(131,1),(135,2),(143,2),(147,2),(155,1),(159,2),(163,1),(167,1),(179,2),(183,1),(187,2),(195,1),(203,3),(207,2),(211,1),(215,3),(219,3),(223,1),(227,1),(235,1),(239,1),(247,1),(251,1),(255,2),(263,2),(271,2),(279,2),(287,1),(295,2),(303,5),(311,2),(319,2),(327,4),(335,3),(343,2),(351,1),(359,2),(367,2),(375,1),(383,3),(391,2),(399,4),(407,2),(415,3),(423,2),(431,1),(439,1),(447,3),(455,3),(463,1),(471,3),(479,2),(487,3),(495,2),(503,3),(511,2),(527,6),(543,6),(559,5),(575,4),(591,6),(607,1),(623,4),(639,4),(655,2),(671,3),(687,4),(703,5),(719,3),(735,3),(751,3),(767,4),(783,3),(799,5),(815,4),(831,2),(847,2),(863,2),(879,4),(895,3),(911,3),(927,4),(943,3),(959,3),(975,2),(991,3),(1007,3),(1055,4),(1087,5),(1119,3),(1151,7),(1183,5),(1215,6),(1247,4),(1279,6),(1311,1),(1343,6),(1375,6),(1407,8),(1439,3),(1471,4),(1503,2),(1535,5),(1567,5),(1599,3),(1631,2),(1663,6),(1695,4),(1727,4),(1759,3),(1791,3),(1823,5),(1855,5),(1887,1),(1919,5),(1951,5),(1983,6),(2015,1),(2047,4),(2111,5),(2175,9),(2239,7),(2303,5),(2367,6),(2431,4),(2495,7),(2559,7),(2623,9),(2687,5),(2751,3),(2815,5),(2879,5),(2943,8),(3007,8),(3071,6),(3135,9),(3199,7),(3263,5),(3327,5),(3391,6),(3455,9),(3519,3),(3583,3),(3647,6),(3711,5),(3775,5),(3839,6),(3903,5),(3967,4),(4031,6),(4095,6),(4223,10),(4351,10),(4479,11),(4607,9),(4735,9),(4863,11),(4991,5),(5119,7),(5247,11),(5375,13),(5503,5),(5631,11),(5759,5),(5887,6),(6015,13),(6143,7),(6271,7),(6399,4),(6527,12),(6655,7),(6783,8),(6911,4),(7039,8),(7167,8),(7295,8),(7423,10),(7551,5),(7679,5),(7807,8),(7935,6),(8063,8),(8191,7),(8447,13),(8703,15),(8959,11),(9215,15),(9471,10),(9727,14),(9983,12),(10239,12),(10495,11),(10751,11),(11007,13),(11263,12),(11519,11),(11775,16),(12031,10),(12287,10),(12543,9),(12799,11),(13055,8),(13311,13),(13567,10),(13823,7),(14079,11),(14335,12),(14591,9),(14847,8),(15103,11),(15359,9),(15615,8),(15871,8),(16127,8),(16383,10),(16895,20),(17407,15),(17919,17),(18431,15),(18943,18),(19455,16),(19967,18),(20479,13),(20991,17),(21503,13),(22015,12),(22527,15),(23039,14),(23551,12),(24063,9),(24575,14),(25087,15),(25599,12),(26111,13),(26623,10),(27135,10),(27647,14),(28159,9),(28671,10),(29183,13),(29695,10),(30207,12),(30719,11),(31231,7),(31743,13),(32255,12),(32767,5),(33791,18),(34815,18),(35839,18),(36863,15),(37887,13),(38911,17),(39935,15),(40959,16),(41983,14),(43007,15),(44031,15),(45055,12),(46079,14),(47103,16),(48127,10),(49151,13),(50175,7),(51199,14),(52223,9),(53247,10),(54271,14),(55295,7),(56319,13),(57343,6),(58367,5),(59391,7),(60415,10),(61439,8),(62463,9),(63487,8),(64511,5),(65535,8),(67583,10),(69631,10),(71679,16),(73727,8),(75775,11),(77823,5),(79871,8),(81919,5),(83967,6),(86015,4),(88063,7),(90111,2),(92159,2),(96255,2),(98303,1)]
def posWord5:ℕ:=0x200000000800080004000500018001c0010000900060003000260015000b80070003a00240015800b000740039001e8012800a600310017000a8007200370019000fc0084003b00278012c0092005700290017000ca00640035801cc00ea007400410020c011a008f004b80288015200b2005e0030801ac00660039801e000e0007b0040001f000f2009000430024c012e0094004d8026c013e00b20054002d8017800c3006380324019c00ea0068803c801e400f90084804400230008a00478025401340095004d802a0014a00a3005980278017000b7005a00300019200c800640032401a600d200768037c01ce00ee007f803c001fa010b00848047c0238009400490026c012c0099004d00280014000aa00550027c015a00ab005b002f0015c00bb005f8031c018a00d0006400358019600e2006f803a201ba00fe0072c03dc01fc007e003f00210010a008580470020e011a009280458025801150094004dc024c013400a10050c0252015100a180540028a015b00a50053c02b6017c00b9005fc02f0016e0066002fc017600d6005f8032c01b200ca006000368019c00e7006a0037801a800d70074003a401c600e4006f003f801f000ee00818041801fe0101007480428020c011f00410022001140087004d0024c0104008d004d0024001400097004b0029c011c00a2004b8029001480097005c0028c015e009f0056802d8016e00b7005a80308019400bf00310018000d000670035801a000c60065002d801c800cc006c00338019800f000670035001d000fc00740038001d800da0077003b801d400f6007c00400020400e8007f001e001080082003b00210011c007a004c0027801040092003f00208011c0086005300238010c0080004600248010c00a00050002280134008c004d00290011c00940058001700090004600290013000a4005200290013000bc0044002900170009c005400230013800b8005a002d0014800cc0054002a0015800b0004e002300190009c0058002c000a0005c00340018000a0004c002e0018000b0005800280016000b8007800240017000a8007800240014000b8004c002c0014000a800480034001a000b80060003000130004000280016000c000600038000c000a0003800240018000a0004000200018000b000500018001a000b000400020000e000a000500030000c000800048001c000e000700038000c00040005000280008000c0003000280014000a00040001800080006000300028000c0002000200018001800080000000180014000600020002000080006000300000000c0004000000000000800000002000100000000200000001000040004000100000000400020001000100000000200010000800000000000200000000400000001000000000000200010000000000000000000000000400000000000000000000000010000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000080000000000000000800000002000000008000400020000
def negWord5:ℕ:=0x800080000000200010001c00080006000280020000a000b0004000400014000a00040001400100009000400028000e0005000300034000e000e000500024001c00070006800280020000e00060003c001e000e00080003c0022000d00078004800240012000280030001a00070005800300014000d000500024001c000a0005000340018000f0007000240018000e000780030001a001100068004800200012000780044001e00140005000200010000800048002c0010000900060002c000e000a000680020001600090005000280020000b0006000340016000b000600030001c000a00078002c001e000d000380020000c0008000280014001400080004000200008000800038003000080007000380034000c0005000580014001a000b0003800140016000900048002c0014000a00030001800080005000300014000a000600018000c00120006000280014000e00090003000200010000500028000c000a000900038001c0008000600028001c00120005000200004000c0005000280004000a000500018000c000800040003000080006000500028000800080003000400018000c0001000300010000c000500038000c000a000400000000c0006000200018000c0008000300018001000040002000100010000a000300020000c000600030002800100006000200020001000020006000200014000c000600010000c0004000300010000c0002000300018000400020002000180008000800020001800040004000200008000800060004000100008000a000200008000800040002000100004000200000000800040000000100008000c0006000100010000c0000000100000000800020002000000000000200010001000040000000200010000000040001000000000000400000001000000002000000008000000020000000000000000000000001000040000000000010000400020000000000000000200000000000040000000000000000400000000000000004000200000000000000000000000008000000000000000000004000000000000000000000000000000000400000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def triWord5:ℕ:=0x10000000040004000200028000c000e000800048003000180013000a8005c0038001d0012000ac0058003a001c800f4009400530018800b800540039001b800c8007e0042001d8013c00960049002b8014800b800650032001ac00e60075003a002080106008d00478025c014400a90059002f0018400d60033001cc00f00070003d8020000f8007900480021801260097004a0026c0136009f0059002a0016c00bc00618031c019200ce00750034401e400f2007c804240220011800450023c012a009a004a8026c015000a50051802cc013c00b8005b802d0018000c9006400320019200d30069003b401be00e70077003fc01e000fd008580424023e011c004a0024801360096004c80268014000a00055002a8013e00ad0055802d8017800ae005d802fc018e00c500680032001ac00cb00710037801d000dc007e8038801e800f9003e001f00102008300400022800fe008600460021c0122008400460025401160092004a0026c0118009e004b00270012a009f004d80268013800ab0053002ac015200a0002c8015000a2005c00298016000be005800280016c00b20060002c8017000b0005b002d8017c00b4005d002a8019800c8005c00308019c00c6005f002b0019400be00670018000c00064002c001c000cc00560031001a800c0006800310016800e4005400390017000cc006c002a001d000b8006e002a0019800c0006a002f0017000c4006e0030000a8005c00340017000d00064002e0017000a00068002e0016000b8005000340015000b80058002e0018000b000580020001900088005400240018000b80054002000110005800200014000600048002c000c000a0005000280010000700048001c001000090003800240010000400048001c00140007000300014000e0006000380014000a0008000200008000400040001000080008000400008000c0002000300018000c0004000200008000c0006000300000000c0002000300010000800020001000100004000400010000800040000000000010000000000001000000004000000010000800000002000000008000400000001000000000000000000000800000000000100000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
theorem triWordEq5:hist17 5 (ds smallR 3)=triWord5:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem posWordEq5:hist17 5 (positiveRail smallB smallR)=posWord5:=by rw [posWordSplit,triWordEq5]; decide +kernel
set_option maxHeartbeats 0 in
theorem negWordEq5:hist17 5 (negativeRail smallB smallR)=negWord5:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem listIdx5P:∀ d ∈ positiveRail smallB smallR,ix 5 d < 665:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem comp5P:compressed 665 5 (hist17 5 (positiveRail smallB smallR)) lower=foldPRows5:=by rw [posWordEq5]; decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem listIdx5M:∀ d ∈ negativeRail smallB smallR,ix 5 d < 665:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem comp5M:compressed 665 5 (hist17 5 (negativeRail smallB smallR)) upper=foldMRows5:=by rw [negWordEq5]; decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def midTest5 (lo hi:ℕ):Bool :=
  (weightedRun hi foldPRows5+2080)*95 ≤ 30*lo+95*weightedRun hi foldMRows5
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem midOf5 {x lo hi:ℕ} (h0:lo ≤ x) (h1:x ≤ hi) (h:midTest5 lo hi=true) :
    ((Icc 1 x).filter (fun n => sig n=sig 6)).card*95 ≤ 30*x:=by
  apply qMidAt lo hi x h0 h1 (histRailPos railsP.1 listIdx5P posLen comp5P) (histRailNeg railsP.2 listIdx5M negLen comp5M)
  exact by simpa [midTest5,mul_comm] using h
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids5_0:List (ℕ × ℕ):=[(800001,803470),(803471,807480),(807481,812253),(812254,817210),(817211,821268),(821269,825620),(825621,830719),(830720,835583)]
set_option maxHeartbeats 0 in
theorem mid5_0:zGR midTest5 800001 mids5_0=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids5_8:List (ℕ × ℕ):=[(835584,840342),(840343,845466),(845467,851170),(851171,856130),(856131,861250),(861251,867326),(867327,872447),(872448,877944)]
set_option maxHeartbeats 0 in
theorem mid5_8:zGR midTest5 835584 mids5_8=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids5_16:List (ℕ × ℕ):=[(877945,884020),(884021,889948),(889949,895872),(895873,901840),(901841,908040),(908041,914812),(914813,921186),(921187,927784)]
set_option maxHeartbeats 0 in
theorem mid5_16:zGR midTest5 877945 mids5_16=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids5_24:List (ℕ × ℕ):=[(927785,934158),(934159,940902),(940903,948270),(948271,954898),(954899,962362),(962363,968910),(968911,976006),(976007,983039)]
set_option maxHeartbeats 0 in
theorem mid5_24:zGR midTest5 927785 mids5_24=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids5_32:List (ℕ × ℕ):=[(983040,990610),(990611,998746),(998747,1006912),(1006913,1015048),(1015049,1023332),(1023333,1031935),(1031936,1040358),(1040359,1048575)]
set_option maxHeartbeats 0 in
theorem mid5_32:zGR midTest5 983040 mids5_32=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids5_40:List (ℕ × ℕ):=[(1048576,1056767),(1056768,1065215),(1065216,1074236),(1074237,1082533),(1082534,1091252),(1091253,1100713),(1100714,1110993),(1110994,1120233)]
set_option maxHeartbeats 0 in
theorem mid5_40:zGR midTest5 1048576 mids5_40=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids5_48:List (ℕ × ℕ):=[(1120234,1130134),(1130135,1140741),(1140742,1150060),(1150061,1160061),(1160062,1171156),(1171157,1181596),(1181597,1192447),(1192448,1204216)]
set_option maxHeartbeats 0 in
theorem mid5_48:zGR midTest5 1120234 mids5_48=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids5_56:List (ℕ × ℕ):=[(1204217,1215218),(1215219,1226602),(1226603,1239026),(1239027,1250303),(1250304,1262648),(1262649,1275708),(1275709,1288191),(1288192,1301503)]
set_option maxHeartbeats 0 in
theorem mid5_56:zGR midTest5 1204217 mids5_56=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids5_64:List (ℕ × ℕ):=[(1301504,1314618),(1314619,1327917),(1327918,1342463),(1342464,1356850),(1356851,1371358),(1371359,1386162),(1386163,1401094),(1401095,1415700)]
set_option maxHeartbeats 0 in
theorem mid5_64:zGR midTest5 1301504 mids5_64=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids5_72:List (ℕ × ℕ):=[(1415701,1431417),(1431418,1446544),(1446545,1462527),(1462528,1478655),(1478656,1495792),(1495793,1500000),(1500001,1516653),(1516654,1534719)]
set_option maxHeartbeats 0 in
theorem mid5_72:zGR midTest5 1415701 mids5_72=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids5_80:List (ℕ × ℕ):=[(1534720,1552895),(1552896,1571502),(1571503,1590478),(1590479,1608447),(1608448,1628272),(1628273,1647550),(1647551,1668272),(1668273,1688575)]
set_option maxHeartbeats 0 in
theorem mid5_80:zGR midTest5 1534720 mids5_80=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids5_88:List (ℕ × ℕ):=[(1688576,1709100),(1709101,1730932),(1730933,1752063),(1752064,1774378),(1774379,1796568),(1796569,1819206),(1819207,1842244),(1842245,1866964)]
set_option maxHeartbeats 0 in
theorem mid5_88:zGR midTest5 1688576 mids5_88=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids5_96:List (ℕ × ℕ):=[(1866965,1891836),(1891837,1916496),(1916497,1941838),(1941839,1967608),(1967609,1994514),(1994515,2021545),(2021546,2049540),(2049541,2077821)]
set_option maxHeartbeats 0 in
theorem mid5_96:zGR midTest5 1866965 mids5_96=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids5_104:List (ℕ × ℕ):=[(2077822,2105422),(2105423,2134753),(2134754,2163263),(2163264,2193348),(2193349,2224296),(2224297,2255530),(2255531,2288382),(2288383,2320081)]
set_option maxHeartbeats 0 in
theorem mid5_104:zGR midTest5 2077822 mids5_104=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids5_112:List (ℕ × ℕ):=[(2320082,2353752),(2353753,2387008),(2387009,2421887),(2421888,2456092),(2456093,2490661),(2490662,2526968),(2526969,2563212),(2563213,2600959)]
set_option maxHeartbeats 0 in
theorem mid5_112:zGR midTest5 2320082 mids5_112=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids5_120:List (ℕ × ℕ):=[(2600960,2639613),(2639614,2679412),(2679413,2719743),(2719744,2760012),(2760013,2801790),(2801791,2844272),(2844273,2886980),(2886981,2931199)]
set_option maxHeartbeats 0 in
theorem mid5_120:zGR midTest5 2600960 mids5_120=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids5_128:List (ℕ × ℕ):=[(2931200,2976358),(2976359,3000000),(3000001,3046376),(3046377,3093330),(3093331,3142140),(3142141,3191450),(3191451,3242192),(3242193,3293694)]
set_option maxHeartbeats 0 in
theorem mid5_128:zGR midTest5 2931200 mids5_128=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids5_136:List (ℕ × ℕ):=[(3293695,3346431),(3346432,3400890),(3400891,3456511),(3456512,3512061),(3512062,3568848),(3568849,3626616),(3626617,3685972),(3685973,3746520)]
set_option maxHeartbeats 0 in
theorem mid5_136:zGR midTest5 3293695 mids5_136=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids5_144:List (ℕ × ℕ):=[(3746521,3808081),(3808082,3871213),(3871214,3935920),(3935921,4001596),(4001597,4067967),(4067968,4136688),(4136689,4205570),(4205571,4277368)]
set_option maxHeartbeats 0 in
theorem mid5_144:zGR midTest5 3746521 mids5_144=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids5_152:List (ℕ × ℕ):=[(4277369,4349262),(4349263,4424752),(4424753,4500786),(4500787,4579327),(4579328,4659070),(4659071,4739934),(4739935,4823876),(4823877,4908700)]
set_option maxHeartbeats 0 in
theorem mid5_152:zGR midTest5 4277369 mids5_152=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids5_160:List (ℕ × ℕ):=[(4908701,4994386),(4994387,5083898),(5083899,5174527),(5174528,5267017),(5267018,5362618),(5362619,5459967),(5459968,5558271),(5558272,5658412)]
set_option maxHeartbeats 0 in
theorem mid5_160:zGR midTest5 4908701 mids5_160=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids5_168:List (ℕ × ℕ):=[(5658413,5761270),(5761271,5865860),(5865861,5973268),(5973269,6082431),(6082432,6194601),(6194602,6308814),(6308815,6424092),(6424093,6543904)]
set_option maxHeartbeats 0 in
theorem mid5_168:zGR midTest5 5658413 mids5_168=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids5_176:List (ℕ × ℕ):=[(6543905,6667228),(6667229,6792340),(6792341,6920658),(6920659,7051430),(7051431,7184095),(7184096,7321218),(7321219,7461580),(7461581,7603038)]
set_option maxHeartbeats 0 in
theorem mid5_176:zGR midTest5 6543905 mids5_176=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids5_184:List (ℕ × ℕ):=[(7603039,7747861),(7747862,7895862),(7895863,8048548),(8048549,8205436),(8205437,8364606),(8364607,8526940),(8526941,8692018),(8692019,8861154)]
set_option maxHeartbeats 0 in
theorem mid5_184:zGR midTest5 7603039 mids5_184=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids5_192:List (ℕ × ℕ):=[(8861155,9033983),(9033984,9210366),(9210367,9392058),(9392059,9576959),(9576960,9764268),(9764269,9958161),(9958162,10156268),(10156269,10357672)]
set_option maxHeartbeats 0 in
theorem mid5_192:zGR midTest5 8861155 mids5_192=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids5_200:List (ℕ × ℕ):=[(10357673,10563832),(10563833,10771898),(10771899,10985614),(10985615,11206468),(11206469,11429410),(11429411,11658928),(11658929,11893440),(11893441,12131327)]
set_option maxHeartbeats 0 in
theorem mid5_200:zGR midTest5 10357673 mids5_200=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids5_208:List (ℕ × ℕ):=[(12131328,12375585),(12375586,12625628),(12625629,12880122),(12880123,13140556),(13140557,13407231),(13407232,13680639),(13680640,13957026),(13957027,14242377)]
set_option maxHeartbeats 0 in
theorem mid5_208:zGR midTest5 12131328 mids5_208=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids5_216:List (ℕ × ℕ):=[(14242378,14532714),(14532715,14828161),(14828162,15131538),(15131539,15442668),(15442669,15758660),(15758661,16081756),(16081757,16413823),(16413824,16750812)]
set_option maxHeartbeats 0 in
theorem mid5_216:zGR midTest5 14242378 mids5_216=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids5_224:List (ℕ × ℕ):=[(16750813,17096080),(17096081,17447796),(17447797,17804697),(17804698,18171346),(18171347,18544890),(18544891,18928681),(18928682,19318785),(19318786,19720236)]
set_option maxHeartbeats 0 in
theorem mid5_224:zGR midTest5 16750813 mids5_224=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids5_232:List (ℕ × ℕ):=[(19720237,20126098),(20126099,20542398),(20542399,20967846),(20967847,21401188),(21401189,21844876),(21844877,22297305),(22297306,22757145),(22757146,23228415)]
set_option maxHeartbeats 0 in
theorem mid5_232:zGR midTest5 19720237 mids5_232=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids5_240:List (ℕ × ℕ):=[(23228416,23707762),(23707763,24196636),(24196637,24696831),(24696832,25206500),(25206501,25726144),(25726145,26255905),(26255906,26798206),(26798207,27353087)]
set_option maxHeartbeats 0 in
theorem mid5_240:zGR midTest5 23228416 mids5_240=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids5_248:List (ℕ × ℕ):=[(27353088,27916287),(27916288,28492522),(28492523,29080893),(29080894,29679615),(29679616,30294015),(30294016,30918364),(30918365,31555917),(31555918,32207761)]
set_option maxHeartbeats 0 in
theorem mid5_248:zGR midTest5 27353088 mids5_248=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids5_256:List (ℕ × ℕ):=[(32207762,32575034)]
set_option maxHeartbeats 0 in
theorem mid5_256:zGR midTest5 32207762 mids5_256=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem qMid5 (x:ℕ) (h0:800001 ≤ x) (h1:x < 32575035) :
    ((Icc 1 x).filter (fun n => sig n=sig 6)).card*95 ≤ 30*x:=by
  by_cases hh0:x < 835584
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid5_0 (show 800001 ≤ x by omega) (show x < zNS 800001 mids5_0 from hh0)
    exact midOf5 hl hr ht
  by_cases hh8:x < 877945
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid5_8 (show 835584 ≤ x by omega) (show x < zNS 835584 mids5_8 from hh8)
    exact midOf5 hl hr ht
  by_cases hh16:x < 927785
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid5_16 (show 877945 ≤ x by omega) (show x < zNS 877945 mids5_16 from hh16)
    exact midOf5 hl hr ht
  by_cases hh24:x < 983040
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid5_24 (show 927785 ≤ x by omega) (show x < zNS 927785 mids5_24 from hh24)
    exact midOf5 hl hr ht
  by_cases hh32:x < 1048576
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid5_32 (show 983040 ≤ x by omega) (show x < zNS 983040 mids5_32 from hh32)
    exact midOf5 hl hr ht
  by_cases hh40:x < 1120234
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid5_40 (show 1048576 ≤ x by omega) (show x < zNS 1048576 mids5_40 from hh40)
    exact midOf5 hl hr ht
  by_cases hh48:x < 1204217
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid5_48 (show 1120234 ≤ x by omega) (show x < zNS 1120234 mids5_48 from hh48)
    exact midOf5 hl hr ht
  by_cases hh56:x < 1301504
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid5_56 (show 1204217 ≤ x by omega) (show x < zNS 1204217 mids5_56 from hh56)
    exact midOf5 hl hr ht
  by_cases hh64:x < 1415701
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid5_64 (show 1301504 ≤ x by omega) (show x < zNS 1301504 mids5_64 from hh64)
    exact midOf5 hl hr ht
  by_cases hh72:x < 1534720
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid5_72 (show 1415701 ≤ x by omega) (show x < zNS 1415701 mids5_72 from hh72)
    exact midOf5 hl hr ht
  by_cases hh80:x < 1688576
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid5_80 (show 1534720 ≤ x by omega) (show x < zNS 1534720 mids5_80 from hh80)
    exact midOf5 hl hr ht
  by_cases hh88:x < 1866965
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid5_88 (show 1688576 ≤ x by omega) (show x < zNS 1688576 mids5_88 from hh88)
    exact midOf5 hl hr ht
  by_cases hh96:x < 2077822
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid5_96 (show 1866965 ≤ x by omega) (show x < zNS 1866965 mids5_96 from hh96)
    exact midOf5 hl hr ht
  by_cases hh104:x < 2320082
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid5_104 (show 2077822 ≤ x by omega) (show x < zNS 2077822 mids5_104 from hh104)
    exact midOf5 hl hr ht
  by_cases hh112:x < 2600960
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid5_112 (show 2320082 ≤ x by omega) (show x < zNS 2320082 mids5_112 from hh112)
    exact midOf5 hl hr ht
  by_cases hh120:x < 2931200
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid5_120 (show 2600960 ≤ x by omega) (show x < zNS 2600960 mids5_120 from hh120)
    exact midOf5 hl hr ht
  by_cases hh128:x < 3293695
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid5_128 (show 2931200 ≤ x by omega) (show x < zNS 2931200 mids5_128 from hh128)
    exact midOf5 hl hr ht
  by_cases hh136:x < 3746521
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid5_136 (show 3293695 ≤ x by omega) (show x < zNS 3293695 mids5_136 from hh136)
    exact midOf5 hl hr ht
  by_cases hh144:x < 4277369
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid5_144 (show 3746521 ≤ x by omega) (show x < zNS 3746521 mids5_144 from hh144)
    exact midOf5 hl hr ht
  by_cases hh152:x < 4908701
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid5_152 (show 4277369 ≤ x by omega) (show x < zNS 4277369 mids5_152 from hh152)
    exact midOf5 hl hr ht
  by_cases hh160:x < 5658413
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid5_160 (show 4908701 ≤ x by omega) (show x < zNS 4908701 mids5_160 from hh160)
    exact midOf5 hl hr ht
  by_cases hh168:x < 6543905
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid5_168 (show 5658413 ≤ x by omega) (show x < zNS 5658413 mids5_168 from hh168)
    exact midOf5 hl hr ht
  by_cases hh176:x < 7603039
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid5_176 (show 6543905 ≤ x by omega) (show x < zNS 6543905 mids5_176 from hh176)
    exact midOf5 hl hr ht
  by_cases hh184:x < 8861155
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid5_184 (show 7603039 ≤ x by omega) (show x < zNS 7603039 mids5_184 from hh184)
    exact midOf5 hl hr ht
  by_cases hh192:x < 10357673
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid5_192 (show 8861155 ≤ x by omega) (show x < zNS 8861155 mids5_192 from hh192)
    exact midOf5 hl hr ht
  by_cases hh200:x < 12131328
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid5_200 (show 10357673 ≤ x by omega) (show x < zNS 10357673 mids5_200 from hh200)
    exact midOf5 hl hr ht
  by_cases hh208:x < 14242378
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid5_208 (show 12131328 ≤ x by omega) (show x < zNS 12131328 mids5_208 from hh208)
    exact midOf5 hl hr ht
  by_cases hh216:x < 16750813
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid5_216 (show 14242378 ≤ x by omega) (show x < zNS 14242378 mids5_216 from hh216)
    exact midOf5 hl hr ht
  by_cases hh224:x < 19720237
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid5_224 (show 16750813 ≤ x by omega) (show x < zNS 16750813 mids5_224 from hh224)
    exact midOf5 hl hr ht
  by_cases hh232:x < 23228416
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid5_232 (show 19720237 ≤ x by omega) (show x < zNS 19720237 mids5_232 from hh232)
    exact midOf5 hl hr ht
  by_cases hh240:x < 27353088
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid5_240 (show 23228416 ≤ x by omega) (show x < zNS 23228416 mids5_240 from hh240)
    exact midOf5 hl hr ht
  by_cases hh248:x < 32207762
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid5_248 (show 27353088 ≤ x by omega) (show x < zNS 27353088 mids5_248 from hh248)
    exact midOf5 hl hr ht
  obtain ⟨l,h,hl,hr,ht⟩:=covered mid5_256 (show 32207762 ≤ x by omega) (show x < zNS 32207762 mids5_256 from h1)
  exact midOf5 hl hr ht
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def foldPRows6:List (ℕ × ℕ):=[(1,1),(2,1),(3,1),(5,1),(7,1),(11,1),(13,1),(640,1),(776,1),(872,1),(968,1),(984,1),(1040,1),(1088,1),(1168,2),(1248,1),(1296,1),(1328,1),(1392,2),(1424,1),(1456,1),(1472,1),(1552,1),(1568,1),(1584,1),(1600,1),(1632,1),(1648,1),(1696,1),(1760,1),(1776,1),(1792,2),(1872,2),(1952,1),(1968,1),(2000,3),(2048,1),(2080,2),(2112,1),(2144,2),(2176,2),(2240,2),(2272,2),(2304,1),(2336,1),(2368,2),(2400,1),(2432,2),(2464,3),(2528,3),(2624,1),(2656,3),(2688,4),(2720,2),(2752,2),(2784,1),(2816,2),(2912,1),(2944,2),(2976,1),(3008,4),(3040,1),(3072,2),(3104,1),(3136,2),(3168,1),(3200,1),(3232,1),(3264,2),(3296,1),(3328,2),(3360,2),(3392,2),(3424,3),(3456,3),(3488,2),(3520,2),(3552,3),(3616,3),(3648,3),(3680,3),(3712,2),(3776,1),(3808,4),(3840,3),(3872,2),(3904,2),(3968,2),(4000,1),(4032,2),(4064,5),(4096,4),(4160,3),(4224,3),(4288,4),(4352,4),(4416,3),(4480,6),(4544,3),(4608,5),(4672,3),(4736,2),(4800,4),(4864,5),(4928,7),(4992,5),(5056,5),(5120,5),(5184,5),(5248,5),(5312,2),(5376,3),(5440,5),(5504,5),(5568,3),(5632,5),(5696,6),(5760,6),(5824,7),(5888,1),(5952,5),(6016,4),(6080,6),(6144,5),(6208,6),(6272,6),(6336,6),(6400,2),(6464,6),(6528,5),(6592,3),(6656,6),(6720,4),(6784,7),(6848,5),(6912,5),(6976,4),(7040,4),(7104,3),(7168,5),(7232,5),(7296,4),(7360,2),(7424,8),(7488,6),(7552,8),(7616,4),(7680,9),(7744,3),(7808,4),(7872,7),(7936,5),(8000,5),(8064,5),(8128,3),(8192,9),(8320,10),(8448,10),(8576,14),(8704,14),(8832,10),(8960,9),(9088,14),(9216,9),(9344,17),(9472,13),(9600,13),(9728,11),(9856,7),(9984,9),(10112,12),(10240,12),(10368,8),(10496,13),(10624,9),(10752,11),(10880,8),(11008,12),(11136,11),(11264,9),(11392,11),(11520,12),(11648,6),(11776,16),(11904,14),(12032,11),(12160,10),(12288,13),(12416,10),(12544,9),(12672,9),(12800,15),(12928,15),(13056,12),(13184,11),(13312,11),(13440,11),(13568,7),(13696,13),(13824,10),(13952,12),(14080,13),(14208,9),(14336,10),(14464,14),(14592,12),(14720,11),(14848,9),(14976,10),(15104,10),(15232,10),(15360,13),(15488,11),(15616,12),(15744,14),(15872,10),(16000,13),(16128,10),(16256,10),(16384,20),(16640,24),(16896,26),(17152,18),(17408,15),(17664,24),(17920,26),(18176,24),(18432,19),(18688,16),(18944,18),(19200,21),(19456,25),(19712,19),(19968,24),(20224,19),(20480,22),(20736,20),(20992,27),(21248,15),(21504,29),(21760,22),(22016,25),(22272,16),(22528,24),(22784,21),(23040,24),(23296,21),(23552,24),(23808,22),(24064,23),(24320,16),(24576,19),(24832,16),(25088,20),(25344,22),(25600,21),(25856,18),(26112,19),(26368,27),(26624,21),(26880,20),(27136,19),(27392,15),(27648,27),(27904,20),(28160,16),(28416,22),(28672,26),(28928,15),(29184,24),(29440,17),(29696,21),(29952,20),(30208,19),(30464,19),(30720,18),(30976,23),(31232,16),(31488,19),(31744,11),(32000,25),(32256,24),(32512,22),(32768,46),(33280,42),(33792,34),(34304,40),(34816,41),(35328,30),(35840,41),(36352,41),(36864,44),(37376,33),(37888,37),(38400,33),(38912,36),(39424,41),(39936,34),(40448,35),(40960,37),(41472,43),(41984,40),(42496,40),(43008,32),(43520,35),(44032,31),(44544,42),(45056,34),(45568,36),(46080,29),(46592,35),(47104,34),(47616,33),(48128,33),(48640,38),(49152,39),(49664,44),(50176,33),(50688,34),(51200,34),(51712,37),(52224,36),(52736,29),(53248,35),(53760,28),(54272,41),(54784,32),(55296,34),(55808,31),(56320,36),(56832,43),(57344,36),(57856,40),(58368,23),(58880,38),(59392,40),(59904,31),(60416,33),(60928,33),(61440,27),(61952,32),(62464,31),(62976,34),(63488,42),(64000,24),(64512,27),(65024,33),(65536,58),(66560,69),(67584,61),(68608,55),(69632,64),(70656,65),(71680,64),(72704,64),(73728,57),(74752,67),(75776,55),(76800,68),(77824,58),(78848,59),(79872,61),(80896,58),(81920,64),(82944,55),(83968,55),(84992,54),(86016,55),(87040,63),(88064,55),(89088,57),(90112,63),(91136,53),(92160,69),(93184,57),(94208,56),(95232,60),(96256,49),(97280,57),(98304,53),(99328,50),(100352,58),(101376,62),(102400,46),(103424,56),(104448,53),(105472,50),(106496,59),(107520,49),(108544,52),(109568,50),(110592,54),(111616,60),(112640,44),(113664,47),(114688,50),(115712,51),(116736,53),(117760,46),(118784,52),(119808,52),(120832,54),(121856,53),(122880,56),(123904,47),(124928,57),(125952,47),(126976,45),(128000,51),(129024,57),(130048,41),(131072,97),(133120,94),(135168,108),(137216,94),(139264,99),(141312,95),(143360,81),(145408,100),(147456,94),(149504,89),(151552,94),(153600,89),(155648,89),(157696,93),(159744,85),(161792,88),(163840,75),(165888,84),(167936,84),(169984,91),(172032,80),(174080,83),(176128,84),(178176,100),(180224,75),(182272,76),(184320,86),(186368,78),(188416,84),(190464,80),(192512,76),(194560,75),(196608,86),(198656,76),(200704,71),(202752,71),(204800,82),(206848,85),(208896,91),(210944,59),(212992,84),(215040,67),(217088,81),(219136,79),(221184,72),(223232,72),(225280,76),(227328,78),(229376,86),(231424,55),(233472,72),(235520,58),(237568,66),(239616,81),(241664,78),(243712,76),(245760,61),(247808,74),(249856,66),(251904,72),(253952,71),(256000,65),(258048,65),(260096,65),(262144,141),(266240,146),(270336,124),(274432,138),(278528,134),(282624,132),(286720,123),(290816,110),(294912,136),(299008,121),(303104,135),(307200,120),(311296,129),(315392,133),(319488,121),(323584,138),(327680,113),(331776,125),(335872,125),(339968,123),(344064,125),(348160,129),(352256,113),(356352,109),(360448,112),(364544,116),(368640,122),(372736,105),(376832,120),(380928,113),(385024,111),(389120,121),(393216,110),(397312,105),(401408,99),(405504,113),(409600,112),(413696,110),(417792,103),(421888,109),(425984,106),(430080,125),(434176,118),(438272,88),(442368,108),(446464,110),(450560,93),(454656,99),(458752,103),(462848,99),(466944,106),(471040,111),(475136,112),(479232,91),(483328,85),(487424,106),(491520,106),(495616,108),(499712,92),(503808,95),(507904,94),(512000,97),(516096,111),(520192,93),(524288,195),(532480,171),(540672,201),(548864,175),(557056,190),(565248,193),(573440,187),(581632,183),(589824,182),(598016,198),(606208,177),(614400,170),(622592,163),(630784,172),(638976,161),(647168,169),(655360,184),(663552,163),(671744,166),(679936,159),(688128,163),(696320,173),(704512,168),(712704,155),(720896,178),(729088,159),(737280,146),(745472,151),(753664,165),(761856,158),(770048,150),(778240,172),(786432,163),(794624,145),(802816,156),(811008,138),(819200,166),(827392,145),(835584,141),(843776,155),(851968,144),(860160,133),(868352,148),(876544,152),(884736,134),(892928,144),(901120,148),(909312,145),(917504,143),(925696,139),(933888,153),(942080,110),(950272,126),(958464,158),(966656,149),(974848,118),(983040,123),(991232,143),(999424,125),(1007616,139),(1015808,132),(1024000,120),(1032192,119),(1040384,133),(1048576,241),(1064960,267),(1081344,242),(1097728,252),(1114112,250),(1130496,209),(1146880,229),(1163264,279),(1179648,232),(1196032,210),(1212416,232),(1228800,233),(1245184,215),(1261568,231),(1277952,234),(1294336,218),(1310720,196),(1327104,210),(1343488,222),(1359872,206),(1376256,208),(1392640,192),(1409024,214),(1425408,202),(1441792,204),(1458176,190),(1474560,206),(1490944,192),(1507328,204),(1523712,178),(1540096,190),(1556480,184),(1572864,166),(1589248,182),(1605632,188),(1622016,188),(1638400,176),(1654784,188),(1671168,166),(1687552,176),(1703936,166),(1720320,180),(1736704,158),(1753088,160),(1769472,176),(1785856,164),(1802240,174),(1818624,166),(1835008,158),(1851392,162),(1867776,154),(1884160,166),(1900544,166),(1916928,142),(1933312,166),(1949696,140),(1966080,156),(1982464,144),(1998848,160),(2015232,150),(2031616,158),(2048000,134),(2064384,160),(2080768,136),(2097152,288),(2129920,280),(2162688,286),(2195456,288),(2228224,266),(2260992,264),(2293760,284),(2326528,250),(2359296,244),(2392064,262),(2424832,246),(2457600,234),(2490368,266),(2523136,244),(2555904,232),(2588672,244),(2621440,252),(2654208,210),(2686976,246),(2719744,200),(2752512,232),(2785280,242),(2818048,212),(2850816,208),(2883584,202),(2916352,220),(2949120,206),(2981888,196),(3014656,196),(3047424,204),(3080192,206),(3112960,194),(3145728,196),(3178496,206),(3211264,192),(3244032,192),(3276800,182),(3309568,178),(3342336,176),(3375104,190),(3407872,202),(3440640,166),(3473408,172),(3506176,144),(3538944,184),(3571712,174),(3604480,172),(3637248,154),(3670016,164),(3702784,166),(3735552,174),(3768320,162),(3801088,152),(3833856,158),(3866624,152),(3899392,146),(3932160,158),(3964928,150),(3997696,146),(4030464,152),(4063232,140),(4096000,146),(4128768,144),(4161536,132),(4194304,290),(4259840,270),(4325376,280),(4390912,264),(4456448,270),(4521984,260),(4587520,250),(4653056,248),(4718592,258),(4784128,226),(4849664,220),(4915200,264),(4980736,218),(5046272,200),(5111808,242),(5177344,226),(5242880,202),(5308416,210),(5373952,210),(5439488,192),(5505024,198),(5570560,200),(5636096,186),(5701632,204),(5767168,190),(5832704,186),(5898240,176),(5963776,188),(6029312,178),(6094848,158),(6160384,168),(6225920,188),(6291456,158),(6356992,160),(6422528,154),(6488064,156),(6553600,160),(6619136,150),(6684672,154),(6750208,142),(6815744,154),(6881280,148),(6946816,146),(7012352,148),(7077888,144),(7143424,124),(7208960,136),(7274496,152),(7340032,116),(7405568,126),(7471104,110),(7536640,138),(7602176,136),(7667712,120),(7733248,124),(7798784,122),(7864320,108),(7929856,116),(7995392,138),(8060928,102),(8126464,116),(8192000,114),(8257536,98),(8323072,106),(8388608,236),(8519680,192),(8650752,188),(8781824,200),(8912896,188),(9043968,188),(9175040,192),(9306112,164),(9437184,164),(9568256,174),(9699328,182),(9830400,142),(9961472,158),(10092544,144),(10223616,148),(10354688,138),(10485760,144),(10616832,138),(10747904,142),(10878976,120),(11010048,138),(11141120,122),(11272192,118),(11403264,114),(11534336,122),(11665408,112),(11796480,128),(11927552,102),(12058624,106),(12189696,108),(12320768,102),(12451840,98),(12582912,98),(12713984,104),(12845056,90),(12976128,94),(13107200,82),(13238272,82),(13369344,86),(13500416,88),(13631488,84),(13762560,62),(13893632,68),(14024704,82),(14155776,72),(14286848,86),(14417920,62),(14548992,56),(14680064,72),(14811136,60),(14942208,74),(15073280,52),(15204352,52),(15335424,48),(15466496,56),(15597568,54),(15728640,58),(15859712,56),(15990784,36),(16121856,48),(16252928,48),(16384000,44),(16515072,52),(16646144,46),(16777216,88),(17039360,78),(17301504,84),(17563648,64),(17825792,58),(18087936,64),(18350080,58),(18612224,56),(18874368,58),(19136512,58),(19398656,36),(19660800,52),(19922944,48),(20185088,38),(20447232,34),(20709376,38),(20971520,34),(21233664,24),(21495808,24),(21757952,32),(22020096,26),(22282240,20),(22544384,20),(22806528,22),(23068672,20),(23330816,18),(23592960,14),(23855104,10),(24117248,12),(24379392,12),(24641536,12),(24903680,6),(25165824,8),(25427968,8),(25690112,8),(25952256,6),(26214400,4),(26476544,2),(26738688,4),(27000832,6),(27262976,2),(27525120,2),(27787264,2),(28049408,2),(28311552,2),(29622272,2)]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def foldMRows6:List (ℕ × ℕ):=[(34,1),(38,1),(46,1),(51,1),(57,1),(58,1),(62,1),(69,1),(74,1),(82,1),(85,1),(86,1),(87,1),(93,1),(94,1),(95,1),(106,1),(111,1),(115,1),(118,1),(119,1),(122,1),(123,1),(129,1),(133,1),(135,1),(141,1),(143,1),(145,1),(147,1),(155,1),(159,2),(161,1),(167,1),(177,1),(179,1),(183,1),(185,1),(187,1),(195,1),(201,1),(203,2),(205,1),(207,1),(209,1),(213,1),(215,2),(217,1),(219,2),(221,1),(227,1),(235,1),(237,1),(247,1),(249,1),(253,1),(255,1),(259,1),(263,1),(267,2),(275,1),(279,1),(287,1),(291,1),(295,1),(299,2),(303,3),(307,1),(311,1),(315,1),(319,1),(323,2),(327,2),(331,1),(335,2),(339,1),(343,1),(347,1),(355,1),(359,1),(363,1),(367,1),(371,1),(379,1),(383,2),(387,1),(391,1),(395,3),(399,1),(403,1),(407,1),(411,1),(415,2),(419,1),(423,1),(427,1),(439,1),(447,3),(451,1),(455,2),(459,1),(467,1),(471,2),(475,1),(479,1),(483,2),(487,1),(491,1),(495,1),(499,1),(503,2),(507,1),(511,1),(519,4),(527,2),(535,2),(543,4),(551,2),(559,3),(567,3),(575,1),(583,3),(591,3),(599,1),(615,2),(623,2),(631,2),(639,2),(655,2),(671,3),(679,1),(687,3),(695,2),(703,3),(711,1),(719,2),(727,2),(735,1),(743,1),(751,2),(759,2),(767,2),(775,1),(783,2),(791,3),(799,2),(807,2),(815,2),(823,1),(831,1),(839,1),(847,1),(855,2),(871,3),(879,1),(895,3),(903,2),(911,1),(919,2),(927,2),(935,1),(943,2),(951,1),(959,2),(967,1),(975,1),(983,1),(991,2),(999,1),(1007,2),(1039,2),(1055,2),(1071,2),(1087,3),(1103,1),(1119,2),(1135,3),(1151,4),(1167,3),(1183,2),(1199,3),(1215,3),(1231,1),(1247,3),(1263,3),(1279,3),(1295,1),(1327,2),(1343,4),(1359,5),(1375,1),(1391,4),(1407,4),(1423,3),(1455,1),(1471,3),(1487,1),(1503,1),(1519,3),(1535,2),(1551,2),(1567,3),(1583,1),(1599,2),(1615,1),(1631,1),(1647,3),(1663,3),(1679,2),(1695,2),(1711,2),(1727,2),(1743,1),(1759,2),(1775,2),(1791,1),(1807,3),(1823,2),(1839,2),(1855,3),(1887,1),(1903,3),(1919,2),(1935,2),(1951,3),(1967,4),(1983,2),(1999,1),(2031,1),(2047,3),(2079,4),(2111,1),(2143,3),(2175,6),(2207,5),(2239,2),(2271,3),(2303,2),(2335,4),(2367,2),(2399,1),(2431,3),(2463,3),(2495,4),(2527,5),(2559,2),(2591,6),(2623,3),(2655,4),(2687,1),(2719,1),(2751,2),(2783,4),(2815,1),(2847,3),(2879,2),(2911,4),(2943,4),(2975,2),(3007,6),(3039,2),(3071,4),(3103,4),(3135,5),(3167,4),(3199,3),(3231,1),(3263,4),(3295,4),(3327,1),(3359,3),(3391,3),(3423,5),(3455,4),(3487,1),(3519,2),(3551,2),(3583,1),(3615,5),(3647,1),(3679,4),(3711,1),(3743,3),(3775,2),(3807,3),(3839,3),(3871,3),(3903,2),(3967,4),(3999,4),(4031,2),(4063,4),(4095,2),(4159,3),(4223,7),(4287,3),(4351,7),(4415,5),(4479,6),(4543,2),(4607,7),(4671,3),(4735,6),(4799,4),(4863,7),(4927,4),(4991,1),(5055,4),(5119,3),(5183,7),(5247,4),(5311,7),(5375,6),(5439,2),(5503,3),(5567,6),(5631,5),(5695,2),(5759,3),(5823,5),(5887,1),(5951,7),(6015,6),(6079,4),(6143,3),(6207,6),(6271,1),(6335,3),(6399,1),(6463,6),(6527,6),(6591,4),(6655,3),(6719,3),(6783,5),(6847,1),(6911,3),(6975,3),(7039,5),(7103,6),(7167,2),(7231,5),(7295,3),(7359,3),(7423,7),(7487,3),(7551,2),(7615,2),(7679,3),(7743,3),(7807,5),(7871,4),(7935,2),(7999,4),(8063,4),(8127,2),(8191,5),(8319,6),(8447,7),(8575,9),(8703,6),(8831,4),(8959,7),(9087,9),(9215,6),(9343,7),(9471,3),(9599,9),(9727,5),(9855,6),(9983,6),(10111,6),(10239,6),(10367,5),(10495,6),(10623,8),(10751,3),(10879,8),(11007,5),(11135,7),(11263,5),(11391,8),(11519,3),(11647,9),(11775,7),(11903,4),(12031,6),(12159,6),(12287,4),(12415,7),(12543,2),(12671,5),(12799,6),(12927,5),(13055,3),(13183,3),(13311,10),(13439,4),(13567,6),(13695,4),(13823,3),(13951,6),(14079,5),(14207,6),(14335,6),(14463,6),(14591,3),(14719,6),(14847,2),(14975,6),(15103,5),(15231,4),(15359,5),(15487,3),(15615,5),(15743,3),(15871,5),(15999,3),(16127,5),(16255,5),(16383,5),(16639,11),(16895,9),(17151,8),(17407,7),(17663,10),(17919,7),(18175,7),(18431,8),(18687,8),(18943,10),(19199,11),(19455,5),(19711,8),(19967,10),(20223,5),(20479,8),(20735,9),(20991,8),(21247,3),(21503,10),(21759,5),(22015,7),(22271,6),(22527,9),(22783,6),(23039,8),(23295,4),(23551,8),(23807,4),(24063,5),(24319,8),(24575,6),(24831,7),(25087,8),(25343,6),(25599,6),(25855,6),(26111,7),(26367,6),(26623,4),(26879,5),(27135,5),(27391,11),(27647,3),(27903,4),(28159,5),(28415,4),(28671,6),(28927,6),(29183,7),(29439,4),(29695,6),(29951,5),(30207,7),(30463,6),(30719,5),(30975,3),(31231,4),(31487,9),(31743,4),(31999,8),(32255,4),(32511,3),(32767,2),(33279,11),(33791,7),(34303,8),(34815,10),(35327,10),(35839,8),(36351,8),(36863,7),(37375,6),(37887,7),(38399,10),(38911,7),(39423,9),(39935,6),(40447,9),(40959,7),(41471,7),(41983,7),(42495,6),(43007,9),(43519,8),(44031,7),(44543,8),(45055,4),(45567,6),(46079,8),(46591,9),(47103,7),(47615,5),(48127,5),(48639,6),(49151,7),(49663,4),(50175,3),(50687,6),(51199,8),(51711,3),(52223,6),(52735,4),(53247,6),(53759,7),(54271,7),(54783,4),(55295,3),(55807,6),(56319,7),(56831,3),(57343,3),(57855,3),(58367,2),(58879,5),(59391,2),(59903,5),(60415,5),(60927,3),(61439,5),(61951,7),(62463,2),(62975,4),(63487,4),(63999,1),(64511,4),(65023,5),(65535,3),(66559,6),(67583,4),(68607,7),(69631,3),(70655,8),(71679,8),(72703,2),(73727,6),(74751,5),(75775,6),(76799,3),(77823,2),(78847,5),(79871,3),(80895,3),(81919,2),(82943,4),(83967,2),(84991,3),(86015,1),(87039,4),(88063,3),(89087,1),(90111,1),(91135,1),(92159,1),(96255,2),(98303,1)]
def posWord6:ℕ:=0x40000000000000000000020001000080004000200030001000040004000300020001000080003000300018000c00050003800240014000b000500028001a00100006000300022001300088004c0030001a000900074003a001c000e80080003a002000150009c00580017000d0005800300018000900070003a001b000e000600034001a0012800780048001c000f800ac0048002900110007c0054002c0015800a40052002f0016800d0006200310019800d8006a00330020000e0007a0039001d800f4008a003c00238011400900045002500120009e0047002d8015c00a4005200300017800bc0064002f0018000ec00350018800e4007400330022800e8006c003d001f000f000880045001b800fc0074004c0022000f80090004a002480128009a004700268012c00a0004e002680140009e005e002a0013c00b2005e002c0017400be0066002e8019000c600600034801a400ca0071003c8019000da00840037001c40102007c003e80208010e008400460021c01220042002400124008c004c00248012c009e004900260013c00980051002b8014c00a4004d002b0015c00b80048002b0014c00ca005f002c0016400b6006000300019c00c4006100338019800c400620033801b800ca00680035001e400e80064003d801a400fc007a003a001e8010a0075003d8020c00f4007d004700210010a00900047802300120004400280010c009e004b002800120009c004600298011c00a60053002680144009e0053002b8014800b0005000278016800a6005800298017800b0005e002f0016c00a6005c002f8016400cc006000338017c00cc006500358018000d000670037801a400c4006d003a801ce00d70074803a001a400e8008b8039401a200fa007e003c8021600f10042801dc00f000840045801f4011e007b003b00254013c007e0037002640116008f00488025001200086004c00250010a0090004d80234012200a6004500270012200a3005600258013c00a5004b80248013e00b2004d802a0015a00a3004f80298014600b8005480284015800a30055002c4018c00b6005b802ec018200be005780324015600c3002e801bc00c2005e002f8017000d8006a00350015400b600700037801a800c6006700318017400dc006c002c001d800fa006a00368019c00dc007000388018c00d2006e003c801bc00e200780034801e800e800700036801c40102007d003d801f400fa00710045001e4010a0081003c0021c00f200880037001ec010800860045001f00124008d002080104008200470024001080094003d00260013800a20042001d00120006e00560027001300090004800278014400860054001d8016c00aa005200238011c0098005600258013000a000540027001580098004b00320015000a60050002d8015000a8004b002c0015400ba0059002c8017800b2005e00320014400be0063002f001b000bc00610014800e40066002d0017800e4005e0038001a800d8006800340017000d4006600320017800b0007800360019000d00062003b0019000d40070002e001f000e800640035001c800c400780038001c80114006a003f001c800dc007e0037001b000dc006e0040001d000f40076003a0022000dc0086003900200010000820040001b800f4008a003a00108006c0030002a00110007c0040001b001080084003e002800130005c00500024001580090003e00220010000a400380023000e80090004a002200110008400580027001300084004200220011800740048002200150007c004600200014000a000560025001180088005200240010800940042002c0014800a4003c00290014000880054002e000b000600032000b000980040002e001200098004c00280015000880060001e001a000b000400028001b00078004c00280015000d8004c00240015000b000500020001300080005c002c0018000a80060002a0018000800064002c001d00078006c0028001600098006000260019000a8004800200013000c000680030000f00090006800300014000500028001a000a0007000300016000d00050002800140009000580030001c000a0004800340018000a00068001c0016000b000580030001e000f0004800240014000d00050002c001c0010000300030001600090005800300010000b0004800340010000c000600024000e000b000680034002200090007000240014000e00070002800140009000180014000a000500038001000060009000200020000c0008000100010000a00050001800100008000500028001c00080006000180014000c0002000300018000c0005000300010000a0001000380018000c0005000180014000a0003000100014000a0005000280014000e0005000200008000600050001800180006000400020000c0006000400028000800020002000000008000400030002000040000000200018000c00060000000180008000400030001800080004000200008000800020001000080008000200020000800100002000200008000000000002000080008000400040001800040000000000018000000060002000080008000200010001000080000000200010000400040001000000000000600000000800040000000000000000000040000000000000000000020000800040000000000000000400000000000080004000000010000800040002000000000000000000001000080000000200000001000000000000000008000000020000000000004000000000000000000004000000000000000000001000000000000200000000000000000000000008000000020000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000080000000000000000800000002000000008000400020000
def negWord6:ℕ:=0x8000000040000000000000000200010000800040006000400008000c0004000400010000c0006000500010000c000c00050003000080010000800018001c00080006000180014000800010002000100004000700028000c000a00050001000140004000300018000c000e0006000180010000e0007000300010000c000300040001800060004000380018000a000500038002400100006000200020000e0008000480018000e0007000380024000c0009000380028000e00060003800200010000a000500020000e000b00010000c0008000800020002400080003000280018000e0005000300010000e0006000300010000a000400018002c000a0005000200018000e000600030001800100007000300020000a000400040001000100006000480018000e000500050000c001000090004000140014000800028002c0014000800040001c000e000a0003800200012000b000280014000a000300028000c000a0003000280010000a000600010001800060006000300018000a0006000180010000c000400050000c0006000500030001400040007000200018000c00040003800240006000800028001c000a0008000180020000c0005000300018000c000600028002400060007000300024000e0004000300024000e000600028000800080004000100010000a00030001800080004000300038000c00060005000100018000a0003000180004000a0003000180010000c000600008000c00020006000180010000c0007000080014000600020002800180006000200030001c0008000700018001000020004000380010000c0003000380008000c000500038000c000e0003000100010000400040002000000004000300018000c0004000300008001000020005000080008000400010002000140006000300008001000080001000180010000a0004000200008000c0002000200010000400030000800100004000100008001000060006000100014000800030001800040004000400010000c0004000500030000c00020004000180004000000010001000100006000200010000c0002000000018000800040003000080008000400010001000080004000200018000c000200010001000040006000200010000c0002000100018000400000003000200010000200050002000080000000100018000c0006000100018000c0004000300020000c00040001000180008000400020000000000004000100010000400020001000100004000400010001000080002000200018000000020003000000008000200010000800040004000200010000c0004000100010000800040001000080008000400010001800080006000100018000000040000000100008000400020000000040006000300008000c00060002000200008000400040000800040004000100008000400020002000080004000400010000000040004000100018000000020000000000004000200010001000040002000100008000c000200010001000040000000100008000400020001000000004000200010001000040004000200008000400020001000180008000200010000800000002000100000000800020001000080004000000010000800000000000000000000400020000000000000000200000000000040004000100010000400000001000080004000400010000000000002000000000000000020001000080000000200010000000000000000000008000000000001000100000000200000000000000002000100008000400000000000080004000000010000000000000000000008000400000000000080004000000000000800000000000000008000000000000000000004000000000000000000000000000000000000000000000080004000200000000000000000000000008000400020000000000004000000000000000000000000000000000400000000000000000000200000000000000000000000000000400000000000000004000200000000000000000000000008000000000000000000004000000000000000000000000000000000400000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def triWord6:ℕ:=0x2000000000000000000001000080004000200010001800080002000200018001000080004000180018000c000600028001c0012000a0005800280014000d0008000300018001100098004400260018000d00048003a001d000e000740040001d0010000a8004e002c000b80068002c0018000c000480038001d000d800700030001a000d00094003c0024000e0007c00560024001480088003e002a0016000ac005200290017800b4006800310018800cc006c00350019801000070003d001c800ec007a0045001e0011c008a00480022801280090004f00238016c00ae005200290018000bc005e00320017800c00076001a800c40072003a00198011400740036001e800f8007800440022800dc007e003a002600110007c00480025001240094004d0023801340096005000270013400a0004f002f00150009e0059002f0016000ba005f00330017400c800630030001a400d200650038801e400c8006d0042001b800e20081003e001f401040087004200230010e0091002100120009200460026001240096004f002480130009e004c00288015c00a6005200268015800ae005c00240015800a60065002f8016000b2005b00300018000ce006200308019c00cc006200310019c00dc00650034001a800f200740032001ec00d2007e003d001d000f40085003a801ec0106007a003e802380108008500480023c011800900022001400086004f0025801400090004e00230014c008e005300298013400a2004f00298015c00a4005800280013c00b40053002c0014c00bc0058002f0017800b60053002e0017c00b2006600300019c00be00660032801ac00c000680033801bc00d200620036801d400e6006b003a001d000d200730045801c800ce007b003e801dc010600760021000e8007600410022000f4008e003c001c8011c009a003d001a0012c00840044002300118008e0040002480120007e0045002580104008c004f0020801280086004f002780114009600500024001100098005200248013400a4004a00250012c0098005300280012c00a0004a00268013c00b4005100288015400b00053002680170009400560014000c4005a00270014000a4005e002d001780090005000300018800b80056002d00148009c005a002e0012800d00066002d0018000a4005800300017800a4005c002d0017800b00060002f0014000c80060002d0016800a0006600330018800cc0060002c001a000b4006600340017000d4005800330013800bc006400330019800b000680033000c8005c002e0019000d0006000340012000d0007800380017000a0005c00220020000d80068002e0019000d00068002c001b0007800780038001d000a800540034001f000c000580032001a000d0007000280016001000068002c0018000d80070002c0014000e0005c00360015000d80068002a001a000d8004c002e001a000d00074003000180004000340018000b0005000400014000d000700030001a000c0005800300016000c00048002c0018000e00060002c0016000b000500034001600090006800340014000b000680028001c00080004800380014000e00058002c001a00090003800240016000e00030002c0016000a00058001c001e000900050003400180009000380024001200080003000140004000600038000c0008000200020001400080007000200008000a00050003000100006000700018001400040005000200014000a000200028000c000a0004000300004000a000400028000c00060001000280010000800030002000180008000300018000c0004000300020000c0004000400020000c000200040002800000008000400010000800020001000000008000600010000800040004000000008000c00020003000080000000200020000000040002000200008000800020002000080004000000020000000040002000200000000c00020002000000000000200020000000040000000300008000400000002000000004000200000001000000002000000000000800020000000000004000200000000000000000000000008000400000000000000000000200000000000000000000100000000000020000000080000000000000000800000000000000000000400020000000000000000000010000000000000000000000000000000000000000004000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
theorem triWordEq6:hist17 6 (ds smallR 3)=triWord6:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem posWordEq6:hist17 6 (positiveRail smallB smallR)=posWord6:=by rw [posWordSplit,triWordEq6]; decide +kernel
set_option maxHeartbeats 0 in
theorem negWordEq6:hist17 6 (negativeRail smallB smallR)=negWord6:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem listIdx6P:∀ d ∈ positiveRail smallB smallR,ix 6 d < 1266:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem comp6P:compressed 1266 6 (hist17 6 (positiveRail smallB smallR)) lower=foldPRows6:=by rw [posWordEq6]; decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem listIdx6M:∀ d ∈ negativeRail smallB smallR,ix 6 d < 1266:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem comp6M:compressed 1266 6 (hist17 6 (negativeRail smallB smallR)) upper=foldMRows6:=by rw [negWordEq6]; decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def midTest6 (lo hi:ℕ):Bool :=
  (weightedRun hi foldPRows6+2080)*95 ≤ 30*lo+95*weightedRun hi foldMRows6
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem midOf6 {x lo hi:ℕ} (h0:lo ≤ x) (h1:x ≤ hi) (h:midTest6 lo hi=true) :
    ((Icc 1 x).filter (fun n => sig n=sig 6)).card*95 ≤ 30*x:=by
  apply qMidAt lo hi x h0 h1 (histRailPos railsP.1 listIdx6P posLen comp6P) (histRailNeg railsP.2 listIdx6M negLen comp6M)
  exact by simpa [midTest6,mul_comm] using h
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids6_0:List (ℕ × ℕ):=[(540001,541770),(541771,543743),(543744,545878),(545879,548350),(548351,550378),(550379,552636),(552637,555142),(555143,557055)]
set_option maxHeartbeats 0 in
theorem mid6_0:zGR midTest6 540001 mids6_0=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids6_8:List (ℕ × ℕ):=[(557056,559218),(559219,561535),(561536,564223),(564224,566385),(566386,568879),(568880,571534),(571535,573868),(573869,576522)]
set_option maxHeartbeats 0 in
theorem mid6_8:zGR midTest6 557056 mids6_8=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids6_16:List (ℕ × ℕ):=[(576523,579362),(579363,582079),(582080,584896),(584897,588098),(588099,591090),(591091,594340),(594341,598006),(598007,601343)]
set_option maxHeartbeats 0 in
theorem mid6_16:zGR midTest6 576523 mids6_16=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids6_24:List (ℕ × ℕ):=[(601344,605166),(605167,608650),(608651,612456),(612457,616036),(616037,619852),(619853,623615),(623616,627455),(627456,631210)]
set_option maxHeartbeats 0 in
theorem mid6_24:zGR midTest6 601344 mids6_24=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids6_32:List (ℕ × ℕ):=[(631211,635208),(635209,639048),(639049,643252),(643253,647170),(647171,651645),(651646,655786),(655787,660402),(660403,664836)]
set_option maxHeartbeats 0 in
theorem mid6_32:zGR midTest6 631211 mids6_32=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids6_40:List (ℕ × ℕ):=[(664837,669828),(669829,674559),(674560,679812),(679813,684957),(684958,690018),(690019,695500),(695501,700861),(700862,706170)]
set_option maxHeartbeats 0 in
theorem mid6_40:zGR midTest6 664837 mids6_40=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids6_48:List (ℕ × ℕ):=[(706171,712136),(712137,718228),(718229,724223),(724224,730162),(730163,736734),(736735,743422),(743423,749938),(749939,756646)]
set_option maxHeartbeats 0 in
theorem mid6_48:zGR midTest6 706171 mids6_48=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def mids6_56:List (ℕ × ℕ):=[(756647,763404),(763405,770270),(770271,777781),(777782,785478),(785479,793138),(793139,800000)]
set_option maxHeartbeats 0 in
theorem mid6_56:zGR midTest6 756647 mids6_56=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem qMid6 (x:ℕ) (h0:540001 ≤ x) (h1:x < 800001) :
    ((Icc 1 x).filter (fun n => sig n=sig 6)).card*95 ≤ 30*x:=by
  by_cases hh0:x < 557056
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid6_0 (show 540001 ≤ x by omega) (show x < zNS 540001 mids6_0 from hh0)
    exact midOf6 hl hr ht
  by_cases hh8:x < 576523
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid6_8 (show 557056 ≤ x by omega) (show x < zNS 557056 mids6_8 from hh8)
    exact midOf6 hl hr ht
  by_cases hh16:x < 601344
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid6_16 (show 576523 ≤ x by omega) (show x < zNS 576523 mids6_16 from hh16)
    exact midOf6 hl hr ht
  by_cases hh24:x < 631211
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid6_24 (show 601344 ≤ x by omega) (show x < zNS 601344 mids6_24 from hh24)
    exact midOf6 hl hr ht
  by_cases hh32:x < 664837
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid6_32 (show 631211 ≤ x by omega) (show x < zNS 631211 mids6_32 from hh32)
    exact midOf6 hl hr ht
  by_cases hh40:x < 706171
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid6_40 (show 664837 ≤ x by omega) (show x < zNS 664837 mids6_40 from hh40)
    exact midOf6 hl hr ht
  by_cases hh48:x < 756647
  · obtain ⟨l,h,hl,hr,ht⟩:=covered mid6_48 (show 706171 ≤ x by omega) (show x < zNS 706171 mids6_48 from hh48)
    exact midOf6 hl hr ht
  obtain ⟨l,h,hl,hr,ht⟩:=covered mid6_56 (show 756647 ≤ x by omega) (show x < zNS 756647 mids6_56 from h1)
  exact midOf6 hl hr ht
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def nearPairs (C:ℕ→Bool) (x p:ℕ):Finset ℕ:=(Ioc p (x/p)).filter (fun q => C q=true)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem nearPairs_sound (P:Finset ℕ) (C:ℕ→Bool) (x:ℕ)
    (hP:∀ p:ℕ,p.Prime→p*p ≤ x→p ∈ P)
    (hC:∀ q:ℕ,q.Prime→q ≤ x/2→C q=true) :
    ((Icc 1 x).filter (fun n => sig n=sig 6)).card ≤ ∑ p ∈ P,(nearPairs C x p).card:=by
  let E:=P.biUnion fun p => (nearPairs C x p).image (p*·)
  calc
    _ ≤ E.card:=by
      apply card_le_card
      intro n hn
      obtain ⟨hl,hu⟩:=mem_Icc.mp (mem_filter.mp hn).1
      obtain ⟨p,q,hp,hq,hlt,rfl⟩:=sig_semiprime (by omega) (mem_filter.mp hn).2
      have hm:=Nat.mul_le_mul_left p hlt.le
      have hp0:=hp.pos
      have hq0:=hq.pos
      have hqp:q ≤ x/p:=(Nat.le_div_iff_mul_le hp0).2 (by simpa [Nat.mul_comm] using hu)
      have hqx:q ≤ x/2:=by
        apply (Nat.le_div_iff_mul_le (by decide:0 < 2)).2
        simpa [Nat.mul_comm] using (Nat.mul_le_mul_right q hp.two_le).trans hu
      apply mem_biUnion.mpr
      refine ⟨p,hP p hp (hm.trans hu),mem_image.mpr ⟨q,?_,rfl⟩⟩
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlt,hqp⟩,hC q hq hqx⟩
    _ ≤ ∑ p ∈ P,((nearPairs C x p).image (p*·)).card:=card_biUnion_le
    _ ≤ _:=sum_le_sum (fun p _ => card_image_le)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def nearPs:List ℕ:=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def nearSub (x p:ℕ):ℕ:=if p < x/p then Dec02Bits.fastRank (x/p+1)-Dec02Bits.fastRank (p+1) else 0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def nearCheck (lo hi:ℕ):Bool:=hi ≤ 540000 && 95*((nearPs.map (nearSub hi)).sum) ≤ 30*lo
set_option maxHeartbeats 0 in
theorem nearPsAll:∀ j:Fin 736,j.val.Prime→j.val ∈ nearPs:=by decide +kernel
set_option maxHeartbeats 0 in
theorem nearPsUniq:nearPs.Nodup:=by decide +kernel
set_option maxHeartbeats 0 in
theorem nearPsLe:∀ p ∈ nearPs,2 ≤ p∧p < 736:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem nearSub_eq (x p:ℕ) (h:x ≤ 540000) (hp:2 ≤ p∧p < 736) :
    (nearPairs Dec02Bits.nearBit x p).card=nearSub x p:=by
  unfold nearSub
  split
  next hx =>
    have hb:x/p ≤ 270000:=Nat.div_le_of_le_mul (by have:=Nat.mul_le_mul_right 270000 hp.1; omega)
    rw [nearPairs,Dec02Bits.countIoc_eq_rank,← Dec02Bits.fastRank_eq _ (by omega:x/p+1 ≤ 270001),
      ← Dec02Bits.fastRank_eq _ (by omega:p+1 ≤ 270001)]
  next hx =>
    have hI:Ioc p (x/p)=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have:=mem_Ioc.mp hi
      omega
    simp [nearPairs,hI]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem nearAt (x:ℕ) (hx:x ≤ 540000) :
    ((Icc 1 x).filter (fun n => sig n=sig 6)).card ≤ (nearPs.map (nearSub x)).sum:=by
  calc
    _ ≤ ∑ p ∈ nearPs.toFinset,(nearPairs Dec02Bits.nearBit x p).card:=by
      apply nearPairs_sound
      · intro p hp hxy
        have hp':p < 736:=by nlinarith
        exact List.mem_toFinset.mpr (nearPsAll ⟨p,hp'⟩ hp)
      · intro q hq hqy
        exact Dec02Bits.nearBit_prime q hq (by omega)
    _=_:=by
      rw [List.sum_toFinset _ nearPsUniq]
      congr 1
      apply List.map_congr_left
      intro p hp
      exact nearSub_eq x p hx (nearPsLe p hp)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def nearRows:List (ℕ × ℕ):=[(3001,3438),(3439,3997),(3998,4680),(4681,5508),(5509,6540),(6541,7834),(7835,9504),(9505,11580),(11581,14254),(14255,17752),(17753,22402),(22403,28530),(28531,36825),(36826,48057),(48058,63750),(63751,85672),(85673,116742),(116743,161725),(161726,227685),(227686,325914),(325915,474386),(474387,540000)]
set_option maxHeartbeats 0 in
theorem nearRowsOK:zGR nearCheck 3001 nearRows=true:=by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem qNear (x:ℕ) (h1:3000 < x) (h2:x < zNS 3001 nearRows) :
    ((Icc 1 x).filter (fun n => sig n=sig 6)).card*95 ≤ 30*x:=by
  obtain ⟨lo,hi,hlo,hhi,hh⟩:=covered nearRowsOK (show 3001 ≤ x by omega) h2
  simp only [nearCheck,Bool.and_eq_true,decide_eq_true_eq] at hh
  have hm:((Icc 1 x).filter (fun n => sig n=sig 6)).card ≤
      ((Icc 1 hi).filter (fun n => sig n=sig 6)).card :=
    card_le_card (filter_subset_filter _ (Icc_subset_Icc_right hhi))
  have:=nearAt hi hh.1
  omega
theorem allCutoffs (j:ℕ) (hj:3000 < j) :
    ((Icc 1 j).filter (fun n => sig n=sig 6)).card*95 ≤ 30*j:=by
  by_cases hn:j < 540001
  · exact qNear j hj (show j < zNS 3001 nearRows from hn)
  by_cases hm:j < 800001
  · exact qMid6 j (by omega) hm
  by_cases hf:32575034 ≤ j
  · exact qFar j hf
  · exact qMid5 j (by omega) (by omega)
end Dec02Sieve
theorem OMAR1.h1_proof:OMAR1.H1:=by
  intro j hj
  exact Dec02Sieve.allCutoffs j hj
open Finset
namespace TripleCensus
def slice (i w z:ℕ):=z / 2^i%2^w
lemma slice_test (i w z j:ℕ) :
    (slice i w z).testBit j=(decide (j < w) && z.testBit (i+j)):=by
  rw [slice,← Nat.shiftRight_eq_div_pow,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
lemma slice_mod {i w n z:ℕ} (h:i+w ≤ n) :
    slice i w (z%2^n)=slice i w z:=by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj:j < w
  · have hij:i+j < n:=by omega
    simp [slice_test,Nat.testBit_mod_two_pow,hj,hij]
  · simp [slice_test,hj]
lemma slice_first (w z:ℕ):slice 0 w z=z%2^w:=by simp [slice]
lemma slice_low (i w u a z:ℕ) (ha:a < 2^i) :
    slice (i+u) w (a+2^i*z)=slice u w z:=by
  rw [slice,pow_add,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt ha,zero_add,slice]
lemma expand (i w x:ℕ):x%2^(i+w)=x%2^i+2^i*slice i w x:=by
  rw [slice,pow_add,← Nat.mod_mul_right_div_self]
  conv_lhs => rw [← Nat.mod_add_div (x%_) (2^i)]
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]
lemma slice_add (k w x y:ℕ)
    (h:∀ j ≤ k,slice (w*j) w x+slice (w*j) w y < 2^w) :
    slice (w*k) w (x+y)=slice (w*k) w x+slice (w*k) w y:=by
  suffices hh:∀ n ≤ k+1,(x+y)%2^(w*n)=x%2^(w*n)+y%2^(w*n) by
    have hu:=hh (k+1) le_rfl
    rw [Nat.mul_succ,expand,expand,expand,hh k (by omega)] at hu
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^(w*k) by positivity)
    rw [mul_add]
    omega
  intro n hn
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    have hl:=Nat.mod_lt (x+y) (show 0 < 2^(w*n) by positivity)
    rw [ih (by omega)] at hl
    have ht:=Nat.mul_le_mul_left (2^(w*n)) (h n (by omega))
    rw [Nat.mul_succ] at ht
    rw [Nat.mul_succ,Nat.add_mod,expand (w*n) w x,expand (w*n) w y]
    apply Nat.mod_eq_of_lt
    rw [pow_add]
    rw [mul_add] at ht
    omega
def grid (d k:ℕ):=((1<<<(d*k))-1)/((1<<<d)-1)
lemma grid_eq (d k:ℕ) (_hd:0 < d) :
    grid d k*(2^d-1)=2^(d*k)-1:=by
  have he:(2^d-1) ∣ 2^(d*k)-1:=by
    rw [pow_mul]
    exact Nat.sub_dvd_pow_sub_pow (2^d) 1 k |>.trans (by simp)
  simp only [grid,Nat.shiftLeft_eq,one_mul]
  exact Nat.div_mul_cancel he
lemma grid_succ (d k:ℕ) (hd:0 < d) :
    grid d (k+1)=1+2^d*grid d k:=by
  have hd':=Nat.one_lt_two_pow hd.ne'
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^d-1 by omega)
  rw [grid_eq _ _ hd,add_mul,one_mul,mul_assoc,grid_eq _ _ hd,Nat.mul_succ,
    pow_add,Nat.mul_sub,mul_one]
  have hk:=Nat.two_pow_pos (d*k)
  have he:=Nat.mul_le_mul_left (2^d) hk
  change 2^d*1 ≤ _ at he
  rw [mul_one] at he
  rw [mul_comm (2^(d*k))]
  omega
lemma slice_grid (d k i a:ℕ) (hd:0 < d) (hi:i < k) (ha:a < 2^d) :
    slice (d*i) d (a*grid d k)=a:=by
  induction i generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      rw [mul_zero,slice_first,grid_succ _ _ hd,mul_add,mul_one,mul_left_comm a (2^d),
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [grid_succ _ _ hd,mul_add a,mul_one,mul_left_comm a (2^d),Nat.mul_succ,
        add_comm (d*i),slice_low _ _ _ _ _ ha]
      exact ih k (by omega)
lemma grid_bit (d k j:ℕ) (hd:0 < d) (hj:j < d*k) :
    (grid d k).testBit j=true ↔ d ∣ j:=by
  have h:=slice_grid d k (j/d) 1 hd ((Nat.div_lt_iff_lt_mul hd).mpr
    (by simpa [mul_comm] using hj)) (Nat.one_lt_two_pow hd.ne')
  rw [one_mul] at h
  have hr:=congrArg (fun u:ℕ => u.testBit (j%d)) h
  change (slice _ _ _).testBit _=(2^0:ℕ).testBit (j%d) at hr
  rw [slice_test,Nat.testBit_two_pow,Nat.div_add_mod] at hr
  simp only [Nat.mod_lt j hd,decide_true,Bool.true_and] at hr
  rw [hr,decide_eq_true_eq,eq_comm,Nat.dvd_iff_mod_eq_zero]
def pop (x i n:ℕ):=∑ j ∈ range n,if x.testBit (i+j) then 1 else 0
lemma pop_split (x i m n:ℕ):pop x i (m+n)=pop x i m+pop x (i+m) n:=by
  simp only [pop,Finset.sum_range_add,add_assoc]
lemma pop_bound (x i n:ℕ):pop x i n ≤ n:=by
  calc
    _ ≤ ∑ _j ∈ range n,1:=Finset.sum_le_sum fun _ _ => by split<;>simp
    _=_:=by simp
def stage (n w a:ℕ):ℕ :=
  let m:=((1<<<n)-1)/((1<<<w)+1)
  (a &&& m)+((a>>>w) &&& m)
lemma stage_mask (n w j:ℕ) (hw:0 < w) (hn:2*w ∣ n) (hj:(2*w)*(j+1) ≤ n) :
    slice (2*w*j) (2*w) (((1<<<n)-1)/((1<<<w)+1))=2^w-1:=by
  obtain ⟨k,rfl⟩:=hn
  have hi:j < k:=Nat.le_of_mul_le_mul_left hj (by positivity)
  have hw':=Nat.one_lt_two_pow hw.ne'
  have he:2^(2*w)-1=(2^w - 1)*(2^w+1):=by
    rw [two_mul,pow_add,Nat.sub_mul,one_mul,mul_add,mul_one]
    omega
  have hh:((1<<<(2*w*k))-1)/((1<<<w)+1)=(2^w-1)*grid (2*w) k:=by
    simp only [Nat.shiftLeft_eq,one_mul]
    apply Nat.div_eq_of_eq_mul_left (by positivity)
    rw [mul_comm _ (grid _ _),mul_assoc (grid _ _),← he,grid_eq _ _ (by positivity)]
  rw [hh]
  apply slice_grid _ _ _ _ (by positivity) hi
  rw [two_mul,pow_add]
  have hm:=Nat.mul_le_mul_left (2^w) (Nat.one_le_of_lt hw')
  rw [mul_one] at hm
  omega
lemma stage_and (n w a j:ℕ) (hw:0 < w) (hn:2*w ∣ n) (hj:(2*w)*(j+1) ≤ n) :
    slice (2*w*j) (2*w) (a &&& (((1<<<n)-1)/((1<<<w)+1))) =
      slice (2*w*j) w a:=by
  apply Nat.eq_of_testBit_eq
  intro i
  have hi:=congrArg (fun z:ℕ => z.testBit i) (stage_mask n w j hw hn hj)
  change (slice _ _ _).testBit i=(2^w - 1:ℕ).testBit i at hi
  rw [slice_test,Nat.testBit_two_pow_sub_one] at hi
  rw [slice_test,Nat.testBit_and,slice_test]
  rw [Bool.and_left_comm,hi,Bool.and_comm]
def PopRows (n w a x:ℕ):=∀ j:ℕ,w*(j+1) ≤ n→slice (w*j) w a=pop x (w*j) w
lemma pop_start (n x:ℕ):PopRows n 1 x x:=by
  intro j _
  rw [pop,Finset.sum_range_one]
  simp [slice,← Nat.shiftRight_eq_div_pow]
  have he:x.testBit j=decide ((x>>>j)%2=1):=by
    rw [← Nat.testBit_zero,Nat.testBit_shiftRight,add_zero]
  simp only [he,decide_eq_true_eq]
  have hs:(x>>>j)%2 < 2:=Nat.mod_lt _ (by decide)
  split<;>omega
lemma pop_stage (n w a x:ℕ) (hw:0 < w) (hn:2*w ∣ n) (ha:PopRows n w a x) :
    PopRows n (2*w) (stage n w a) x:=by
  intro j hj
  let m:ℕ:=((1<<<n)-1)/((1<<<w)+1)
  have d (k:ℕ) (hk:k ≤ j) :
      slice (2*w*k) (2*w) (a &&& m)+slice (2*w*k) (2*w) ((a>>>w) &&& m) =
        pop x (2*w*k) (2*w):=by
    have h:2*w*(k+1) ≤ n:=le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hk)) hj
    have hs:slice (2*w*k) w (a>>>w)=slice (2*w*k+w) w a:=by
      rw [slice,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,slice,pow_add,mul_comm (2^w)]
    rw [stage_and n w a k hw hn h,stage_and n w (a>>>w) k hw hn h,hs]
    have e:2*w*k=w*(2*k):=by ring
    rw [e,← Nat.mul_succ,ha (2*k) (by nlinarith),ha (2*k+1) (by nlinarith)]
    rw [Nat.mul_succ,← pop_split,← two_mul]
  rw [stage,slice_add]
  · exact d j le_rfl
  · intro k hk
    rw [d k hk]
    exact lt_of_le_of_lt (pop_bound _ _ _) (Nat.lt_two_pow_self)
def bulk (n a:ℕ):=stage n 16 (stage n 8 (stage n 4 (stage n 2 (stage n 1 a))))
lemma bulk_rows (n a:ℕ) (h:32 ∣ n):PopRows n 32 (bulk n a) a :=
  pop_stage n 16 _ _ (by decide) h
    (pop_stage n 8 _ _ (by decide) (dvd_trans (by decide) h)
      (pop_stage n 4 _ _ (by decide) (dvd_trans (by decide) h)
        (pop_stage n 2 _ _ (by decide) (dvd_trans (by decide) h)
          (pop_stage n 1 _ _ (by decide) (dvd_trans (by decide) h) (pop_start n a)))))
def kPref (n a:ℕ) :=
  let v:=bulk n a
  ((v<<<n)-v)/((1<<<32)-1)%(1<<<n)
lemma shift_band (x n i w:ℕ) (h:i+w ≤ n) :
    slice i w (x*2^n)=0:=by
  rw [← slice_mod h,Nat.mul_mod_left]
  simp [slice]
lemma prefix_word (n a j:ℕ) (hn:32 ∣ n) (hn':n < 2^32) (hj:32*(j+1) ≤ n) :
    slice (32*j) 32 (kPref n a)=pop a 0 (32*(j+1)):=by
  let v:=bulk n a
  let r:=((v<<<n)-v)/((1<<<32)-1)
  have he:v+r*2^32=r+v*2^n:=by
    obtain ⟨k,rfl⟩:=hn
    have hh:r=v*grid 32 k:=by
      simp only [r,Nat.shiftLeft_eq,one_mul]
      apply Nat.div_eq_of_eq_mul_left (by decide)
      rw [mul_assoc,grid_eq 32 k (by decide),Nat.mul_sub,mul_one]
    rw [hh]
    have hh':v*grid 32 k*(2^32-1)=v*(2^(32*k)-1):=by
      rw [mul_assoc,grid_eq 32 k (by decide)]
    rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one] at hh'
    have h1:=Nat.mul_le_mul_left v (show 1 ≤ 2^(32*k) from Nat.one_le_two_pow)
    rw [mul_one] at h1
    omega
  change slice (32*j) 32 (r%(1<<<n))=_
  rw [Nat.shiftLeft_eq,one_mul,slice_mod (by omega)]
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have prev (i:ℕ) (h:i ≤ j) :
        slice (32*i) 32 (r*2^32)=pop a 0 (32*i):=by
      cases i with
      | zero => rw [mul_zero,shift_band _ _ _ _ (by decide)]; simp [pop]
      | succ i =>
        rw [mul_comm r (2^32),← zero_add (2^32*r),Nat.mul_succ,add_comm _ 32,
          slice_low _ _ _ _ _ (by positivity)]
        rw [add_comm 32,← Nat.mul_succ]
        exact ih i (by omega) (by omega)
    have step (i:ℕ) (h:i ≤ j) :
        slice (32*i) 32 v+slice (32*i) 32 (r*2^32)=pop a 0 (32*(i+1)):=by
      rw [bulk_rows n a hn _ (by omega),prev i h,Nat.mul_succ,pop_split,zero_add,add_comm]
    have hcarry (i:ℕ) (h:i ≤ j) :
        slice (32*i) 32 v+slice (32*i) 32 (r*2^32) < 2^32:=by
      rw [step i h]
      exact lt_of_le_of_lt (pop_bound _ _ _) (by omega)
    rw [← step j le_rfl,← slice_add _ _ _ _ hcarry,he,← slice_mod (n:=n) (z:=r+v*2^n) (by omega),
      Nat.add_mul_mod_self_right,slice_mod (by omega)]
def snip (t i:ℕ):=((t>>>(i/8192*8192))%(1<<<8192))>>>(i%8192)
def rr (a t i:ℕ) :=
  let k:=i/32*32
  let br:=(snip t k)%(1<<<32)
  let b:=((snip a k)%(1<<<32))>>>(i%32)
  br - bulk 32 b
lemma snip_eq (a i:ℕ) (hi:32 ∣ i) :
    snip a i%(1<<<32)=slice i 32 a:=by
  have hd:32 ∣ i%8192:=(Nat.dvd_mod_iff (by decide:32 ∣ 8192)).mpr hi
  have hm:=Nat.mod_lt i (by decide:0 < 8192)
  have hs:i%8192+32 ≤ 8192:=by omega
  simp only [snip,Nat.shiftLeft_eq,one_mul,Nat.shiftRight_eq_div_pow]
  change slice (i%8192) 32 ((a / 2^(i/8192*8192))%2^8192)=_
  rw [slice_mod hs,slice,Nat.div_div_eq_div_mul,← pow_add,
    Nat.div_add_mod' i 8192,slice]
lemma bulk_eq (x:ℕ):bulk 32 x=pop x 0 32:=by
  have h:=bulk_rows 32 x (by decide) 0 (by decide)
  rw [mul_zero,slice_first] at h
  have bound (y:ℕ):stage 32 16 y < 2^32:=by
    dsimp only [stage]
    exact lt_of_le_of_lt (Nat.add_le_add Nat.and_le_right Nat.and_le_right) (by decide)
  rwa [Nat.mod_eq_of_lt (show bulk 32 x < 2^32 from bound _)] at h
lemma rr_eq (a n i:ℕ) (hn:32 ∣ n) (hn':n < 2^32) (hi:i < n) :
    rr a (kPref n a) i=pop a 0 i:=by
  have hk:32 ∣ i/32*32:=dvd_mul_left _ _
  have hx:i/32*32+i%32=i:=Nat.div_add_mod' i 32
  have hm:32*(i/32+1) ≤ n:=by omega
  let b:=slice (i/32*32) 32 a>>>(i%32)
  have eq:pop b 0 32=pop a i (32-i%32):=by
    rw [pop,pop]
    refine Finset.sum_subset (s₁:=Finset.range (32-i%32)) (s₂:=Finset.range 32)
      (Finset.range_mono (Nat.sub_le _ _)) ?_ |>.symm.trans ?_
    · intro j hj hh
      simp only [Finset.mem_range] at hj hh
      simp only [b,Nat.testBit_shiftRight,slice_test,zero_add]
      simp [show ¬i%32+j < 32 by omega]
    · apply Finset.sum_congr rfl
      intro j hj
      have h:=Finset.mem_range.mp hj
      simp only [b,Nat.testBit_shiftRight,slice_test,zero_add]
      rw [decide_eq_true (by omega:i%32+j < 32),Bool.true_and,
        ← add_assoc,hx]
  dsimp only [rr]
  rw [snip_eq _ _ hk,snip_eq _ _ hk,bulk_eq b,eq,mul_comm (i/32),
    prefix_word _ _ _ hn hn' hm]
  rw [show 32*(i/32+1)=i+(32-i%32) by omega,pop_split,zero_add,
    Nat.add_sub_cancel]
def fromQ (q n i:ℕ):=if i < n then grid q ((n-1-i)/q+1)<<<i else 0
def firstD (b q:ℕ):=(q-b%q)%q
def marks (b n q:ℕ):=fromQ q n (if b ≤ q*q+q then q*q+q-b else firstD b q)
def forbid (b n q:ℕ):=fromQ q n (firstD b q)
lemma fromQ_bit (q n i j:ℕ) (hq:0 < q) (hj:j < n) :
    (fromQ q n i).testBit j=true ↔ i ≤ j∧q ∣ j-i:=by
  by_cases h:i < n
  · have hh:j-i < q*((n-1-i)/q+1):=by
      have hh:=Nat.mod_lt (n-1-i) hq
      have he:=Nat.div_add_mod (n-1-i) q
      rw [Nat.mul_succ]
      omega
    rw [fromQ,if_pos h,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
      grid_bit _ _ _ hq hh]
  · have hi:¬ i ≤ j:=by omega
    simp [fromQ,h,hi]
lemma firstD_dvd (b q:ℕ) (hq:0 < q):q ∣ b+firstD b q:=by
  have hb:=Nat.mod_lt b hq
  rw [firstD,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mod_mod]
  by_cases h:b%q=0
  · simp [h]
  · rw [Nat.mod_eq_of_lt (by omega:q-b%q < q),Nat.add_sub_of_le hb.le,Nat.mod_self]
lemma at_first (b q i j:ℕ) (hq:q ∣ b+i) :
    i ≤ j∧q ∣ j-i ↔ i ≤ j∧q ∣ b+j:=by
  refine and_congr_right (fun h => ?_)
  rw [Nat.dvd_add_iff_right hq,add_assoc,Nat.add_sub_of_le h]
lemma forbid_bit (b n q j:ℕ) (hq:0 < q) (hj:j < n) :
    (forbid b n q).testBit j=true ↔ q ∣ b+j:=by
  rw [forbid,fromQ_bit _ _ _ _ hq hj,at_first _ _ _ _ (firstD_dvd b q hq)]
  refine and_iff_right_of_imp ?_
  intro hd
  by_contra! h
  have hu:=Nat.dvd_sub (firstD_dvd b q hq) hd
  have he:=Nat.le_of_dvd (show 0 < b+firstD b q-(b+j) by omega) hu
  have hm:firstD b q < q:=Nat.mod_lt _ hq
  omega
lemma marks_bit (b n q j:ℕ) (hq:0 < q) (hj:j < n) :
    (marks b n q).testBit j=true ↔ q*q < b+j∧q ∣ b+j:=by
  rw [marks]
  split
  · rename_i h
    have hh:q ∣ b+(q*q+q-b):=by
      rw [Nat.add_sub_of_le h]
      exact Nat.dvd_add (dvd_mul_right _ _) (dvd_refl _)
    rw [fromQ_bit _ _ _ _ hq hj,at_first _ _ _ _ hh]
    refine and_congr_left (fun hd => ?_)
    constructor
    · omega
    · intro he
      have hq':=Nat.le_of_dvd (show 0 < b+j-q*q by omega) (Nat.dvd_sub hd (dvd_mul_right q q))
      omega
  · rename_i h
    exact (forbid_bit b n q j hq hj).trans (and_iff_right (by omega:q*q < b+j)).symm
def step (b n p:ℕ) (wv:ℕ × ℕ) (q:ℕ) :=
  let (w,v):=wv
  if q ≤ p then (w,v|||forbid b n q) else
  let z:=marks b n q
  (w|||z,v|||(w &&& z)|||(if q*q*q < b+n then forbid b n (q*q) else 0))
def live (b n p:ℕ) (rs:List ℕ) :=
  rs.takeWhile fun q => decide (q*q < b+n ∨ q ≤ p)
def sieve (b n p:ℕ) (rs:List ℕ):ℕ :=
  let (w,v):=(live b n p rs).foldl (step b n p) (0,0)
  w^^^(w &&& v)
def hit (p m q:ℕ):=p < q∧q*q < m∧q ∣ m
def barred (p m u q:ℕ):=(q ≤ p∧q ∣ m) ∨ (p < q∧q*q*q < u∧q*q ∣ m)
def reject (p m u:ℕ) (rs:List ℕ) :=
  (∃ q ∈ rs,barred p m u q) ∨ (∃ q ∈ rs,∃ r ∈ rs,q ≠ r∧hit p m q∧hit p m r)
lemma step_bit (b n p w v q j:ℕ) (hq:0 < q) (hj:j < n) :
    ((step b n p (w,v) q).1.testBit j=true ↔ w.testBit j=true ∨ hit p (b+j) q) ∧
    ((step b n p (w,v) q).2.testBit j=true ↔ v.testBit j=true ∨
       (w.testBit j=true∧hit p (b+j) q) ∨ barred p (b+j) (b+n) q):=by
  by_cases h:q ≤ p
  · simp [step,h,Nat.testBit_or,forbid_bit b n q j hq hj,hit,barred,not_lt.mpr h]
  · have hp:p < q:=by omega
    by_cases he:q*q*q < b+n
    · simp [step,h,he,Nat.testBit_or,Nat.testBit_and,marks_bit b n q j hq hj,
        forbid_bit b n (q*q) j (by positivity) hj,hit,barred,hp,or_assoc]
    · simp [step,h,he,Nat.testBit_or,Nat.testBit_and,marks_bit b n q j hq hj,hit,barred,hp]
lemma reject_append (p m u q:ℕ) (rs:List ℕ) (hq:q ∉ rs) :
    reject p m u (rs ++ [q]) ↔ reject p m u rs ∨
    ((∃ r ∈ rs,hit p m r)∧hit p m q) ∨ barred p m u q:=by
  simp only [reject,List.mem_append,List.mem_singleton]
  grind
lemma accum_bit (b n p j:ℕ) (hj:j < n) (rs:List ℕ)
    (hu:rs.Nodup) (hs:∀ q ∈ rs,0 < q) :
    ((rs.foldl (step b n p) (0,0)).1.testBit j=true ↔ ∃ q ∈ rs,hit p (b+j) q) ∧
    ((rs.foldl (step b n p) (0,0)).2.testBit j=true ↔ reject p (b+j) (b+n) rs):=by
  induction rs using List.reverseRecOn with
  | nil => simp [reject]
  | append_singleton rs q ih =>
    have hu':=List.nodup_append.mp hu
    have hq:q ∉ rs:=fun h => hu'.2.2 q h q (by simp) rfl
    have hs':=hs q (by simp)
    specialize ih hu'.1 (fun r hr => hs r (by simp [hr]))
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,reject_append _ _ _ _ _ hq]
    cases h:rs.foldl (step b n p) (0,0) with
    | mk w v =>
      rw [h] at ih
      dsimp only at ih
      rw [(step_bit b n p w v q j hs' hj).1,(step_bit b n p w v q j hs' hj).2,ih.1,ih.2]
      simp only [List.mem_append,List.mem_singleton]
      grind
lemma mem_live {b n p q:ℕ} {rs:List ℕ} (h:rs.Pairwise (· < ·))
    (hm:q ∈ rs) (hq:q*q < b+n):q ∈ live b n p rs:=by
  induction rs with
  | nil => simp at hm
  | cons r rs ih =>
    obtain ⟨hl,hr⟩:=List.pairwise_cons.mp h
    have le:r ≤ q:=by
      rcases List.mem_cons.mp hm with e | e
      · exact le_of_eq e.symm
      · exact (hl q e).le
    have he:decide (r*r < b+n ∨ r ≤ p)=true :=
      decide_eq_true <| Or.inl <| lt_of_le_of_lt (Nat.mul_le_mul le le) hq
    unfold live at *
    rw [List.takeWhile_cons,if_pos he,List.mem_cons]
    exact (List.mem_cons.mp hm).imp_right (ih hr)
def PairAt (p m:ℕ):=∃ q r:ℕ,q.Prime∧r.Prime∧p < q∧q < r∧m=q*r
lemma hit_sufficient (m p u:ℕ) (rs:List ℕ) (hu:m < u)
    (hP:∀ q ∈ rs,q.Prime)
    (hR:∀ q:ℕ,q.Prime→q*q < m→q ∈ rs)
    (hs:∃ q ∈ rs,hit p m q) (hb:¬reject p m u rs):PairAt p m:=by
  obtain ⟨q,hq,hh⟩:=hs
  have pq:=hP q hq
  have he (r:ℕ) (hr:r.Prime) (hr2:r*r < m) (hd:r ∣ m):q=r:=by
    have hmem:=hR r hr hr2
    have hl:p < r:=by
      by_contra! h
      exact hb (.inl ⟨r,hmem,.inl ⟨h,hd⟩⟩)
    by_contra h
    exact hb (.inr ⟨q,hq,r,hmem,h,hh,hl,hr2,hd⟩)
  obtain ⟨hp,hq2,hd⟩:=hh
  obtain ⟨r,rfl⟩:=hd
  have hqr:=(Nat.mul_lt_mul_left pq.pos).mp hq2
  refine ⟨q,r,pq,?_,hp,hqr,rfl⟩
  by_contra hn
  have h1:=pq.one_lt
  have hr:r ≠ 1:=by omega
  have h2:=Nat.minFac_sq_le_self (show 0 < r by omega) hn
  rw [sq] at h2
  have hm:r < q*r:=by nlinarith
  have eq:=he r.minFac (Nat.minFac_prime hr) (lt_of_le_of_lt h2 hm)
    (dvd_mul_of_dvd_right (Nat.minFac_dvd r) q)
  rw [← eq] at h2
  have h3:q*q*q < u:=by
    rw [mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left q h2) hu
  have h4:q ∣ r:=by rw [eq]; exact Nat.minFac_dvd r
  exact hb (.inl ⟨q,hq,.inr ⟨hp,h3,mul_dvd_mul_left q h4⟩⟩)
lemma hit_necessary (m p u:ℕ) (rs:List ℕ)
    (hP:∀ q ∈ rs,q.Prime)
    (hR:∀ q:ℕ,q.Prime→q*q < m→q ∈ rs)
    (h:PairAt p m) :
    (∃ q ∈ rs,hit p m q)∧¬reject p m u rs:=by
  obtain ⟨q,r,pq,pr,hp,hqr,rfl⟩:=h
  have hq:=(Nat.mul_lt_mul_left pq.pos).mpr hqr
  have hd {a:ℕ} (ha:a ∈ rs) (hd:a ∣ q*r):a=q ∨ a=r:=by
    have pp:=hP a ha
    rcases pp.dvd_mul.mp hd with h1 | h1
    · exact .inl ((Nat.dvd_prime pq).mp h1 |>.resolve_left pp.ne_one)
    · exact .inr ((Nat.dvd_prime pr).mp h1 |>.resolve_left pp.ne_one)
  have he {a:ℕ} (ha:a ∈ rs) (hh:hit p (q*r) a):a=q:=by
    rcases hd ha hh.2.2 with e | rfl
    · exact e
    · have hlt:=hh.2.1
      nlinarith
  refine ⟨⟨q,hR q pq hq,hp,hq,dvd_mul_right _ _⟩,?_⟩
  rintro (⟨a,ha,(⟨h1,h2⟩ | ⟨-,-,h2⟩)⟩ | ⟨a,ha,b,hb,hne,h1,h2⟩)
  · rcases hd ha h2 with rfl | rfl<;>omega
  · rcases hd ha (dvd_trans (dvd_mul_right a a) h2) with e | e
    · rw [e] at h2
      have h:=Nat.dvd_of_mul_dvd_mul_left pq.pos h2
      exact hqr.ne ((Nat.dvd_prime pr).mp h |>.resolve_left pq.ne_one)
    · rw [e,mul_comm q r] at h2
      have h:=Nat.dvd_of_mul_dvd_mul_left pr.pos h2
      exact hqr.ne' ((Nat.dvd_prime pq).mp h |>.resolve_left pr.ne_one)
  · exact hne ((he ha h1).trans (he hb h2).symm)
lemma sieve_bit (b n p j:ℕ) (rs:List ℕ) (hj:j < n)
    (hu:rs.Pairwise (· < ·)) (hP:∀ q ∈ rs,q.Prime)
    (hR:∀ q:ℕ,q.Prime→q*q < b+n→q ∈ rs) :
    (sieve b n p rs).testBit j=true ↔ PairAt p (b+j):=by
  let s:=live b n p rs
  have hsub:s.Sublist rs:=List.takeWhile_sublist _
  have hs:∀ q ∈ s,q.Prime:=fun q h => hP q (hsub.subset h)
  have ht:∀ q:ℕ,q.Prime→q*q < b+j→q ∈ s:=by
    intro q hp hq
    have hl:q*q < b+n:=by omega
    exact mem_live hu (hR q hp hl) hl
  have ha:=accum_bit b n p j hj s (hu.nodup.sublist hsub) (fun q h => (hs q h).pos)
  have e:(sieve b n p rs).testBit j=true ↔
      (∃ q ∈ s,hit p (b+j) q)∧¬reject p (b+j) (b+n) s:=by
    rw [← ha.1,← ha.2]
    unfold sieve
    change (match s.foldl (step b n p) (0,0) with | (w,v) => w^^^(w &&& v)).testBit j=true ↔ _
    cases s.foldl (step b n p) (0,0) with
    | mk w v =>
      simp only [Nat.testBit_xor,Nat.testBit_and]
      cases w.testBit j<;>cases v.testBit j<;>decide
  exact e.trans ⟨fun h => hit_sufficient _ _ _ _ (by omega) hs ht h.1 h.2,hit_necessary _ _ _ _ hs ht⟩
open OMA.S_oeis_a395513
lemma sig_three {p q r:ℕ} (pp:p.Prime) (pq:q.Prime) (pr:r.Prime)
    (hpq:p < q) (hqr:q < r):sig (p*(q*r))=1 ::ₘ 1 ::ₘ 1 ::ₘ 0:=by
  have hpr:=hpq.trans hqr
  have hr:r ≠ 0:=pr.ne_zero
  have hq:q ≠ 0:=pq.ne_zero
  have he:(p*(q*r)).primeFactors={p,q,r}:=by
    rw [Nat.primeFactors_mul pp.ne_zero (mul_ne_zero hq hr),Nat.primeFactors_mul hq hr,
      pp.primeFactors,pq.primeFactors,pr.primeFactors]
    ext
    simp [or_comm,or_left_comm,or_assoc]
  have hf:(p*(q*r)).factorization=Finsupp.single p 1 +
      (Finsupp.single q 1+Finsupp.single r 1):=by
    rw [Nat.factorization_mul pp.ne_zero (mul_ne_zero hq hr),Nat.factorization_mul hq hr,
      pp.factorization,pq.factorization,pr.factorization]
  simp [sig,he,hf,Finset.insert_val_of_notMem (show q ∉ ({r}:Finset ℕ) by simp [hqr.ne]),
    Finset.insert_val_of_notMem (show p ∉ ({q,r}:Finset ℕ) by simp [hpq.ne,hpr.ne]),
    Multiset.map_cons,Finsupp.single_apply,hpq.ne,hpq.ne',hqr.ne,hqr.ne',hpr.ne,hpr.ne']
lemma sig_30:sig 30=1 ::ₘ 1 ::ₘ 1 ::ₘ 0 :=
  sig_three (p:=2) (q:=3) (r:=5) (by decide) (by decide) (by decide)
    (by decide) (by decide)
lemma triple_factor {x:ℕ} (hx:0 < x) (hs:sig x=sig 30) :
    ∃ p m:ℕ,p.Prime∧PairAt p m∧x=p*m:=by
  have hc:x.primeFactors.card=3:=by
    have h:=congrArg Multiset.card (hs.trans sig_30)
    rw [sig,Multiset.card_map] at h
    exact h
  have he (p:ℕ) (hp:p ∈ x.primeFactors):x.factorization p=1:=by
    have hm:x.factorization p ∈ sig x:=Multiset.mem_map.mpr ⟨p,hp,rfl⟩
    simpa [hs,sig_30] using hm
  let s:=x.primeFactors
  have hne:s.Nonempty:=Finset.card_pos.mp (by change 0 < x.primeFactors.card; omega)
  let p:=s.min' hne
  have hp:p ∈ s:=Finset.min'_mem _ _
  have hs2:(s.erase p).card=2:=by rw [Finset.card_erase_of_mem hp,hc]
  obtain ⟨q,r,hqr,hset⟩:=Finset.card_eq_two.mp hs2
  have ht (a:ℕ) (ha:a ∈ s.erase p):p < a∧a ∈ s:=by
    obtain ⟨hne',hb⟩:=Finset.mem_erase.mp ha
    exact ⟨lt_of_le_of_ne (Finset.min'_le _ _ hb) hne'.symm,hb⟩
  have ⟨hpq,hq⟩:=ht q (by simp [hset])
  have ⟨hpr,hr⟩:=ht r (by simp [hset])
  have hset':x.primeFactors={p,q,r}:=by
    rw [← hset]
    exact (Finset.insert_erase hp).symm
  have hprod:x=p*(q*r):=by
    calc
      x=x.factorization.prod (·^·):=(Nat.prod_factorization_pow_eq_self hx.ne').symm
      _=∏ a ∈ x.primeFactors,a^x.factorization a:=Nat.prod_factorization_eq_prod_primeFactors _
      _=p*(q*r):=by
        simp [hset',Finset.prod_insert,hpq.ne,hpr.ne,hqr,he p hp,he q hq,he r hr]
  have pp:=Nat.prime_of_mem_primeFactors hp
  have pq:=Nat.prime_of_mem_primeFactors hq
  have pr:=Nat.prime_of_mem_primeFactors hr
  rcases lt_or_gt_of_ne hqr with h | h
  · exact ⟨p,q*r,pp,⟨q,r,pq,pr,hpq,h,rfl⟩,hprod⟩
  · exact ⟨p,q*r,pp,⟨r,q,pr,pq,hpr,h,mul_comm _ _⟩,hprod⟩
lemma min_factor (p m:ℕ) (hp:p.Prime) (hm:PairAt p m):(p*m).minFac=p:=by
  obtain ⟨q,r,pq,pr,hpq,hqr,rfl⟩:=hm
  have hd:=Nat.minFac_dvd (p*(q*r))
  have hl:=Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p (q*r))
  have hh:=hp.one_lt
  have hu:p*(q*r) ≠ 1:=by
    have he:=Nat.le_mul_of_pos_right p (Nat.mul_pos pq.pos pr.pos)
    omega
  have pp:=Nat.minFac_prime hu
  rw [pp.dvd_mul,pp.dvd_mul,Nat.dvd_prime hp,Nat.dvd_prime pq,Nat.dvd_prime pr] at hd
  have he:=pp.ne_one
  omega
lemma pair_cube (p m:ℕ) (hm:PairAt p m):p*p*p ≤ p*m:=by
  obtain ⟨q,r,-,-,h,k,rfl⟩:=hm
  rw [mul_assoc]
  exact Nat.mul_le_mul_left p (Nat.mul_le_mul h.le (h.trans k).le)
def selected (x:ℕ):=(Icc 1 x).filter (fun m => sig m=sig 30)
lemma qmono:Monotone (Q 30):=by
  intro x y h
  apply Finset.card_le_card
  intro m hm
  obtain ⟨hl,hu⟩:=Finset.mem_filter.mp hm
  obtain ⟨h0,h1⟩:=Finset.mem_Icc.mp hl
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h0,h1.trans h⟩,hu⟩
noncomputable def localPair (lo x p:ℕ):Finset ℕ:=by
  classical
  exact (Ioc (lo/p) (x/p)).filter (PairAt p)
lemma mem_localPair (lo x p m:ℕ) :
    m ∈ localPair lo x p ↔ (lo / p < m∧m ≤ x / p)∧PairAt p m:=by
  simp [localPair]
lemma diff_count (lo x:ℕ) (ps:Finset ℕ) (hl:lo ≤ x)
    (hp:∀ p ∈ ps,Nat.Prime p) (ht:∀ p:ℕ,Nat.Prime p→p*p*p ≤ x→p ∈ ps) :
    (∑ p ∈ ps,(localPair lo x p).card)=Q 30 x - Q 30 lo:=by
  have hsub:selected lo ⊆ selected x:=by
    intro m hm
    simp only [selected,Finset.mem_filter,Finset.mem_Icc] at hm ⊢
    exact ⟨⟨hm.1.1,hm.1.2.trans hl⟩,hm.2⟩
  change _=(selected x).card - (selected lo).card
  rw [← Finset.card_sdiff_of_subset hsub,← Finset.card_sigma]
  refine Finset.card_bij (fun a _ => a.1*a.2) ?_ ?_ ?_
  · rintro ⟨p,m⟩ h
    obtain ⟨hp',hm⟩:=Finset.mem_sigma.mp h
    have H:=hp p hp'
    obtain ⟨⟨h1,h2⟩,⟨q,r,hq,hr,hlt,hlt',rfl⟩⟩:=(mem_localPair lo x p m).mp hm
    rw [Nat.div_lt_iff_lt_mul H.pos,mul_comm _ p] at h1
    rw [Nat.le_div_iff_mul_le H.pos,mul_comm _ p] at h2
    simp only [selected,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_Icc]
    exact ⟨⟨⟨by omega,h2⟩,(sig_three H hq hr hlt hlt').trans sig_30.symm⟩,fun h => h1.not_ge h.1.2⟩
  · rintro ⟨p,m⟩ h ⟨q,r⟩ h' e
    obtain ⟨h1,h2⟩:=Finset.mem_sigma.mp h
    obtain ⟨h3,h4⟩:=Finset.mem_sigma.mp h'
    have hpp:=hp p h1
    have hpq:=hp q h3
    have ep:=min_factor p m hpp ((mem_localPair _ _ _ _).mp h2).2
    have eq:=min_factor q r hpq ((mem_localPair _ _ _ _).mp h4).2
    change p*m=q*r at e
    have hpqe:p=q:=ep.symm.trans ((congrArg Nat.minFac e).trans eq)
    subst q
    exact congrArg (Sigma.mk p) (Nat.eq_of_mul_eq_mul_left hpp.pos e)
  · intro y hy
    simp only [selected,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_Icc] at hy
    obtain ⟨⟨⟨hy0,hy1⟩,hsy⟩,hy2⟩:=hy
    have hy3:lo < y:=lt_of_not_ge (fun h => hy2 ⟨⟨hy0,h⟩,hsy⟩)
    obtain ⟨p,m,pp,hm,rfl⟩:=triple_factor hy0 hsy
    refine ⟨⟨p,m⟩,Finset.mem_sigma.mpr ⟨ht p pp ((pair_cube p m hm).trans hy1),?_⟩,rfl⟩
    rw [mem_localPair,Nat.div_lt_iff_lt_mul pp.pos,Nat.le_div_iff_mul_le pp.pos,mul_comm m p]
    exact ⟨⟨hy3,hy1⟩,hm⟩
def col (lo hi p:ℕ) (rs:List ℕ) (x:ℕ):ℕ :=
  let b:=lo/p+1
  let n:=hi/p+1-b
  let a:=sieve b n p rs
  let t:=kPref ((n/32+1)*32) a
  rr a t (x/p+1-b)
lemma col_count (lo hi p x:ℕ) (rs:List ℕ)
    (hl:lo ≤ x) (hh:x ≤ hi) (hcap:hi ≤ 2^25)
    (hu:rs.Pairwise (· < ·)) (hP:∀ q ∈ rs,q.Prime)
    (hR:∀ q:ℕ,q.Prime→q*q ≤ hi/p→q ∈ rs) :
    col lo hi p rs x=(localPair lo x p).card:=by
  let b:=lo/p+1
  let n:=hi/p+1-b
  let i:=x/p+1-b
  let a:=sieve b n p rs
  have he:b+n=hi/p+1:=by
    unfold b n
    have hh':=Nat.div_le_div_right (c:=p) (hl.trans hh)
    omega
  have hi':i ≤ n:=Nat.sub_le_sub_right
    (Nat.succ_le_succ (Nat.div_le_div_right hh)) _
  have hn:n ≤ hi:=by
    unfold n b
    rw [Nat.succ_sub_succ_eq_sub]
    exact le_trans (Nat.sub_le _ _) (Nat.div_le_self _ _)
  let k:=(n/32+1)*32
  have hk:32 ∣ k:=dvd_mul_left _ _
  have hk':k < 2^32:=by unfold k; omega
  have hk'':i < k:=by unfold k; omega
  have hbit (j:ℕ) (hj:j < i) :
      a.testBit j=true ↔ PairAt p (b+j) :=
    sieve_bit b n p j rs (hj.trans_le hi') hu hP (by rw [he]; exact fun q hp h => hR q hp (Nat.le_of_lt_succ h))
  change rr a (kPref k a) i=_
  rw [rr_eq a k i hk hk' hk'',pop]
  simp only [zero_add]
  rw [← Finset.card_filter]
  refine Finset.card_bij (fun j _ => b+j) ?_ ?_ ?_
  · intro j hj
    obtain ⟨h1,h2⟩:=Finset.mem_filter.mp hj
    have h3:=Finset.mem_range.mp h1
    rw [mem_localPair]
    refine ⟨?_,(hbit j h3).mp h2⟩
    unfold i b at *
    omega
  · intro i _ j _ h
    exact Nat.add_left_cancel h
  · intro m hm
    obtain ⟨⟨hl',hu'⟩,hm'⟩:=(mem_localPair _ _ _ _).mp hm
    have hj:m-b < i:=by unfold i b; omega
    have he':b+(m-b)=m:=Nat.add_sub_of_le hl'
    exact ⟨m-b,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,
      (hbit _ hj).mpr (he'.symm ▸ hm')⟩,he'⟩
def spool (f:ℕ→ℕ):List ℕ→ℕ
  | [] => 0
  | x :: xs => f x+(spool f xs*2^26)
lemma spool_sum (s:Finset ℕ) (f:ℕ→ℕ→ℕ) (xs:List ℕ) :
    ∑ p ∈ s,spool (f p) xs=spool (fun x => ∑ p ∈ s,f p x) xs:=by
  induction xs with
  | nil => simp [spool]
  | cons x xs ih =>
    simp only [spool,Finset.sum_add_distrib,← Finset.sum_mul,ih]
def smallPs (hi:ℕ) (rs:List ℕ):=rs.takeWhile fun p => decide (p*p*p ≤ hi)
lemma mem_smallPs {hi p:ℕ} {rs:List ℕ} (h:rs.Pairwise (· < ·))
    (hm:p ∈ rs) (hp:p*p*p ≤ hi):p ∈ smallPs hi rs:=by
  induction rs with
  | nil => simp at hm
  | cons r rs ih =>
    obtain ⟨hl,hr⟩:=List.pairwise_cons.mp h
    have le:r ≤ p:=by
      rcases List.mem_cons.mp hm with e | e
      · exact le_of_eq e.symm
      · exact (hl p e).le
    have he:decide (r*r*r ≤ hi)=true :=
      decide_eq_true <| le_trans (Nat.mul_le_mul (Nat.mul_le_mul le le) le) hp
    unfold smallPs at *
    rw [List.takeWhile_cons,if_pos he,List.mem_cons]
    exact (List.mem_cons.mp hm).imp_right (ih hr)
structure Table (rs:List ℕ):Prop where
  sorted:rs.Pairwise (· < ·)
  primes:∀ q ∈ rs,q.Prime
  full:∀ q:ℕ,q.Prime→q*q ≤ 2^24→q ∈ rs
def counts (lo hi:ℕ) (rs:List ℕ) (xs:List ℕ) :=
  ((smallPs hi rs).map fun p => spool (col lo hi p rs) xs).sum
lemma counts_spec (lo hi:ℕ) (rs:List ℕ) (xs:List ℕ) (hr:Table rs)
    (hcap:hi ≤ 2^25) (hx:∀ x ∈ xs,lo ≤ x∧x ≤ hi) :
    counts lo hi rs xs=spool (fun x => Q 30 x - Q 30 lo) xs:=by
  let ps:=smallPs hi rs
  have hs:ps.Sublist rs:=List.takeWhile_sublist _
  have hp:∀ p ∈ ps.toFinset,Nat.Prime p :=
    fun p h => hr.primes p (hs.subset (List.mem_toFinset.mp h))
  have ht (p:ℕ) (pp:p.Prime):hi/p ≤ 2^24:=by
    have h:hi/p ≤ hi/2:=Nat.div_le_div_left pp.two_le (by decide)
    omega
  have hmem (x:ℕ) (h:x ≤ hi) (p:ℕ) (pp:p.Prime) (hc:p*p*p ≤ x) :
      p ∈ ps.toFinset:=by
    have hc':=hc.trans h
    have he:p*p ≤ hi/p:=(Nat.le_div_iff_mul_le pp.pos).mpr hc'
    exact List.mem_toFinset.mpr <| mem_smallPs hr.sorted (hr.full p pp (he.trans (ht p pp))) hc'
  change (ps.map fun p => spool (col lo hi p rs) xs).sum=_
  rw [← List.sum_toFinset _ (hr.sorted.nodup.sublist hs),
    spool_sum _ (fun p => col lo hi p rs)]
  have he (x:ℕ) (hl:lo ≤ x) (hh:x ≤ hi) :
      (∑ p ∈ ps.toFinset,col lo hi p rs x)=Q 30 x - Q 30 lo:=by
    rw [← diff_count lo x ps.toFinset hl hp (hmem x hh)]
    exact Finset.sum_congr rfl fun p h =>
      col_count lo hi p x rs hl hh hcap hr.sorted hr.primes
        (fun q hq h2 => hr.full q hq (h2.trans (ht p (hp p h))))
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx':=hx x (by simp)
    rw [spool,spool,he x hx'.1 hx'.2,ih (fun y hy => hx y (by simp [hy]))]
def X:ℕ:=7109105
def C:ℕ:=1484160
def Under (x:ℕ):=Q 30 x*X ≤ C*x∧(x < X→Q 30 x*X < C*x)
def Through (x c:ℕ):=Q 30 x=c∧∀ j:ℕ,1 ≤ j→j ≤ x→Under j
def okay (y c:ℕ):Bool :=
  decide (c*X ≤ C*(y+1)∧(y+1 < X→c*X < C*(y+1)))
def walk (lo c:ℕ):ℕ→List ℕ→ℕ→Bool
  | x,[],v => decide (lo ≤ x) && okay lo (c+v%(1<<<26))
  | x,y :: ys,v => decide (y ≤ x) && okay y (c+v%(1<<<26)) &&
      walk lo c y ys (v>>>26)
def shape (lo:ℕ):ℕ→List ℕ→Bool
  | x,[] => decide (lo ≤ x)
  | x,y :: ys => decide (y ≤ x) && shape lo y ys
lemma shape_spec (lo x:ℕ) (xs:List ℕ) (h:shape lo x xs=true) :
    ∀ z ∈ x::xs,lo ≤ z∧z ≤ x:=by
  induction xs generalizing x with
  | nil => simp_all [shape]
  | cons y ys ih =>
    simp only [shape,Bool.and_eq_true,decide_eq_true_eq] at h
    have ht:=ih y h.2
    have h0:=ht y (by simp)
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hm
    · exact ⟨h0.1.trans h.1,le_rfl⟩
    · exact ⟨(ht z hm).1,(ht z hm).2.trans h.1⟩
lemma ok_covers {x y:ℕ} (h:okay y (Q 30 x)=true) (j:ℕ) (hl:y < j)
    (hu:j ≤ x):Under j:=by
  have hh:=Nat.mul_le_mul_right X (qmono hu)
  have hh':=Nat.mul_le_mul_left C hl
  simp only [okay,decide_eq_true_eq] at h
  exact ⟨hh.trans (h.1.trans hh'),fun e =>
    lt_of_le_of_lt hh (lt_of_lt_of_le (h.2 (by omega)) hh')⟩
lemma q_lt {x:ℕ} (h:x ≤ 2^25):Q 30 x < 2^26:=by
  have hc:Q 30 x ≤ (Icc 1 x).card:=Finset.card_filter_le _ _
  rw [Nat.card_Icc] at hc
  omega
lemma spool_head (lo x:ℕ) (xs:List ℕ) (hh:x ≤ 2^25) :
    spool (fun z => Q 30 z - Q 30 lo) (x::xs)%(1<<<26)=Q 30 x - Q 30 lo ∧
    spool (fun z => Q 30 z - Q 30 lo) (x::xs)>>>26=spool (fun z => Q 30 z - Q 30 lo) xs:=by
  have h:Q 30 x - Q 30 lo < 2^26:=lt_of_le_of_lt (Nat.sub_le _ _) (q_lt hh)
  simp only [spool,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,one_mul,
    Nat.add_mul_mod_self_right,Nat.add_mul_div_right _ _ (show 0 < 2^26 by decide),
    Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h,zero_add,and_self]
lemma walk_spec (lo x:ℕ) (xs:List ℕ) (hh:x ≤ 2^25)
    (hs:shape lo x xs=true)
    (h:walk lo (Q 30 lo) x xs (spool (fun z => Q 30 z-Q 30 lo) (x::xs))=true) :
    ∀ j:ℕ,lo < j→j ≤ x→Under j:=by
  induction xs generalizing x with
  | nil =>
    have hm:=(shape_spec _ _ _ hs x (by simp)).1
    rw [walk,(spool_head lo x [] hh).1,Nat.add_sub_of_le (qmono hm)] at h
    exact ok_covers (Bool.and_eq_true _ _ |>.mp h).2
  | cons y ys ih =>
    have hm:=(shape_spec _ _ _ hs x (by simp)).1
    simp only [shape,Bool.and_eq_true,decide_eq_true_eq] at hs
    rw [walk,(spool_head lo x (y::ys) hh).1,(spool_head lo x (y::ys) hh).2,
      Nat.add_sub_of_le (qmono hm)] at h
    simp only [Bool.and_eq_true] at h
    intro j hl hu
    rcases le_or_gt j y with e | e
    · exact ih y (hs.1.trans hh) hs.2 h.2 j hl e
    · exact ok_covers h.1.2 j e hu
def verify (rs:List ℕ) (lo hi c d:ℕ) (xs:List ℕ):Bool :=
  let v:=counts lo hi rs (hi::xs)
  decide (hi ≤ 2^25) && shape lo hi xs && (c+v%(1<<<26) == d) && walk lo c hi xs v
lemma zNX (rs:List ℕ) (hR:Table rs) (lo hi c d:ℕ) (xs:List ℕ)
    (h:Through lo c) (hv:verify rs lo hi c d xs=true):Through hi d:=by
  obtain ⟨rfl,ht⟩:=h
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hv
  obtain ⟨⟨⟨hh,hs⟩,hd⟩,hw⟩:=hv
  have he:=counts_spec lo hi rs (hi::xs) hR hh (shape_spec _ _ _ hs)
  have hm:=(shape_spec _ _ _ hs hi (by simp)).1
  rw [he,(spool_head lo hi xs hh).1,Nat.add_sub_of_le (qmono hm)] at hd
  rw [he] at hw
  refine ⟨hd,?_⟩
  intro j hj hu
  rcases le_or_gt j lo with h' | h'
  · exact ht j hj h'
  · exact walk_spec lo hi xs hh hs hw j h' hu
lemma start_segment:Through 0 0:=by
  refine ⟨by simp [Q],?_⟩
  omega
def rs:List ℕ:=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093]
def tiny:List ℕ:=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
theorem tiny_eq:tiny=(List.range 65).filter (fun q => decide q.Prime):=by
  decide +kernel
def short (n:ℕ) :=
  decide (2 ≤ n) && tiny.all (fun q => decide (n ≤ q) || n%q != 0)
theorem short_iff (n:ℕ) (hn:n < 4097):short n=true ↔ n.Prime:=by
  simp only [short,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,
    bne_iff_ne]
  constructor
  · rintro ⟨h,h'⟩
    by_contra he
    have hk:=Nat.minFac_sq_le_self (by omega:0 < n) he
    have pp:=Nat.minFac_prime (by omega:n ≠ 1)
    have hl:n.minFac < 65:=by by_contra! e; nlinarith
    have hm:n.minFac ∈ tiny:=by
      rw [tiny_eq]
      exact List.mem_filter.mpr ⟨List.mem_range.mpr hl,decide_eq_true pp⟩
    rcases h' n.minFac hm with h1 | h2
    · nlinarith [pp.two_le]
    · exact h2 (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro pp
    refine ⟨pp.two_le,fun q h => ?_⟩
    rw [tiny_eq] at h
    have pq:=of_decide_eq_true (List.mem_filter.mp h).2
    by_cases hq:n ≤ q
    · exact .inl hq
    · refine .inr (fun hd => ?_)
      exact hq (((Nat.dvd_prime pp).mp (Nat.dvd_of_mod_eq_zero hd) |>.resolve_left pq.ne_one).symm.le)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem rs_eq:(List.range 4097).filter short=rs:=by
  decide +kernel
theorem table_ok:Table rs:=by
  rw [← rs_eq]
  refine ⟨List.pairwise_lt_range.filter _,?_,?_⟩
  · intro q h
    obtain ⟨h1,h2⟩:=List.mem_filter.mp h
    exact (short_iff q (List.mem_range.mp h1)).mp h2
  · intro q hp hq
    have h:q < 4097:=by by_contra! h; nlinarith
    exact List.mem_filter.mpr ⟨List.mem_range.mpr h,(short_iff q h).mpr hp⟩
structure Passed (x:Bool):Type where
  ok:x=true
def win0:List ℕ:=[451130,443274,435615,427956,420124,412254,404504,396922,389416,381924,374481,367023,359838,352796,345846,338953,332137,325172,318203,310994,303737,296490,289339,282278,275342,268526,261844,255148,248628,242076,235628,229253,223002,216775,210519,204403,198118,192006,185837,179835,173842,167874,162050,156407,150889,145443,140102,134909,129645,124434,119294,114083,109020,104182,99430,94875,90497,86023,81544,77305,73123,69038,64980,61125,57522,53983,50428,47042,43713,40585,37548,34650,31872,29070,26536,24050,21799,19600,17473,15553,13742,12032,10423,9009,7668,6442,5359,4363,3506,2730,2093,1532,1077,723,450,258,124,43,9]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def checked0:Passed (verify rs 0 459105 0 94182 win0):=⟨by decide +kernel⟩
theorem seg0:Through 459105 94182 :=
  zNX rs table_ok 0 459105 0 94182 win0 start_segment checked0.ok
def win1:List ℕ:=[1751003,1742960,1734856,1726789,1718924,1711145,1703515,1695808,1687880,1679953,1672131,1664199,1656290,1648257,1640196,1632273,1624370,1616361,1608328,1600444,1592445,1584426,1576547,1568749,1560845,1553080,1545402,1537800,1530189,1522669,1515196,1507767,1500357,1493043,1485556,1477796,1470003,1462119,1454321,1446374,1438509,1430677,1422659,1414597,1406631,1398872,1391074,1383151,1375243,1367267,1359215,1351139,1343135,1335213,1327046,1319128,1311253,1303278,1295336,1287442,1279735,1271908,1264029,1256087,1247973,1239734,1231457,1223376,1215224,1207148,1198952,1190910,1182843,1174772,1166481,1158319,1149922,1141602,1133339,1125110,1116775,1108541,1100039,1091460,1082785,1074159,1065240,1056278,1047335,1038531,1029842,1021368,1012938,1004325,995727,986952,978297,969818,961335,952900,944628,936628,928720,920831,912899,904885,896800,888853,880662,872591,864381,856296,848201,840149,832106,824030,815964,807735,799458,791104,782736,774454,766067,757699,749244,740756,732407,724140,715801,707346,698858,690232,681653,673232,664687,656194,647807,639539,631334,623210,615359,607580,599744,592023,584157,576244,568279,560251,552256,544266,536392,528512,520819,513122,505190,497401,489565,481685,473878,465984]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def checked1:Passed (verify rs 459105 1759105 94182 365555 win1):=⟨by decide +kernel⟩
theorem seg1:Through 1759105 365555 :=
  zNX rs table_ok 459105 1759105 94182 365555 win1 seg0 checked1.ok
def win2:List ℕ:=[3053055,3046957,3040946,3034949,3029091,3023055,3017154,3011334,3005428,2999694,2994066,2988232,2982556,2976976,2971362,2965853,2960282,2954702,2949222,2943685,2938071,2932448,2926776,2921139,2915510,2909796,2904192,2898693,2893165,2887604,2882086,2876611,2871203,2865762,2860301,2854941,2849552,2844312,2838986,2833568,2827978,2822139,2816295,2810361,2804292,2797983,2791704,2785616,2779633,2773535,2767399,2761244,2755089,2748910,2742855,2736878,2730751,2724558,2718561,2712631,2706696,2700636,2694501,2688130,2681817,2675614,2669430,2663236,2657014,2650730,2644301,2637801,2631268,2624744,2618311,2611892,2605359,2598902,2592340,2585806,2579153,2572485,2565832,2559169,2552406,2545580,2538677,2531708,2524815,2518018,2511183,2504290,2497359,2490524,2483760,2476815,2469975,2463149,2456266,2449378,2442547,2435520,2428604,2421735,2414837,2407834,2400788,2393728,2386538,2379353,2372178,2365045,2358066,2351126,2344348,2337556,2330763,2324077,2317505,2311077,2304778,2298498,2292108,2285872,2279549,2273303,2266951,2260489,2254023,2247705,2241349,2234873,2228282,2221432,2214697,2208149,2201688,2195264,2188937,2182456,2176133,2169695,2163329,2156983,2150789,2144375,2138062,2131639,2125378,2119075,2112728,2106578,2100341,2093946,2087499,2080999,2074533,2067951,2061384,2054669,2048073,2041420,2034814,2028424,2021828,2015281,2008800,2002180,1995426,1988615,1981981,1975102,1968157,1961331,1954630,1947794,1940892,1933990,1927083,1920099,1913091,1905834,1898529,1891210,1883767,1876237,1868520,1860890,1853226,1845250,1837280,1829372,1821478,1813383,1805383,1797389,1789117,1780835,1772601,1764362]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def checked2:Passed (verify rs 1759105 3059105 365555 637383 win2):=⟨by decide +kernel⟩
theorem seg2:Through 3059105 637383 :=
  zNX rs table_ok 1759105 3059105 365555 637383 win2 seg1 checked2.ok
def win3:List ℕ:=[4354609,4350116,4345599,4341058,4336623,4332201,4327694,4323158,4318545,4313956,4309573,4305320,4301047,4296890,4292694,4288521,4284412,4280321,4276345,4272528,4268710,4264883,4260907,4256960,4253032,4248995,4244976,4240823,4236526,4232225,4228081,4223809,4219445,4215192,4211101,4206919,4202752,4198513,4194274,4190111,4186006,4181920,4177854,4173739,4169615,4165476,4161280,4157099,4153042,4148937,4144678,4140286,4135889,4131554,4127267,4123037,4118980,4114865,4110789,4106828,4102924,4099034,4095250,4091351,4087409,4083323,4079281,4075348,4071291,4067013,4062856,4058818,4054679,4050603,4046541,4042364,4038182,4033895,4029546,4025125,4020814,4016522,4012293,4008077,4003886,3999666,3995451,3991245,3987198,3983117,3979002,3974835,3970730,3966606,3962597,3958750,3954707,3950746,3946713,3942675,3938575,3934350,3930096,3925747,3921321,3916843,3912426,3907890,3903416,3899024,3894545,3889956,3885626,3881200,3876655,3872095,3867534,3862965,3858290,3853639,3849222,3844839,3840490,3836136,3831610,3827217,3822882,3818504,3814112,3809671,3805183,3800652,3796121,3791537,3787020,3782421,3777818,3773301,3768842,3764464,3759990,3755674,3751464,3747296,3743019,3738794,3734603,3730407,3726287,3722010,3717632,3713225,3708809,3704411,3700048,3695555,3690913,3686377,3681808,3677190,3672529,3667759,3662930,3658044,3653211,3648340,3643641,3639057,3634435,3629879,3625372,3620740,3616041,3611323,3606562,3601719,3596800,3591995,3587138,3582348,3577472,3572538,3567686,3562604,3557665,3552737,3547698,3542759,3537988,3533294,3528739,3524246,3519834,3515332,3510728,3506087,3501436,3496876,3492459,3488081,3483761,3479455,3475321,3471278,3467197,3463269,3459169,3455088,3450973,3446897,3442873,3438692,3434539,3430223,3425883,3421596,3417233,3412812,3408237,3403644,3399050,3394576,3390193,3385858,3381475,3377002,3372509,3367925,3363369,3358642,3354067,3349426,3344909,3340440,3335884,3331305,3326898,3322434,3318080,3313716,3309424,3305233,3301032,3296798,3292707,3288526,3284282,3280057,3275861,3271569,3267282,3262986,3258746,3254450,3250225,3246000,3241708,3237455,3233264,3229130,3224843,3220604,3216355,3211972,3207513,3203025,3198709,3194283,3189684,3184971,3180248,3175396,3170639,3165778,3160834,3155810,3150732,3145573,3140372,3135227,3129862,3124526,3119070,3113562,3107958,3102325,3096605,3090934,3085248,3079591,3073848,3068028,3062113]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def checked3:Passed (verify rs 3059105 4359105 637383 909107 win3):=⟨by decide +kernel⟩
theorem seg3:Through 4359105 909107 :=
  zNX rs table_ok 3059105 4359105 637383 909107 win3 seg2 checked3.ok
def win4:List ℕ:=[4906636,4904174,4901803,4899566,4897266,4894838,4892385,4889962,4887500,4885085,4882604,4879984,4877527,4874988,4872464,4869968,4867430,4864872,4862290,4859631,4857021,4854300,4851704,4849079,4846478,4843820,4841200,4838632,4836070,4833363,4830638,4827955,4825244,4822528,4819693,4816843,4813978,4811008,4808134,4805361,4802592,4799766,4796796,4793822,4791063,4788337,4785459,4782618,4779720,4776770,4773819,4770883,4767999,4765163,4762318,4759612,4756838,4754017,4751100,4748422,4745697,4742923,4740121,4737238,4734321,4731308,4728156,4725062,4722010,4719045,4716047,4713125,4710299,4707391,4704493,4701524,4698487,4695512,4692595,4689601,4686584,4683413,4680127,4676831,4673397,4669967,4666480,4662969,4659424,4655971,4652474,4649064,4645605,4642128,4638622,4635087,4631489,4627758,4624050,4620242,4616458,4612669,4608904,4605025,4601217,4597480,4593763,4590061,4586147,4582291,4578320,4574345,4570450,4566609,4562705,4558523,4554299,4550007,4545514,4541294,4537074,4532883,4528840,4524883,4521018,4517176,4513387,4509661,4505982,4502332,4498673,4494936,4491100,4487129,4483215,4479297,4475465,4471585,4467686,4463763,4459878,4456094,4452286,4448440,4444661,4440934,4437097,4433208,4429189,4425280,4421166,4416855,4412711,4408616,4404276,4399869,4395333,4390807,4386127,4381538,4376945,4372413,4367930,4363379]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def checked4:Passed (verify rs 4359105 4909105 909107 1024353 win4):=⟨by decide +kernel⟩
theorem seg4:Through 4909105 1024353 :=
  zNX rs table_ok 4359105 4909105 909107 1024353 win4 seg3 checked4.ok
def win5:List ℕ:=[5457455,5455817,5454112,5452397,5450629,5448824,5446917,5445126,5443344,5441490,5439675,5437754,5435886,5434008,5432116,5430267,5428471,5426627,5424768,5422924,5421104,5419308,5417473,5415567,5413799,5411965,5410111,5408281,5406542,5404756,5402931,5401135,5399348,5397691,5395990,5394453,5393006,5391598,5390180,5388748,5387263,5385816,5384446,5383048,5381658,5380207,5378732,5377271,5375915,5374560,5373247,5371892,5370565,5369243,5367930,5366560,5365104,5363639,5362178,5360654,5359227,5357761,5356339,5354859,5353340,5351826,5350351,5348928,5347563,5346213,5344881,5343545,5342323,5341030,5339708,5338328,5336925,5335449,5334003,5332575,5331019,5329457,5327891,5326396,5324912,5323403,5321870,5320299,5318833,5317386,5315902,5314479,5313052,5311653,5310240,5308784,5307433,5306120,5304794,5303381,5301972,5300554,5299093,5297551,5296071,5294596,5293096,5291612,5290141,5288790,5287353,5285907,5284479,5283014,5281553,5280168,5278698,5277189,5275670,5274104,5272514,5270857,5269175,5267484,5265760,5264083,5262369,5260716,5259121,5257473,5256055,5254547,5253095,5251582,5250020,5248339,5246634,5244962,5243300,5241662,5240033,5238404,5236781,5235138,5233413,5231703,5229926,5228230,5226487,5224854,5223134,5221448,5219805,5218042,5216356,5214665,5212922,5211135,5209166,5207246,5205310,5203323,5201320,5199251,5197220,5195117,5192971,5190787,5188593,5186371,5184206,5181950,5179679,5177423,5175205,5173035,5170885,5168724,5166473,5164265,5162009,5159758,5157559,5155303,5153052,5150772,5148444,5146269,5144123,5142073,5139985,5137954,5135765,5133595,5131315,5129126,5126798,5124484,5122276,5120006,5117797,5115589,5113443,5111293,5109032,5106800,5104625,5102603,5100601,5098575,5096645,5094849,5092995,5091117,5089201,5087194,5085216,5083281,5081389,5079439,5077427,5075368,5073375,5071330,5069351,5067335,5065333,5063144,5061017,5058904,5056864,5054876,5052869,5050776,5048529,5046355,5044300,5042312,5040315,5038351,5036439,5034543,5032646,5030648,5028732,5026831,5024929,5023032,5021121,5019181,5017212,5015215,5013246,5011244,5009266,5007359,5005463,5003494,5001693,4999930,4998134,4996448,4994661,4992812,4990997,4989119,4987174,4985302,4983467,4981680,4979803,4977920,4976009,4974141,4972268,4970429,4968594,4966807,4965026,4963244,4961414,4959469,4957529,4955604,4953654,4951671,4949702,4947686,4945703,4943724,4941636,4939600,4937555,4935414,4933277,4931117,4928876,4926739,4924665,4922548,4920301,4918098,4915847,4913634,4911320]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def checked5:Passed (verify rs 4909105 5459105 1024353 1139347 win5):=⟨by decide +kernel⟩
theorem seg5:Through 5459105 1139347 :=
  zNX rs table_ok 4909105 5459105 1024353 1139347 win5 seg4 checked5.ok
def win6:List ℕ:=[6006622,6004179,6001736,5999179,5996544,5993972,5991476,5988981,5986600,5984172,5981858,5979386,5976948,5974448,5971852,5969179,5966592,5963967,5961390,5958866,5956404,5954090,5951695,5949301,5946819,5944376,5941919,5939471,5937024,5934686,5932291,5929882,5927468,5925030,5922620,5920110,5917572,5915033,5912413,5909639,5906861,5904069,5901257,5898445,5895619,5892865,5890063,5887174,5884291,5881364,5878385,5875449,5872565,5869724,5866812,5863751,5860662,5857649,5854670,5851575,5848490,5845343,5842062,5838901,5835787,5832856,5829819,5826701,5823539,5820407,5817260,5814213,5811234,5808226,5805290,5802301,5799240,5796280,5793128,5790067,5786982,5783826,5780770,5777805,5774873,5772018,5769149,5766227,5763272,5760364,5757495,5754540,5751546,5748552,5745621,5742809,5740026,5737195,5734340,5731538,5728918,5726284,5723587,5720924,5718303,5715564,5712781,5710046,5707263,5704470,5701644,5698832,5695949,5693008,5690071,5687015,5683964,5680918,5677818,5674753,5671702,5668823,5665997,5663310,5660603,5657964,5655425,5652867,5650185,5647469,5644753,5642047,5639460,5636855,5634311,5631839,5629464,5627069,5624669,5622240,5619888,5617532,5615314,5613115,5610792,5608455,5606093,5603784,5601562,5599373,5597347,5595340,5593275,5591206,5588969,5586833,5584639,5582412,5580227,5577938,5575648,5573320,5571021,5568818,5566595,5564440,5562294,5560176,5558074,5556062,5554031,5552235,5550424,5548484,5546611,5544657,5542765,5540949,5539120,5537290,5535422,5533597,5531729,5529832,5527949,5526110,5524280,5522374,5520558,5518772,5517057,5515371,5513627,5511932,5510346,5508756,5507123,5505427,5503607,5501787,5499966,5498199,5496359,5494501,5492714,5490980,5489160,5487345,5485395,5483489,5481621,5479834,5478023,5476318,5474646,5472893,5471217,5469569,5468003,5466427,5464817,5463160,5461560,5459984]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def checked6:Passed (verify rs 5459105 6009105 1139347 1253996 win6):=⟨by decide +kernel⟩
theorem seg6:Through 6009105 1253996 :=
  zNX rs table_ok 5459105 6009105 1139347 1253996 win6 seg5 checked6.ok
def win7:List ℕ:=[6555689,6552235,6548844,6545553,6542210,6538900,6535566,6532338,6529018,6525727,6522451,6519098,6515879,6512679,6509494,6506218,6502927,6499703,6496461,6493117,6489640,6486105,6482584,6479082,6475447,6471874,6468410,6464966,6461618,6458414,6455080,6451818,6448647,6445241,6441874,6438578,6435221,6431882,6428677,6425550,6422522,6419514,6416559,6413579,6410624,6407659,6404728,6401820,6398932,6396096,6393351,6390607,6387857,6385136,6382564,6379968,6377334,6374843,6372366,6369813,6367208,6364669,6362360,6359989,6357551,6355065,6352622,6350194,6347770,6345418,6343104,6340805,6338535,6336331,6334047,6331752,6329645,6327609,6325544,6323504,6321497,6319394,6317277,6315040,6312760,6310485,6308281,6306016,6303798,6301570,6299405,6297264,6295066,6292833,6290549,6288350,6286041,6283685,6281352,6278943,6276485,6274028,6271705,6269233,6266809,6264391,6261914,6259404,6256966,6254523,6252119,6249657,6247118,6244680,6242208,6239703,6237294,6234908,6232518,6230195,6227843,6225549,6223216,6220840,6218459,6216122,6213703,6211413,6209095,6206781,6204564,6202437,6200243,6197934,6195506,6193058,6190601,6188311,6185926,6183617,6181366,6179158,6176911,6174636,6172337,6169951,6167542,6165075,6162570,6160017,6157564,6155198,6152832,6150480,6148262,6145968,6143669,6141398,6139118,6136848,6134620,6132379,6130075,6127747,6125423,6123110,6120830,6118655,6116390,6114076,6111743,6109382,6106881,6104362,6101885,6099323,6096708,6094174,6091563,6088885,6086280,6083722,6081298,6078898,6076484,6074075,6071651,6069103,6066564,6064078,6061549,6058938,6056448,6053981,6051409,6048822,6046307,6043749,6041249,6038667,6036153,6033643,6031219,6028704,6026185,6023598,6021122,6018736,6016360,6013927,6011494]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def checked7:Passed (verify rs 6009105 6559105 1253996 1368624 win7):=⟨by decide +kernel⟩
theorem seg7:Through 6559105 1368624 :=
  zNX rs table_ok 6009105 6559105 1253996 1368624 win7 seg6 checked7.ok
def win8:List ℕ:=[7109104,7109100,7109095,7109085,7109066,7109047,7109013,7108946,7108894,7108855,7108812,7108779,7108755,7108717,7108673,7108640,7108597,7108549,7108506,7108467,7108420,7108381,7108319,7108271,7108228,7108204,7108170,7108137,7108103,7108070,7108027,7107974,7107897,7107806,7107706,7107610,7107519,7107418,7107327,7107241,7107145,7107059,7106959,7106848,7106757,7106652,7106527,7106413,7106288,7106144,7105996,7105843,7105704,7105555,7105435,7105296,7105201,7105110,7105023,7104928,7104832,7104746,7104640,7104511,7104386,7104238,7104085,7103946,7103797,7103658,7103515,7103337,7103179,7103007,7102858,7102691,7102513,7102308,7102087,7101824,7101599,7101359,7101158,7100966,7100756,7100511,7100262,7100018,7099730,7099477,7099213,7098983,7098720,7098437,7098169,7097915,7097594,7097197,7096804,7096401,7096018,7095611,7095233,7094869,7094471,7094050,7093623,7093226,7092823,7092440,7092067,7091693,7091324,7090922,7090548,7090160,7089806,7089475,7089164,7088852,7088555,7088225,7087904,7087597,7087296,7087018,7086745,7086505,7086271,7086026,7085796,7085552,7085270,7085006,7084704,7084407,7084130,7083842,7083536,7083258,7083004,7082745,7082443,7082151,7081878,7081543,7081160,7080762,7080422,7080082,7079732,7079344,7078942,7078525,7078147,7077721,7077227,7076672,7076087,7075488,7074933,7074377,7073764,7073117,7072528,7071905,7071244,7070540,7069927,7069338,7068682,7068021,7067283,7066565,7065793,7064950,7064222,7063475,7062781,7062081,7061406,7060797,7060204,7059562,7058939,7058259,7057569,7056903,7056199,7055543,7054920,7054293,7053660,7053033,7052343,7051615,7050959,7050288,7049536,7048784,7048061,7047275,7046480,7045618,7044703,7043812,7042916,7042073,7041221,7040445,7039597,7038768,7037882,7036958,7036028,7035094,7034122,7033135,7032048,7030946,7029787,7028609,7027421,7026161,7024873,7023670,7022492,7021357,7020188,7018967,7017846,7016643,7015441,7014177,7012902,7011427,7010048,7008601,7007178,7005818,7004448,7003083,7001699,7000219,6998777,6997359,6996070,6994820,6993436,6992013,6990672,6989278,6987947,6986543,6985168,6983899,6982620,6981356,6980182,6979076,6977998,6976997,6975952,6974832,6973644,6972389,6971148,6969869,6968533,6967172,6965894,6964595,6963187,6961750,6960294,6958819,6957324,6955815,6954244,6952649,6951006,6949335,6947557,6945776,6943975,6942212,6940459,6938562,6936718,6934749,6932718,6930658,6928608,6926568,6924570,6922626,6920676,6918736,6916705,6914669,6912466,6910200,6907872,6905554,6903293,6900898,6898542,6896261,6893967,6891721,6889378,6887055,6884742,6882394,6880009,6877547,6874980,6872474,6870108,6867713,6865323,6863024,6860768,6858516,6856117,6853568,6851006,6848462,6845904,6843347,6840770,6838130,6835400,6832612,6829872,6827070,6824187,6821341,6818597,6815890,6813261,6810554,6807776,6805079,6802474,6799954,6797492,6794925,6792352,6789900,6787538,6785268,6782902,6780488,6778069,6775765,6773485,6771233,6768963,6766755,6764523,6762348,6760111,6757908,6755604,6753343,6751125,6748797,6746436,6743911,6741516,6739097,6736621,6734283,6731893,6729623,6727486,6725379,6723209,6721029,6718797,6716460,6714065,6711770,6709371,6706952,6704470,6701922,6699355,6696821,6694306,6691791,6689190,6686498,6683687,6680937,6678355,6675865,6673470,6671046,6668589,6666179,6663813,6661317,6658731,6656140,6653582,6650981,6648341,6645673,6642957,6640275,6637435,6634489,6631394,6628343,6625373,6622399,6619439,6616545,6613628,6610644,6607852,6605006,6602190,6599349,6596332,6593137,6589951,6586723,6583456,6580166,6576793,6573570,6570274,6566969,6563688,6560484]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def checked8:Passed (verify rs 6559105 7109105 1368624 1484160 win8):=⟨by decide +kernel⟩
theorem seg8:Through 7109105 1484160 :=
  zNX rs table_ok 6559105 7109105 1368624 1484160 win8 seg7 checked8.ok
def win9:List ℕ:=[7130415,7130204,7129979,7129721,7129457,7129170,7128916,7128691,7128470,7128260,7128039,7127781,7127536,7127302,7127072,7126818,7126530,7126233,7125913,7125620,7125371,7125141,7124897,7124653,7124399,7124140,7123848,7123479,7123163,7122828,7122488,7122181,7121889,7121592,7121285,7120974,7120687,7120399,7120098,7119829,7119571,7119269,7118972,7118694,7118435,7118210,7118014,7117817,7117655,7117511,7117353,7117200,7117056,7116922,7116812,7116716,7116620,7116534,7116476,7116409,7116337,7116246,7116170,7116093,7116007,7115949,7115906,7115863,7115830,7115787,7115734,7115662,7115585,7115533,7115494,7115466,7115442,7115427,7115408,7115389,7115375,7115355,7115341,7115327,7115298,7115260,7115231,7115193,7115145,7115087,7115039,7115006,7114987,7114953,7114920,7114881,7114838,7114785,7114723,7114666,7114599,7114503,7114426,7114350,7114278,7114196,7114086,7113962,7113818,7113650,7113483,7113334,7113229,7113138,7113032,7112932,7112831,7112721,7112640,7112587,7112529,7112472,7112414,7112366,7112323,7112285,7112232,7112156,7112079,7112002,7111916,7111835,7111749,7111677,7111595,7111523,7111466,7111413,7111361,7111298,7111188,7111102,7110992,7110867,7110738,7110599,7110436,7110312,7110201,7110091,7109991,7109919,7109871,7109823,7109780,7109746,7109708,7109651,7109598,7109536,7109483,7109430,7109363,7109320,7109287,7109258,7109219,7109186,7109157,7109143,7109133,7109119,7109109]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def checked9:Passed (verify rs 7109105 7130698 1484160 1488609 win9):=⟨by decide +kernel⟩
theorem seg9:Through 7130698 1488609 :=
  zNX rs table_ok 7109105 7130698 1484160 1488609 win9 seg8 checked9.ok
def win10:List ℕ:=[7473450,7471812,7470255,7468775,7467348,7465958,7464569,7463132,7461758,7460383,7459080,7457911,7456762,7455641,7454453,7453346,7452307,7451296,7450310,7449332,7448298,7447254,7446252,7445232,7444260,7443302,7442334,7441419,7440533,7439681,7438842,7437956,7437113,7436246,7435288,7434340,7433425,7432500,7431533,7430560,7429646,7428592,7427548,7426522,7425406,7424262,7423136,7422049,7420957,7419802,7418557,7417393,7416219,7415132,7413997,7412900,7411788,7410586,7409441,7408354,7407276,7406232,7405197,7404144,7403133,7402041,7401006,7399957,7398942,7397989,7397021,7396001,7394933,7393912,7392926,7391982,7391144,7390349,7389596,7388878,7388116,7387369,7386636,7385870,7385051,7384275,7383542,7382780,7382033,7381324,7380673,7380055,7379413,7378738,7378091,7377449,7376783,7376122,7375461,7374791,7374139,7373497,7372817,7372137,7371505,7370805,7370120,7369411,7368640,7367879,7367098,7366269,7365512,7364736,7363951,7363132,7362289,7361479,7360675,7359870,7359041,7358212,7357422,7356718,7355985,7355291,7354634,7354021,7353375,7352704,7352000,7351305,7350606,7349868,7349107,7348288,7347478,7346664,7345917,7345227,7344556,7343886,7343253,7342588,7341950,7341404,7340801,7340169,7339522,7338832,7338109,7337371,7336653,7335877,7335144,7334382,7333654,7332993,7332323,7331676,7331058,7330440,7329817,7329185,7328539,7327906,7327212,7326589,7325938,7325310,7324683,7324108,7323499,7322953,7322407,7321880,7321272,7320702,7320185,7319653,7319136,7318566,7317991,7317363,7316717,7315979,7315270,7314571,7313876,7313191,7312550,7311903,7311280,7310643,7310040,7309513,7309038,7308555,7308090,7307578,7307003,7306438,7305872,7305293,7304790,7304296,7303822,7303334,7302845,7302304,7301667,7301006,7300297,7299655,7299056,7298376,7297667,7296920,7296177,7295421,7294649,7293864,7293030,7292197,7291383,7290564,7289740,7288897,7288044,7287100,7286166,7285194,7284260,7283307,7282330,7281419,7280495,7279623,7278761,7277904,7276998,7276012,7275068,7274196,7273276,7272376,7271499,7270623,7269708,7268769,7267797,7266834,7265905,7264990,7264113,7263222,7262341,7261436,7260511,7259591,7258586,7257570,7256559,7255539,7254538,7253523,7252603,7251650,7250778,7249863,7248953,7248052,7247171,7246318,7245461,7244613,7243789,7242946,7242065,7241160,7240250,7239330,7238439,7237505,7236609,7235689,7234779,7233850,7232897,7232044,7231187,7230329,7229491,7228624,7227695,7226790,7225937,7225108,7224246,7223384,7222522,7221588,7220601,7219614,7218752,7217842,7216917,7215964,7214982,7214096,7213220,7212353,7211510,7210676,7209814,7209038,7208257,7207500,7206748,7205953,7205129,7204310,7203539,7202763,7201987,7201240,7200469,7199731,7199008,7198227,7197441,7196680,7195880,7195080,7194314,7193672,7193073,7192498,7191914,7191363,7190793,7190256,7189730,7189260,7188810,7188388,7187996,7187560,7187133,7186674,7186195,7185663,7185169,7184647,7184159,7183608,7183009,7182329,7181611,7180863,7180164,7179556,7178875,7178205,7177477,7176811,7176112,7175307,7174588,7173970,7173276,7172682,7172165,7171695,7171207,7170723,7170182,7169707,7169219,7168725,7168242,7167806,7167365,7166924,7166378,7165780,7165181,7164601,7164003,7163413,7162925,7162451,7161996,7161584,7161143,7160731,7160333,7159931,7159500,7159083,7158623,7158130,7157646,7157143,7156688,7156228,7155754,7155323,7154878,7154432,7153977,7153484,7153043,7152583,7152095,7151568,7151041,7150504,7149939,7149345,7148703,7148085,7147515,7146988,7146495,7146030,7145504,7144981,7144411,7143846,7143295,7142783,7142261,7141777,7141298,7140800,7140306,7139823,7139387,7138932,7138491,7138065,7137619,7137131,7136656,7136182,7135727,7135282,7134879,7134458,7134094,7133715,7133299,7132901,7132499,7132106,7131776,7131416,7131067]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def checked10:Passed (verify rs 7130698 7475045 1488609 1560224 win10):=⟨by decide +kernel⟩
theorem seg10:Through 7475045 1560224 :=
  zNX rs table_ok 7130698 7475045 1488609 1560224 win10 seg9 checked10.ok
def win11:List ℕ:=[8023656,8022196,8020797,8019393,8017966,8016548,8015164,8013775,8012457,8011207,8009914,8008511,8007069,8005550,8004065,8002662,8001258,7999898,7998514,7997082,7995606,7994165,7992632,7991132,7989662,7988230,7986745,7985260,7983751,7982281,7980753,7979220,7977625,7975996,7974387,7972792,7971168,7969716,7968222,7966680,7965080,7963489,7961914,7960285,7958594,7956889,7955145,7953483,7951879,7950212,7948597,7946945,7945417,7944013,7942634,7941226,7939789,7938376,7936824,7935358,7933935,7932517,7931052,7929596,7928120,7926563,7924978,7923330,7921673,7920178,7918598,7917122,7915618,7914119,7912615,7911015,7909458,7907859,7906249,7904582,7902896,7901205,7899529,7897847,7896219,7894600,7892966,7891362,7889776,7888191,7886553,7884943,7883415,7881863,7880249,7878678,7877112,7875545,7874013,7872417,7870865,7869299,7867723,7866119,7864480,7862885,7861343,7859724,7858158,7856519,7854824,7853119,7851389,7849689,7847974,7846240,7844616,7843031,7841369,7839716,7837958,7836320,7834605,7832900,7831161,7829528,7827856,7826232,7824589,7822923,7821275,7819570,7817874,7816126,7814435,7812806,7811192,7809458,7807662,7805813,7803882,7802000,7800093,7798216,7796329,7794413,7792458,7790466,7788521,7786447,7784521,7782687,7780857,7778998,7777193,7775478,7773801,7772158,7770515,7768839,7767143,7765452,7763809,7762305,7760729,7759125,7757601,7756078,7754478,7752989,7751403,7749799,7748223,7746680,7745109,7743552,7742115,7740688,7739318,7737910,7736492,7735055,7733666,7732334,7730984,7729662,7728349,7727051,7725772,7724555,7723406,7722251,7721006,7719670,7718333,7717002,7715742,7714544,7713342,7712130,7710899,7709620,7708289,7706842,7705486,7704126,7702771,7701477,7700184,7698871,7697554,7696261,7694915,7693478,7692027,7690542,7689086,7687701,7686221,7684612,7683036,7681532,7680066,7678663,7677355,7676062,7674768,7673417,7672076,7670764,7669399,7667986,7666606,7665160,7663670,7662132,7660566,7659028,7657553,7656130,7654674,7653247,7651829,7650287,7648763,7647288,7645770,7644280,7642934,7641593,7640242,7638910,7637684,7636444,7635184,7633982,7632717,7631419,7630178,7629005,7627855,7626686,7625494,7624291,7623118,7621882,7620574,7619262,7617983,7616714,7615396,7614146,7612896,7611593,7610266,7608810,7607373,7605984,7604499,7603086,7601711,7600399,7598962,7597496,7595973,7594464,7592917,7591394,7589827,7588371,7586824,7585306,7583773,7582202,7580679,7579117,7577517,7575951,7574279,7572631,7571041,7569513,7567942,7566515,7565092,7563660,7562290,7561006,7559674,7558329,7556978,7555622,7554281,7552988,7551685,7550377,7549055,7547599,7546109,7544730,7543345,7541942,7540500,7538977,7537492,7535964,7534407,7532922,7531423,7529967,7528516,7526992,7525493,7523956,7522495,7521038,7519515,7517992,7516416,7514840,7513264,7511698,7510002,7508288,7506573,7504872,7503234,7501629,7500111,7498636,7497160,7495632,7494143,7492514,7490895,7489386,7487849,7486278,7484721,7483068,7481507,7479969,7478432,7476851,7475232]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def checked11:Passed (verify rs 7475045 8025045 1560224 1675090 win11):=⟨by decide +kernel⟩
theorem seg11:Through 8025045 1675090 :=
  zNX rs table_ok 7475045 8025045 1560224 1675090 win11 seg10 checked11.ok
def win12:List ℕ:=[8573130,8571243,8569288,8567291,8565169,8563081,8560959,8558856,8556734,8554564,8552399,8550157,8547719,8545410,8543130,8540788,8538503,8536147,8533838,8531428,8529024,8526629,8524205,8521772,8519305,8516843,8514261,8511703,8509083,8506540,8504073,8501663,8499364,8497170,8495010,8492941,8490833,8488740,8486676,8484669,8482681,8480592,8478528,8476454,8474260,8472033,8469762,8467477,8465216,8462989,8460695,8458400,8456048,8453831,8451522,8449251,8447058,8444883,8442665,8440395,8438148,8435902,8433636,8431313,8428913,8426576,8424324,8422198,8420114,8417987,8415894,8413786,8411669,8409614,8407646,8405778,8403919,8402089,8400264,8398473,8396715,8394995,8393228,8391475,8389765,8387964,8386062,8384151,8382287,8380415,8378465,8376621,8374820,8373163,8371462,8369781,8368037,8366375,8364550,8362730,8360919,8359147,8357322,8355540,8353840,8352111,8350424,8348676,8346966,8345232,8343541,8341755,8339978,8338138,8336409,8334699,8332941,8331231,8329622,8328017,8326340,8324573,8322748,8321110,8319347,8317575,8315774,8313968,8312263,8310653,8309073,8307420,8305724,8304038,8302304,8300503,8298793,8297102,8295469,8293840,8292288,8290602,8288878,8287178,8285420,8283662,8281985,8280390,8278896,8277377,8275840,8274307,8272755,8271246,8269723,8268257,8266825,8265359,8263826,8262337,8260799,8259233,8257690,8256067,8254495,8253001,8251430,8249897,8248359,8246870,8245399,8243890,8242267,8240691,8239177,8237711,8236150,8234454,8232672,8230876,8229080,8227288,8225530,8223739,8221861,8219917,8218020,8216252,8214466,8212698,8210849,8209029,8207170,8205345,8203511,8201585,8199593,8197523,8195291,8193069,8190913,8188715,8186329,8184025,8181668,8179302,8176941,8174469,8172060,8169708,8167409,8165071,8162734,8160339,8157881,8155352,8153005,8150677,8148436,8146060,8143823,8141619,8139430,8137241,8135081,8133007,8130986,8128916,8126838,8124778,8122776,8120745,8118795,8116783,8114657,8112683,8110758,8108808,8106825,8104885,8102921,8100833,8098706,8096651,8094577,8092522,8090539,8088589,8086812,8085045,8083253,8081510,8079800,8078157,8076509,8074895,8073257,8071528,8069923,8068337,8066771,8065243,8063773,8062278,8060764,8059256,8057723,8056200,8054710,8053196,8051678,8050140,8048560,8047036,8045508,8044009,8042572,8041116,8039636,8038050,8036532,8034994,8033471,8031943,8030262,8028614,8027053,8025592]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def checked12:Passed (verify rs 8025045 8575045 1675090 1789803 win12):=⟨by decide +kernel⟩
theorem seg12:Through 8575045 1789803 :=
  zNX rs table_ok 8025045 8575045 1675090 1789803 win12 seg11 checked12.ok
def win13:List ℕ:=[9123408,9121765,9120213,9118724,9117215,9115625,9114020,9112454,9110854,9109182,9107577,9105987,9104378,9102792,9101197,9099640,9098031,9096402,9094721,9092987,9091201,9089462,9087795,9086099,9084341,9082478,9080572,9078713,9077037,9075422,9073784,9072122,9070412,9068616,9066728,9064808,9062920,9060918,9058950,9056957,9055003,9052981,9051003,9049068,9047075,9045020,9042932,9040843,9038678,9036561,9034501,9032547,9030612,9028725,9026799,9024898,9022953,9020951,9019011,9016999,9014896,9012927,9010973,9008990,9007084,9005206,9003223,9001269,8999238,8997322,8995425,8993576,8991827,8990189,8988503,8986884,8985236,8983479,8981735,8979905,8978104,8976394,8974684,8972960,8971278,8969612,8968002,8966407,8964788,8963112,8961411,8959744,8958058,8956377,8954748,8953134,8951678,8950159,8948627,8947055,8945494,8943999,8942510,8940958,8939415,8937950,8936436,8934985,8933576,8932183,8930822,8929486,8928121,8926727,8925204,8923652,8922071,8920490,8918780,8917142,8915547,8913885,8912156,8910484,8908860,8907236,8905708,8904262,8902830,8901335,8899980,8898590,8897201,8895779,8894313,8892852,8891362,8889849,8888460,8887042,8885590,8884158,8882798,8881442,8880135,8878880,8877601,8876403,8875129,8873888,8872638,8871355,8870090,8868744,8867432,8866110,8864783,8863494,8862187,8860893,8859614,8858163,8856769,8855485,8854250,8853119,8852056,8851059,8850058,8848995,8847984,8846954,8845963,8844952,8843970,8843012,8842150,8841259,8840296,8839281,8838270,8837346,8836402,8835525,8834644,8833753,8832819,8831938,8831090,8830271,8829457,8828609,8827727,8826913,8826089,8825294,8824499,8823747,8822976,8822257,8821486,8820768,8820063,8819374,8818698,8818052,8817376,8816754,8816140,8815551,8814924,8814253,8813559,8812869,8812232,8811552,8810852,8810244,8809569,8808946,8808347,8807772,8807260,8806786,8806311,8805804,8805320,8804822,8804343,8803897,8803452,8803049,8802590,8802149,8801737,8801248,8800793,8800329,8799850,8799347,8798858,8798341,8797795,8797244,8796751,8796219,8795658,8795093,8794456,8793795,8793110,8792430,8791707,8790988,8790236,8789489,8788694,8787841,8786989,8786122,8785197,8784206,8783286,8782366,8781461,8780479,8779416,8778352,8777351,8776360,8775354,8774333,8773375,8772374,8771354,8770343,8769256,8768193,8767081,8766028,8764964,8763915,8762928,8762018,8761089,8760136,8759111,8758182,8757257,8756280,8755274,8754302,8753392,8752491,8751495,8750431,8749378,8748276,8747193,8746082,8745110,8744156,8743218,8742317,8741426,8740502,8739568,8738643,8737791,8736938,8736100,8735314,8734524,8733714,8732958,8732244,8731583,8730907,8730175,8729466,8728738,8727962,8727224,8726453,8725734,8725040,8724374,8723655,8722975,8722238,8721485,8720705,8719924,8719148,8718444,8717735,8717031,8716308,8715555,8714808,8714047,8713261,8712490,8711738,8711034,8710310,8709592,8708797,8707896,8706972,8706067,8705152,8704251,8703351,8702441,8701506,8700606,8699686,8698714,8697770,8696913,8696017,8695126,8694211,8693268,8692338,8691285,8690216,8689225,8688209,8687170,8686140,8685058,8683942,8682806,8681671,8680498,8679338,8678189,8677063,8675856,8674625,8673399,8672268,8671162,8670060,8668891,8667694,8666506,8665237,8664010,8662856,8661726,8660614,8659489,8658330,8657127,8655925,8654632,8653425,8652285,8651135,8649957,8648687,8647384,8646082,8644827,8643519,8642173,8640678,8639217,8637747,8636267,8634792,8633268,8631764,8630308,8628794,8627209,8625480,8623727,8621983,8620220,8618448,8616729,8615057,8613280,8611507,8609778,8607972,8606123,8604246,8602373,8600500,8598637,8596793,8594977,8593186,8591294,8589435,8587605,8585608,8583587,8581618,8579750,8577934,8576105]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def checked13:Passed (verify rs 8575045 9125045 1789803 1904684 win13):=⟨by decide +kernel⟩
theorem seg13:Through 9125045 1904684 :=
  zNX rs table_ok 8575045 9125045 1789803 1904684 win13 seg12 checked13.ok
def win14:List ℕ:=[9672044,9669040,9666157,9663211,9660318,9657209,9654182,9651174,9648185,9645249,9642269,9639309,9636320,9633350,9630582,9627914,9625222,9622597,9619886,9617194,9614334,9611450,9608596,9605645,9602934,9600266,9597588,9594954,9592329,9589867,9587410,9585019,9582519,9579913,9577250,9574668,9572077,9569528,9566928,9564360,9561788,9559302,9556758,9554234,9551676,9549133,9546762,9544362,9541909,9539323,9536703,9534111,9531506,9528885,9526299,9523650,9520925,9518271,9515660,9513112,9510573,9508169,9505807,9503379,9500811,9498124,9495475,9492803,9490144,9487581,9485067,9482538,9479989,9477499,9474874,9472158,9469341,9466745,9464163,9461682,9459297,9456887,9454459,9452164,9449774,9447494,9445190,9442805,9440448,9438082,9435668,9433258,9430873,9428507,9426131,9423726,9421322,9418907,9416445,9414146,9411785,9409438,9407023,9404590,9402296,9400001,9397740,9395417,9392998,9390675,9388467,9386307,9384175,9381967,9379797,9377661,9375457,9373398,9371376,9369427,9367458,9365542,9363569,9361653,9359751,9357873,9356005,9354113,9352226,9350411,9348705,9346943,9345132,9343360,9341568,9339806,9338019,9336232,9334465,9332745,9330987,9329253,9327462,9325757,9324104,9322432,9320804,9319233,9317676,9316081,9314538,9313006,9311430,9309734,9307947,9306257,9304609,9302880,9301059,9299143,9297136,9295129,9293051,9291044,9289046,9287010,9284994,9282992,9280850,9278642,9276563,9274461,9272444,9270480,9268564,9266543,9264588,9262591,9260723,9258855,9257078,9255281,9253504,9251646,9249902,9248063,9246339,9244600,9242823,9240959,9239168,9237290,9235446,9233727,9232026,9230321,9228525,9226714,9224870,9223040,9221263,9219639,9217915,9216133,9214389,9212694,9211008,9209235,9207559,9205868,9204215,9202649,9201011,9199267,9197586,9195890,9194176,9192408,9190660,9188816,9186995,9185132,9183322,9181521,9179696,9177827,9175897,9173924,9171988,9170039,9168070,9166221,9164401,9162571,9160579,9158677,9156924,9155209,9153533,9151789,9150069,9148412,9146793,9145121,9143397,9141591,9139852,9138104,9136207,9134349,9132524,9130627,9128778,9126977,9125253]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def checked14:Passed (verify rs 9125045 9675045 1904684 2019222 win14):=⟨by decide +kernel⟩
theorem seg14:Through 9675045 2019222 :=
  zNX rs table_ok 9125045 9675045 1904684 2019222 win14 seg13 checked14.ok
def win15:List ℕ:=[10220353,10215654,10210888,10206041,10201174,10196384,10191465,10186555,10181741,10176990,10172243,10167424,10162783,10158261,10153816,10149433,10145112,10140820,10136620,10132280,10127931,10123663,10119299,10114830,10110318,10105892,10101586,10097399,10093347,10089256,10085070,10080869,10076625,10072185,10067754,10063295,10058940,10054385,10049801,10045275,10040834,10036327,10031820,10027207,10022675,10018101,10013651,10009235,10004708,10000172,9995641,9990942,9986372,9981788,9977472,9973228,9969076,9964999,9960942,9956909,9952914,9948862,9944977,9941016,9936959,9932868,9928883,9924893,9920989,9917238,9913440,9909589,9905853,9902131,9898356,9894400,9890381,9886400,9882626,9878818,9874991,9871341,9867566,9863926,9860333,9856702,9852995,9849249,9845523,9841796,9838060,9834261,9830549,9826799,9823182,9819575,9815748,9811907,9808223,9804520,9800880,9797105,9793566,9790093,9786524,9783023,9779435,9776087,9772753,9769549,9766478,9763499,9760476,9757430,9754417,9751452,9748530,9745508,9742389,9739271,9736172,9733097,9730189,9727162,9724240,9721333,9718258,9715211,9712265,9709257,9706158,9703116,9700051,9697043,9694106,9691276,9688339,9685360,9682275,9679348,9676331]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def checked15:Passed (verify rs 9675045 10225045 2019222 2133692 win15):=⟨by decide +kernel⟩
theorem seg15:Through 10225045 2133692 :=
  zNX rs table_ok 9675045 10225045 2019222 2133692 win15 seg14 checked15.ok
def win16:List ℕ:=[11520317,11515690,11511120,11506488,11501919,11497359,11492717,11488033,11483425,11478956,11474491,11469879,11465041,11460074,11455063,11449933,11444923,11439922,11435127,11430438,11425777,11421270,11416739,11412202,11407623,11402934,11398355,11393785,11389321,11384991,11380737,11376450,11372292,11368115,11364001,11359857,11355604,11351370,11347293,11343174,11339002,11334926,11330787,11326754,11322625,11318573,11314511,11310559,11306363,11302181,11298047,11293914,11289857,11285780,11281575,11277201,11272876,11268608,11264264,11259862,11255426,11251053,11246742,11242273,11237823,11233311,11228703,11224219,11219813,11215339,11210927,11206664,11202329,11198090,11193688,11189281,11185037,11180865,11176655,11172488,11168335,11164177,11160058,11156039,11151943,11147695,11143393,11139082,11134886,11130882,11126944,11123012,11119156,11115228,11111310,11107382,11103277,11099067,11095000,11090871,11086771,11082690,11078513,11074269,11070039,11065762,11061590,11057403,11053169,11048710,11044336,11039867,11035341,11030776,11026302,11021943,11017417,11012991,11008684,11004445,11000259,10996025,10991886,10987609,10983403,10979216,10974824,10970412,10966078,10961834,10957662,10953537,10949241,10945016,10940715,10936490,10932117,10927619,10923049,10918484,10914058,10909556,10905058,10900507,10895952,10891464,10886889,10882454,10877951,10873525,10869037,10864721,10860348,10855941,10851439,10846975,10842505,10838051,10833639,10829228,10824749,10820323,10816108,10811878,10807735,10803534,10799204,10794840,10790491,10786170,10781883,10777673,10773534,10769185,10764764,10760343,10756132,10751965,10747836,10743746,10739837,10735799,10731651,10727522,10723388,10719178,10715068,10710901,10706690,10702398,10698135,10693805,10689547,10685432,10681184,10676988,10672782,10668586,10664356,10660203,10656127,10652008,10647965,10643831,10639697,10635353,10631047,10626640,10622228,10617836,10613257,10608524,10604012,10599428,10594873,10590303,10585772,10581173,10576776,10572312,10567876,10563388,10558704,10554033,10549368,10544511,10539807,10535180,10530630,10526055,10521485,10516873,10512193,10507527,10502824,10498120,10493426,10488789,10484085,10479434,10474572,10470003,10465337,10460648,10455987,10451485,10446886,10442221,10437426,10432559,10427587,10422682,10417926,10413064,10408178,10403206,10398440,10393655,10388894,10384176,10379338,10374533,10369600,10364680,10359723,10354703,10349616,10344606,10339586,10334561,10329670,10324742,10319707,10314764,10309955,10305079,10300255,10295547,10290795,10285971,10281105,10276233,10271338,10266443,10261657,10256844,10251939,10247129,10242349,10237569,10232865,10228142]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def checked16:Passed (verify rs 10225045 11525045 2133692 2405084 win16):=⟨by decide +kernel⟩
theorem seg16:Through 11525045 2405084 :=
  zNX rs table_ok 10225045 11525045 2133692 2405084 win16 seg15 checked16.ok
def win17:List ℕ:=[12749375,12744297,12739215,12734143,12728845,12723533,12718206,12712866,12707577,12702150,12696546,12690841,12685040,12679225,12673272,12667351,12661431,12655424,12649341,12643291,12637390,12631484,12625740,12619858,12614029,12608439,12602816,12597250,12591727,12586257,12580921,12575412,12569975,12564510,12559193,12554164,12549163,12543999,12538922,12533782,12528786,12523743,12518780,12513655,12508539,12503548,12498633,12493738,12488905,12484043,12479196,12474324,12469400,12464716,12460064,12455365,12450705,12446130,12441599,12437092,12432580,12428024,12423421,12418909,12414373,12409861,12405248,12400645,12396061,12391707,12387319,12382869,12378405,12373850,12369170,12364370,12359470,12354541,12349440,12344305,12339204,12334002,12328757,12323603,12318401,12313247,12308088,12302603,12297056,12291577,12286107,12280713,12275219,12269864,12264374,12258981,12253717,12248548,12243203,12237982,12232722,12227635,12222601,12217615,12213007,12208293,12203431,12198584,12193837,12188985,12184152,12179314,12174462,12169729,12165001,12160120,12155239,12150358,12145477,12140505,12135586,12130528,12125489,12120636,12115645,12110616,12105749,12100921,12096260,12091614,12086977,12082331,12077804,12073278,12068641,12063842,12058994,12054075,12049232,12044485,12039671,12034814,12029948,12025081,12020277,12015511,12010860,12006304,12001797,11997400,11993132,11988716,11984280,11979864,11975342,11970830,11966279,11961796,11957226,11952594,11947886,11943120,11938401,11933616,11928836,11924118,11919304,11914423,11909412,11904565,11899761,11895038,11890185,11885367,11880515,11875739,11870973,11866054,11861067,11856277,11851377,11846491,11841644,11836839,11831982,11827106,11822503,11817914,11813642,11809383,11805182,11800857,11796479,11792096,11787670,11783570,11779489,11775398,11771140,11766915,11762748,11758648,11754715,11750711,11746898,11742956,11739071,11735081,11731196,11727177,11723298,11719427,11715591,11711639,11707586,11703592,11699558,11695482,11691521,11687646,11683660,11679685,11675613,11671666,11667614,11663749,11659859,11656123,11652334,11648545,11644704,11640713,11636877,11633078,11629237,11625371,11621386,11617439,11613425,11609406,11605368,11601330,11597172,11593091,11589183,11585140,11581035,11576829,11572691,11568643,11564505,11560333,11556065,11551720,11547304,11542777,11538404,11534021,11529610]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def checked17:Passed (verify rs 11525045 12754432 2405084 2661673 win17):=⟨by decide +kernel⟩
theorem seg17:Through 12754432 2661673 :=
  zNX rs table_ok 11525045 12754432 2405084 2661673 win17 seg16 checked17.ok
def win18:List ℕ:=[14044194,14034255,14024613,14015081,14005414,13995810,13986345,13976948,13967578,13958382,13949065,13939638,13930346,13920953,13911655,13902439,13893353,13884324,13875318,13866193,13857289,13848461,13839537,13830580,13821694,13813058,13804340,13795575,13786680,13777651,13768736,13759832,13751052,13742181,13733281,13724654,13716051,13707463,13699037,13690770,13682474,13674393,13666283,13658102,13649964,13641993,13633855,13625640,13617406,13609445,13601274,13592963,13584657,13576361,13567892,13559208,13550404,13541648,13532959,13524198,13515361,13506652,13498016,13489504,13481189,13472993,13464850,13456693,13448468,13440383,13432570,13424509,13416720,13408941,13401301,13393757,13386299,13378836,13371580,13364399,13357205,13350106,13342897,13335659,13328264,13320825,13313602,13306326,13299054,13291802,13284507,13277284,13270185,13263182,13256141,13249085,13242192,13235122,13228292,13221548,13214961,13208313,13201770,13195318,13188856,13182351,13175751,13168987,13162204,13155719,13149224,13142853,13136554,13130318,13124024,13117471,13111234,13105041,13098996,13093004,13086939,13080813,13074615,13068546,13062649,13056791,13051173,13045583,13039916,13034360,13028612,13022797,13017025,13011282,13005505,12999872,12994239,12988682,12983227,12977862,12972732,12967472,12962237,12957011,12951900,12946737,12941554,12936285,12931078,12925953,12920808,12915688,12910591,12905433,12900384,12895498,12890703,12885846,12881042,12876190,12871419,12866562,12861590,12856714,12851655,12846453,12841223,12835992,12830766,12825583,12820185,12814840,12809532,12804230,12799061,12793879,12788811,12783757,12778709,12773660,12768434,12763232,12758155]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def checked18:Passed (verify rs 12754432 14054432 2661673 2931991 win18):=⟨by decide +kernel⟩
theorem seg18:Through 14054432 2931991 :=
  zNX rs table_ok 12754432 14054432 2661673 2931991 win18 seg17 checked18.ok
def win19:List ℕ:=[15540959,15527451,15513743,15499928,15485941,15471682,15457388,15442961,15428668,15414417,15400435,15386430,15372553,15358959,15345681,15332504,15319374,15306255,15293140,15279986,15266804,15253661,15240349,15227167,15213889,15200789,15187909,15175119,15162258,15149450,15136814,15124053,15111053,15098015,15085226,15072523,15059954,15047533,15035022,15022549,15010013,14997320,14984646,14971957,14959206,14946795,14934542,14921897,14909232,14896534,14884156,14872014,14859957,14847930,14836041,14824066,14812292,14800557,14788783,14776889,14764776,14752566,14740442,14728410,14716406,14704465,14692567,14680850,14669167,14657557,14645879,14634411,14622820,14611381,14599938,14588576,14577224,14565972,14554572,14543287,14532174,14521052,14509924,14498917,14487867,14476960,14466139,14455323,14444364,14433630,14422890,14412084,14401302,14390759,14380293,14369597,14358633,14347894,14336939,14325903,14315077,14304118,14293005,14282012,14270919,14259820,14248631,14237072,14225399,14213879,14202225,14190739,14179664,14168624,14157640,14146805,14136100,14125480,14114573,14103480,14092515,14081666,14070989,14060370]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def checked19:Passed (verify rs 14054432 15554432 2931991 3244469 win19):=⟨by decide +kernel⟩
theorem seg19:Through 15554432 3244469 :=
  zNX rs table_ok 14054432 15554432 2931991 3244469 win19 seg18 checked19.ok
def win20:List ℕ:=[17037509,17020777,17004060,16987415,16970674,16953904,16937202,16920561,16903926,16887204,16870611,16853913,16836981,16820154,16803647,16786758,16769705,16752811,16735797,16718620,16701252,16684142,16667157,16650282,16633157,16616196,16599043,16582225,16565226,16548092,16530987,16513930,16496935,16479902,16462854,16445754,16428797,16411855,16394937,16377985,16361546,16345140,16328926,16312808,16296833,16281160,16265449,16249384,16233356,16217588,16201795,16185854,16169808,16153536,16137327,16121132,16104937,16088967,16072901,16057142,16041149,16025097,16008936,15992933,15977495,15961908,15946470,15931051,15915622,15900194,15884780,15869490,15854248,15839083,15823760,15808494,15793530,15778509,15763526,15748452,15733641,15719003,15704504,15690153,15675898,15661892,15647838,15633794,15620085,15606338,15592931,15579648,15566418]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def checked20:Passed (verify rs 15554432 17054432 3244469 3556902 win20):=⟨by decide +kernel⟩
theorem seg20:Through 17054432 3556902 :=
  zNX rs table_ok 15554432 17054432 3244469 3556902 win20 seg19 checked20.ok
def win21:List ℕ:=[18532444,18510377,18488395,18466702,18445142,18423879,18402923,18381943,18361073,18340308,18319831,18299531,18279159,18258941,18238981,18218350,18197619,18177042,18156521,18136308,18116127,18096282,18076227,18056272,18036638,18017042,17997393,17977826,17958197,17938673,17918938,17899567,17880120,17860543,17841048,17821898,17802925,17783860,17764777,17745842,17727056,17708227,17689541,17670774,17652112,17633728,17615334,17596831,17578475,17560048,17541918,17523664,17505457,17487494,17469441,17451076,17432702,17414342,17396207,17377928,17359635,17341644,17323294,17304790,17286564,17267941,17249509,17231005,17212262,17194046,17175882,17158202,17140297,17122900,17105445,17088110,17070924]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def checked21:Passed (verify rs 17054432 18554432 3556902 3868998 win21):=⟨by decide +kernel⟩
theorem seg21:Through 18554432 3868998 :=
  zNX rs table_ok 17054432 18554432 3556902 3868998 win21 seg20 checked21.ok
def win22:List ℕ:=[20028534,20002606,19976548,19950553,19924246,19897815,19871269,19844651,19818330,19792129,19765937,19739669,19713597,19687760,19661961,19636344,19610914,19585499,19560308,19535376,19510636,19485618,19461198,19436674,19412398,19388046,19363535,19339044,19314452,19290134,19265810,19241362,19216904,19192753,19168779,19144853,19121105,19097433,19073756,19049887,19026225,19002327,18978799,18955290,18931848,18908434,18885059,18862134,18839334,18816466,18793599,18770837,18747998,18725351,18702599,18680014,18657635,18635137,18612628,18590101,18568149]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def checked22:Passed (verify rs 18554432 20054432 3868998 4181335 win22):=⟨by decide +kernel⟩
theorem seg22:Through 20054432 4181335 :=
  zNX rs table_ok 18554432 20054432 3868998 4181335 win22 seg21 checked22.ok
def win23:List ℕ:=[21520246,21486007,21452256,21418454,21384785,21351082,21317361,21283869,21250536,21217274,21184501,21151967,21119472,21087327,21055583,21024185,20992835,20961585,20930435,20899320,20868309,20837625,20807342,20777486,20748018,20718756,20689897,20660735,20631526,20602671,20573663,20544612,20515690,20487122,20458488,20429824,20401822,20373825,20345794,20317993,20289861,20261897,20234216,20206702,20179265,20151914,20124870,20097926,20071471]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def checked23:Passed (verify rs 20054432 21554432 4181335 4492758 win23):=⟨by decide +kernel⟩
theorem seg23:Through 21554432 4492758 :=
  zNX rs table_ok 20054432 21554432 4181335 4492758 win23 seg22 checked23.ok
def win24:List ℕ:=[23013993,22973767,22933545,22893448,22853624,22813762,22774293,22734967,22695794,22656832,22617377,22578602,22539837,22500823,22461698,22422894,22384115,22345474,22307192,22269505,22232219,22194599,22157481,22120728,22084539,22049089,22014198,21979064,21943877,21909015,21873809,21838583,21803971,21769559,21735479,21701187,21666948,21632863,21598768,21564495]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def checked24:Passed (verify rs 21554432 23054432 4492758 4804606 win24):=⟨by decide +kernel⟩
theorem seg24:Through 23054432 4804606 :=
  zNX rs table_ok 21554432 23054432 4492758 4804606 win24 seg23 checked24.ok
def win25:List ℕ:=[24507036,24459615,24412511,24366010,24319441,24272705,24226353,24179933,24133446,24086749,24040693,23994594,23948519,23902813,23857519,23812115,23767132,23722719,23678632,23634938,23591445,23547909,23504971,23462240,23419820,23377438,23335755,23294126,23252376,23210425,23168628,23127142,23085924]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def checked25:Passed (verify rs 23054432 24554432 4804606 5116307 win25):=⟨by decide +kernel⟩
theorem seg25:Through 24554432 5116307 :=
  zNX rs table_ok 23054432 24554432 4804606 5116307 win25 seg24 checked25.ok
def win26:List ℕ:=[25998058,25942169,25886490,25830993,25775611,25720268,25665030,25610251,25555871,25501787,25447947,25394458,25341663,25289433,25237485,25185418,25133854,25082840,25032138,24981489,24930768,24880310,24830408,24780731,24731725,24682484,24634110,24585616]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def checked26:Passed (verify rs 24554432 26054432 5116307 5427586 win26):=⟨by decide +kernel⟩
theorem seg26:Through 26054432 5427586 :=
  zNX rs table_ok 24554432 26054432 5116307 5427586 win26 seg25 checked26.ok
def win27:List ℕ:=[27491681,27429292,27366763,27304412,27242621,27181606,27121348,27061315,27001412,26941379,26881293,26820982,26760839,26700912,26641598,26582676,26524310,26465891,26407401,26348901,26291287,26233318,26175997,26118876,26061818]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def checked27:Passed (verify rs 26054432 27554432 5427586 5739408 win27):=⟨by decide +kernel⟩
theorem seg27:Through 27554432 5739408 :=
  zNX rs table_ok 26054432 27554432 5427586 5739408 win27 seg26 checked27.ok
def win28:List ℕ:=[28983254,28912779,28842941,28773246,28703135,28634308,28565735,28497631,28430461,28363909,28297160,28230694,28164655,28098730,28033146,27968462,27903538,27838438,27773447,27708960,27644668,27581043]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def checked28:Passed (verify rs 27554432 29054432 5739408 6050802 win28):=⟨by decide +kernel⟩
theorem seg28:Through 29054432 6050802 :=
  zNX rs table_ok 27554432 29054432 5739408 6050802 win28 seg27 checked28.ok
def win29:List ℕ:=[30477250,30400524,30324383,30248452,30172914,30097342,30022384,29947732,29872840,29797748,29722282,29647438,29572676,29498417,29424704,29351709,29279404,29206635,29134292,29062930]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def checked29:Passed (verify rs 29054432 30554432 6050802 6362702 win29):=⟨by decide +kernel⟩
theorem seg29:Through 30554432 6362702 :=
  zNX rs table_ok 29054432 30554432 6050802 6362702 win29 seg28 checked29.ok
def win30:List ℕ:=[31966749,31879452,31792844,31706303,31620222,31535018,31449790,31365893,31282749,31200241,31118150,31037142,30957097,30878402,30800450,30722919,30645403,30568011]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def checked30:Passed (verify rs 30554432 32054432 6362702 6673663 win30):=⟨by decide +kernel⟩
theorem seg30:Through 32054432 6673663 :=
  zNX rs table_ok 30554432 32054432 6362702 6673663 win30 seg29 checked30.ok
def win31:List ℕ:=[33457239,33361607,33265544,33170209,33075985,32982216,32888912,32796073,32704814,32613991,32523115,32432834,32343213,32253913,32165203,32076665]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def checked31:Passed (verify rs 32054432 33554432 6673663 6984831 win31):=⟨by decide +kernel⟩
theorem seg31:Through 33554432 6984831 :=
  zNX rs table_ok 32054432 33554432 6673663 6984831 win31 seg30 checked31.ok
lemma peak:Q 30 X=C:=seg8.1
lemma finite_case (j:ℕ) (hj:1 ≤ j) (hn:j ≤ 2^25):Under j:=seg31.2 j hj hn
section PrimeEstimate
open Real Chebyshev
open ArithmeticFunction hiding log id
noncomputable def F (n:ℕ):=∑ i ∈ range n,Real.log ((i+1:ℕ):ℝ)
lemma Fsum (n m:ℕ) (hm:m ≤ n) :
    F m=∑ d ∈ Ioc 0 n,(↑(m/d):ℝ)*Λ d:=by
  have hh (i:ℕ) (hi:i ∈ range m) :
      Real.log ((i+1:ℕ):ℝ) =
        ∑ d ∈ Ioc 0 n,if d ∣ i+1 then Λ d else 0:=by
    have h:=Finset.mem_range.mp hi
    have hset:(Ioc 0 n).filter (fun d => d ∣ i+1)=(i+1).divisors:=by
      ext d
      rw [Finset.mem_filter,Finset.mem_Ioc,Nat.mem_divisors]
      refine ⟨fun hd => ⟨hd.2,by omega⟩,?_⟩
      rintro ⟨hd,-⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),
        (Nat.le_of_dvd (by omega:0 < i+1) hd).trans (by omega)⟩,hd⟩
    rw [← Finset.sum_filter,hset,vonMangoldt_sum]
  rw [F,Finset.sum_congr rfl hh,Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,Nat.card_multiples,nsmul_eq_mul]
lemma Fscaled (n k:ℕ) :
    F (n/k)=∑ d ∈ Ioc 0 n,(↑(n/d/k):ℝ)*Λ d:=by
  rw [Fsum n _ (Nat.div_le_self n k)]
  exact Finset.sum_congr rfl (fun d _ => by
    rw [Nat.div_div_eq_div_mul,mul_comm k,← Nat.div_div_eq_div_mul])
lemma cheb_integer (t:ℕ) (ht:1 ≤ t) :
    (if t < 6 then 1 else 0:ℕ)+t/2+t/3+t/5 ≤ t+t/30:=by
  split<;>omega
lemma cheb_step (n:ℕ) :
    ψ (n:ℝ) - ψ ((n/6:ℕ):ℝ)+F (n/2)+F (n/3)+F (n/5) ≤ F n+F (n/30):=by
  have hs:ψ ((n/6:ℕ):ℝ)=∑ d ∈ Ioc 0 n,if d ≤ n/6 then Λ d else 0:=by
    rw [psi,Nat.floor_natCast,← Finset.sum_filter]
    have he:(Ioc 0 n).filter (fun d => d ≤ n/6)=Ioc 0 (n/6):=by
      ext
      simp only [Finset.mem_filter,Finset.mem_Ioc]
      omega
    rw [he]
  rw [hs,psi,Nat.floor_natCast,Fscaled n 2,Fscaled n 3,Fscaled n 5,Fscaled n 30,
    Fsum n n le_rfl,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d hd
  have ⟨hd0,hd1⟩:=Finset.mem_Ioc.mp hd
  have h1:1 ≤ n/d:=(Nat.le_div_iff_mul_le hd0).mpr (by simpa)
  have h2:=cheb_integer (n/d) h1
  have he:d ≤ n/6 ↔ 6 ≤ n/d:=by
    rw [Nat.le_div_iff_mul_le (by decide:0 < 6),Nat.le_div_iff_mul_le hd0,mul_comm]
  have hv:0 ≤ Λ d:=vonMangoldt_nonneg
  by_cases h:d ≤ n/6
  · rw [if_pos h,sub_self,zero_add,← add_mul,← add_mul,← add_mul]
    rw [if_neg (not_lt.mpr (he.mp h)),zero_add] at h2
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hv
  · rw [if_neg h,sub_zero]
    have h3:=lt_of_not_ge (mt he.mpr h)
    rw [if_pos h3] at h2
    have h4:(1:ℝ)+↑(n/d/2)+↑(n/d/3)+↑(n/d/5) ≤ ↑(n/d)+↑(n/d/30):=by
      exact_mod_cast h2
    simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right h4 hv
noncomputable def S (t:ℝ):=t*Real.log t - t
lemma S_diff (x y:ℝ) (hx:0 < x) (hy:0 < y) :
    (y-x)*Real.log x ≤ S y - S x∧S y - S x ≤ (y-x)*Real.log y:=by
  have e (a b:ℝ) (ha:0 < a) (hb:0 < b) :
      b*(Real.log a - Real.log b) ≤ a-b:=by
    have hl:=Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at hl
    have h:=mul_le_mul_of_nonneg_left hl hb.le
    rwa [mul_sub b (a/b) 1,mul_div_cancel₀ _ hb.ne',mul_one] at h
  unfold S
  constructor<;>linarith [e x y hx hy,e y x hy hx]
lemma F_nat (n:ℕ) (hn:0 < n) :
    S n ≤ F n∧F n ≤ S n+1+Real.log n:=by
  induction n,hn using Nat.le_induction with
  | base => norm_num [S,F]
  | succ n hn ih =>
    have hs:F (n+1)=F n+Real.log (↑(n+1:ℕ)):=Finset.sum_range_succ _ _
    have hd:=S_diff n (↑(n+1:ℕ)) (by positivity) (by positivity)
    rw [hs]
    rw [Nat.cast_add_one,add_sub_cancel_left] at hd
    rw [Nat.cast_add_one]
    constructor<;>linarith
lemma F_approx (x:ℝ) (hx:1 ≤ x) :
    S x - Real.log x ≤ F ⌊x⌋₊∧F ⌊x⌋₊ ≤ S x+1+Real.log x:=by
  have hx0:0 < x:=by linarith
  have h:=Nat.floor_le hx0.le
  have h':=Nat.lt_floor_add_one x
  have hp:1 ≤ ⌊x⌋₊:=Nat.le_floor (by simpa using hx)
  have hf:=F_nat _ hp
  have ha:1 ≤ (⌊x⌋₊:ℝ):=by exact_mod_cast hp
  have hd:=S_diff ⌊x⌋₊ x (by linarith) hx0
  have h1:=Real.log_le_log (by linarith) h
  have h2:=Real.log_nonneg hx
  have h3:=Real.log_nonneg ha
  constructor<;>nlinarith
lemma F_div (n k:ℕ) (hp:0 < k) (hk:k ≤ n) :
    S ((n:ℝ)/k) - Real.log n ≤ F (n/k) ∧
      F (n/k) ≤ S ((n:ℝ)/k)+1+Real.log n:=by
  have h1:1 ≤ (n:ℝ)/k:=(one_le_div (by positivity)).mpr (by exact_mod_cast hk)
  have h2:(n:ℝ)/k ≤ n:=div_le_self (by positivity) (by exact_mod_cast hp:1 ≤ (k:ℝ))
  have h3:=Real.log_le_log (lt_of_lt_of_le zero_lt_one h1) h2
  have hh:=F_approx _ h1
  rw [Nat.floor_div_natCast,Nat.floor_natCast] at hh
  constructor<;>linarith
lemma logK :
    14*Real.log 2+9*Real.log 3+5*Real.log 5 ≤ (30:ℝ)*0.9215:=by
  have hn:((2^14*3^9*5^5)^50:ℕ) ≤ 2^1994:=by decide +kernel
  have hr:((2^14*3^9*5^5)^50:ℝ) ≤ 2^1994:=by exact_mod_cast hn
  have hh:=Real.log_le_log (by positivity) hr
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,
    Real.log_pow] at hh
  push_cast at hh
  linarith [Real.log_two_lt_d9]
lemma logK_scale (x:ℝ) (hx:0 < x) :
    S x+S (x/30) - S (x/2) - S (x/3) - S (x/5) ≤ 0.9215*x:=by
  have hl:Real.log 30=Real.log 2+Real.log 3+Real.log 5:=by
    rw [show (30:ℝ)=2*3*5 by norm_num,Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  unfold S
  rw [Real.log_div hx.ne' (by norm_num),Real.log_div hx.ne' (by norm_num),
    Real.log_div hx.ne' (by norm_num),Real.log_div hx.ne' (by norm_num),hl]
  linarith [mul_le_mul_of_nonneg_right logK hx.le]
lemma psi_step (n:ℕ) (hn:30 ≤ n) :
    ψ (n:ℝ) ≤ ψ ((n/6:ℕ):ℝ)+0.9215*n+2+5*Real.log n:=by
  have h2:=(F_div n 2 (by decide) (by omega)).1
  have h3:=(F_div n 3 (by decide) (by omega)).1
  have h5:=(F_div n 5 (by decide) (by omega)).1
  have h1:=(F_nat n (by omega)).2
  have h30:=(F_div n 30 (by decide) hn).2
  push_cast at h2 h3 h5 h30
  linarith [cheb_step n,logK_scale n (by positivity)]
open Real Chebyshev
open ArithmeticFunction hiding log id
lemma pi_le_n (n:ℕ):n.primeCounting ≤ n:=by
  rw [← Nat.primesLE_card_eq_primeCounting,Nat.primesLE_eq_filter_Icc_one]
  exact (Finset.card_filter_le _ _).trans (by simp [Nat.card_Icc])
lemma psi_quad (n:ℕ) :
    ψ (n:ℝ) ≤ 1.106*n+8*(1+Real.log n)^2:=by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hl:=Real.log_natCast_nonneg n
    by_cases hn:n < 30
    · have hx:(n:ℝ) ≤ 30:=by exact_mod_cast hn.le
      have hh:(n.primeCounting:ℝ) ≤ n:=by exact_mod_cast pi_le_n n
      refine le_trans (psi_le_primeCounting_mul_log n) ?_
      nlinarith [sq_nonneg (Real.log n - 1),mul_le_mul_of_nonneg_right hh hl,
        mul_le_mul_of_nonneg_right hx hl,Nat.cast_nonneg (α:=ℝ) n]
    · have h:30 ≤ n:=by omega
      have hv:1 ≤ (n/6:ℕ):=by omega
      have ht:6*(↑(n/6:ℕ):ℝ) ≤ n:=by exact_mod_cast (by omega:6*(n/6) ≤ n)
      have hx:0 < (↑(n/6:ℕ):ℝ):=by exact_mod_cast hv
      have h4:=Real.log_le_log (show 0 < 2^2*(↑(n/6:ℕ):ℝ) by positivity)
        (show 2^2*(↑(n/6:ℕ):ℝ) ≤ n by linarith)
      rw [Real.log_mul (by norm_num) hx.ne',Real.log_pow] at h4
      push_cast at h4
      have h5:1+Real.log (n/6:ℕ) ≤ Real.log n:=by linarith [Real.log_two_gt_d9]
      have h6:(1+Real.log (n/6:ℕ))^2 ≤ (Real.log n)^2 :=
        pow_le_pow_left₀ (by linarith [Real.log_natCast_nonneg (n/6)]) h5 _
      linarith [psi_step n h,ih (n/6) (by omega),Nat.cast_nonneg (α:=ℝ) n]
lemma log2048:(7.6:ℝ) < Real.log 2048∧Real.log 2048 < 8:=by
  rw [show (2048:ℝ)=2^11 by norm_num,Real.log_pow]
  push_cast
  constructor<;>linarith [Real.log_two_lt_d9,Real.log_two_gt_d9]
lemma log_sqrt_bound (x:ℝ) (hx:0 < x) :
    Real.log x ≤ 14+Real.sqrt x/1024:=by
  have hs:=Real.sqrt_pos.2 hx
  have h:=Real.log_le_sub_one_of_pos (show 0 < Real.sqrt x/2048 by positivity)
  rw [Real.log_div hs.ne' (by norm_num),Real.log_sqrt hx.le] at h
  linarith [log2048.2]
lemma theta_linear (n:ℕ):θ (n:ℝ) ≤ 1.107*n+4000:=by
  by_cases e:n=0
  · simp [e,theta_zero]
  have hs:=log_sqrt_bound n (by positivity)
  have hh:=Real.log_natCast_nonneg n
  have ht:(1+Real.log n)^2 ≤ (15+Real.sqrt n/1024)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hv:(15+Real.sqrt n/1024)^2 ≤ 450+2*(Real.sqrt n/1024)^2 :=
    by nlinarith [sq_nonneg (15 - Real.sqrt n/1024)]
  refine le_trans (theta_le_psi _) ?_
  linarith [psi_quad n,Real.sq_sqrt (Nat.cast_nonneg n),Nat.cast_nonneg (α:=ℝ) n]
noncomputable def discrepancy (n:ℕ):ℝ:=n.primeCounting*Real.log n - θ n
lemma discrepancy_succ (n:ℕ) :
    discrepancy (n+1)=discrepancy n+n.primeCounting *
      (Real.log (↑(n+1:ℕ)) - Real.log n):=by
  simp only [discrepancy,theta_eq_sum_primesLE_log,← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_succ]
  split
  · rw [Finset.card_insert_of_notMem (Nat.notMem_primesLE n),
      Finset.sum_insert (Nat.notMem_primesLE n),Nat.cast_add_one]
    ring
  · ring
lemma log_delta (x:ℝ) (hx:0 < x) :
    x*(Real.log (x+1) - Real.log x) ≤ 1:=by
  have h:=Real.log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
  rw [Real.log_div (by positivity) hx.ne'] at h
  have he:=mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub x ((x+1)/x) 1,mul_div_cancel₀ _ hx.ne',mul_one] at he
  linarith
lemma discrepancy_le_n (n:ℕ):discrepancy n ≤ n:=by
  induction n with
  | zero => simp [discrepancy,theta_zero]
  | succ n ih =>
    by_cases e:n=0
    · subst n
      simp [discrepancy,theta_one]
    have hp:0 < (n:ℝ):=by positivity
    have hh:(n.primeCounting:ℝ) ≤ n:=by exact_mod_cast pi_le_n n
    have hl:0 ≤ Real.log ((n:ℝ)+1) - Real.log n :=
      sub_nonneg.mpr (Real.log_le_log hp (by linarith))
    rw [discrepancy_succ,Nat.cast_add_one]
    exact add_le_add ih ((mul_le_mul_of_nonneg_right hh hl).trans (log_delta _ hp))
open Real Chebyshev
lemma log_large {x:ℝ} (hx:2048 ≤ x):7.6 < Real.log x :=
  lt_of_lt_of_le log2048.1 (Real.log_le_log (by norm_num) hx)
noncomputable def potential (x:ℝ) :=
  1.107*1.2*x/(Real.log x - 1.2)+1000*Real.log x - 4000
lemma pi_of_discrepancy (n:ℕ) (hn:2048 ≤ n) (hd:discrepancy n ≤ potential n) :
    (n.primeCounting:ℝ) ≤ 1.107*n/(Real.log n - 1.2)+1000:=by
  have hl:=log_large (by exact_mod_cast hn:2048 ≤ (n:ℝ))
  have h:0 < Real.log n:=by linarith
  have e:1.107*n/(Real.log n - 1.2)*Real.log n =
      1.107*n+1.107*1.2*n/(Real.log n - 1.2):=by
    have he:Real.log n - 1.2 ≠ 0:=by linarith
    field_simp
    ring
  unfold discrepancy potential at hd
  apply le_of_mul_le_mul_right _ h
  rw [add_mul,e]
  linarith [theta_linear n]
lemma potential_step (x:ℝ) (hx:2048 ≤ x) :
    potential x+(1.107*x/(Real.log x - 1.2)+1000) *
      (Real.log (x+1) - Real.log x) ≤ potential (x+1):=by
  have hl:=log_large hx
  have hp:0 < x:=by linarith
  have h':=Real.log_le_log hp (show x ≤ x+1 by linarith)
  let d:=Real.log (x+1) - Real.log x
  have hd:0 ≤ d:=by dsimp [d]; linarith
  have he:x*d ≤ 1:=log_delta x hp
  have he':d ≤ 0.001:=by nlinarith
  have hQ:0 < Real.log x-1.2:=by linarith
  have hQ':0 < Real.log (x+1)-1.2:=by linarith
  have ht:1.107*x/(Real.log x-1.2)*d ≤ 1.107/(Real.log x-1.2):=by
    rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hQ]
    linarith
  have hu:1.107*1.2*x/(Real.log x-1.2)+1.107/(Real.log x-1.2) ≤
      1.107*1.2*(x+1)/(Real.log (x+1)-1.2):=by
    rw [← add_div,div_le_div_iff₀ hQ hQ']
    dsimp [d] at he he'
    linarith
  unfold potential
  rw [add_mul]
  dsimp [d] at ht
  linarith
lemma discrepancy_bound (n:ℕ) (hn:2048 ≤ n) :
    discrepancy n ≤ potential n:=by
  induction n,hn using Nat.le_induction with
  | base =>
    refine le_trans (discrepancy_le_n _) ?_
    unfold potential
    norm_num only [Nat.cast_ofNat]
    have hl:=log2048.1
    have he:(0:ℝ) ≤ 1.107*1.2*2048/(Real.log 2048-1.2) :=
      div_nonneg (by norm_num) (by linarith)
    linarith
  | succ n hn ih =>
    have hx:2048 ≤ (n:ℝ):=by exact_mod_cast hn
    have hv:=Real.log_le_log (show 0 < (n:ℝ) by linarith) (show (n:ℝ) ≤ n+1 by linarith)
    rw [discrepancy_succ,Nat.cast_add_one]
    exact le_trans (add_le_add ih (mul_le_mul_of_nonneg_right (pi_of_discrepancy n hn ih)
      (sub_nonneg.mpr hv))) (potential_step _ hx)
lemma log_tangent (x:ℝ) (hx:0 < x) :
    Real.log x ≤ 25*Real.log 2+x/2^25 - 1:=by
  have h:=Real.log_le_sub_one_of_pos (show 0 < x/2^25 by positivity)
  rw [Real.log_div hx.ne' (by positivity),Real.log_pow] at h
  push_cast at h
  linarith
lemma pi_bound (n:ℕ) (hn:2^25 ≤ n) :
    (n.primeCounting:ℝ) ≤ 1.108*n/(Real.log n - 1.2):=by
  have hh:2048 ≤ n:=by omega
  have hx:(2:ℝ)^25 ≤ n:=by exact_mod_cast hn
  have ht:=log_large (show 2048 ≤ (n:ℝ) by linarith)
  have hv:=log_tangent n (by linarith)
  refine le_trans (pi_of_discrepancy _ hh (discrepancy_bound _ hh)) ?_
  have he:0 < Real.log n - 1.2:=by linarith
  rw [le_div_iff₀ he,add_mul,div_mul_cancel₀ _ he.ne']
  linarith [Real.log_two_lt_d9]
end PrimeEstimate
section TripleBound
open Real Chebyshev
def triples {α:Type} (s:Finset α):=s ×ˢ (s ×ˢ s)
def distinct3 {α:Type} (z:α × α × α):=z.1 ≠ z.2.1∧z.1 ≠ z.2.2∧z.2.1 ≠ z.2.2
def val3 (z:ℕ × ℕ × ℕ):=z.1*(z.2.1*z.2.2)
def triSet (n:ℕ):=(triples n.primesLE).filter (fun z => val3 z ≤ n ∧
    z.1 ≠ z.2.1∧z.1 ≠ z.2.2∧z.2.1 ≠ z.2.2)
def orders (p q r:ℕ):Finset (ℕ × ℕ × ℕ) :=
  {(p,q,r),(p,r,q),(q,p,r),(q,r,p),(r,p,q),(r,q,p)}
lemma orders_size {p q r:ℕ} (h:p < q) (k:q < r) :
    (orders p q r).card=6:=by
  have t:=h.trans k
  simp [orders,h.ne,h.ne',k.ne,k.ne',t.ne,t.ne']
lemma orders_sum {p q r:ℕ} (hp:p.Prime) (hq:q.Prime) (hr:r.Prime)
    (h:p < q) (k:q < r) :
    ∑ z ∈ orders p q r,Real.log z.2.2=2*Real.log (↑(p*(q*r):ℕ)):=by
  have t:=h.trans k
  simp [orders,Finset.sum_insert,h.ne,h.ne',k.ne,k.ne',t.ne,t.ne',
    Real.log_mul,hp.ne_zero,hq.ne_zero,hr.ne_zero]
  ring
lemma orders_sub (n p q r:ℕ) (hp:p.Prime) (hq:q.Prime) (hr:r.Prime)
    (h:p < q) (k:q < r) (hn:p*(q*r) ≤ n) :
    orders p q r ⊆ (triSet n).filter (fun z => val3 z=p*(q*r)):=by
  have t:=h.trans k
  have hp':p ∈ n.primesLE:=Nat.mem_primesLE.mpr
    ⟨(Nat.le_mul_of_pos_right _ (Nat.mul_pos hq.pos hr.pos)).trans hn,hp⟩
  have he:=(Nat.le_mul_of_pos_left (q*r) hp.pos).trans hn
  have hq':q ∈ n.primesLE:=Nat.mem_primesLE.mpr ⟨(Nat.le_mul_of_pos_right _ hr.pos).trans he,hq⟩
  have hr':r ∈ n.primesLE:=Nat.mem_primesLE.mpr ⟨(Nat.le_mul_of_pos_left _ hq.pos).trans he,hr⟩
  intro z hz
  simp only [orders,Finset.mem_insert,Finset.mem_singleton] at hz
  have hv:val3 z=p*(q*r):=by
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl<;>simp only [val3]<;>ac_rfl
  simp only [triSet,Finset.mem_filter,triples,Finset.mem_product,hv,hn,and_true,true_and]
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [hp',hq',hr',h.ne,h.ne',k.ne,k.ne',t.ne,t.ne']
noncomputable def V (n:ℕ):=∑ m ∈ selected n,Real.log m
lemma tri_count (n:ℕ):6*Q 30 n ≤ (triSet n).card:=by
  change 6*(selected n).card ≤ _
  calc
    _=∑ _m ∈ selected n,6:=by simp [mul_comm]
    _ ≤ ∑ m ∈ selected n,((triSet n).filter fun z => val3 z=m).card:=by
      refine Finset.sum_le_sum fun m hm => ?_
      obtain ⟨h,h'⟩:=Finset.mem_filter.mp hm
      obtain ⟨p,_,hp,⟨q,r,hq,hr,hpq,hqr,rfl⟩,rfl⟩ :=
        triple_factor (Finset.mem_Icc.mp h).1 h'
      rw [← orders_size hpq hqr]
      exact Finset.card_le_card (orders_sub n p q r hp hq hr hpq hqr (Finset.mem_Icc.mp h).2)
    _ ≤ _:=by
      have h:=Finset.sum_fiberwise_eq_sum_filter (triSet n) (selected n) val3 (fun _ => (1:ℕ))
      simp only [Finset.sum_const,smul_eq_mul,mul_one] at h
      rw [h]
      exact Finset.card_filter_le _ _
lemma tri_sum (n:ℕ) :
    2* V n ≤ ∑ z ∈ triSet n,Real.log z.2.2:=by
  rw [V,Finset.mul_sum]
  calc
    _ ≤ ∑ m ∈ selected n,∑ z ∈ triSet n with val3 z=m,Real.log z.2.2:=by
      refine Finset.sum_le_sum fun m hm => ?_
      obtain ⟨h,h'⟩:=Finset.mem_filter.mp hm
      obtain ⟨p,_,hp,⟨q,r,hq,hr,hpq,hqr,rfl⟩,rfl⟩ :=
        triple_factor (Finset.mem_Icc.mp h).1 h'
      rw [← orders_sum hp hq hr hpq hqr]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (orders_sub n p q r hp hq hr hpq hqr (Finset.mem_Icc.mp h).2)
        (fun _ _ _ => Real.log_natCast_nonneg _)
    _ ≤ _:=by
      rw [Finset.sum_fiberwise_eq_sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Real.log_natCast_nonneg _)
noncomputable def H (n:ℕ):=∑ p ∈ n.primesLE,(p:ℝ)⁻¹
lemma V_bound (n:ℕ):2*V n ≤ Real.log 4*n*(H n)^2:=by
  refine (tri_sum n).trans ?_
  have he:(∑ z ∈ triSet n,Real.log z.2.2) ≤
      ∑ z ∈ triples n.primesLE,if val3 z ≤ n then Real.log z.2.2 else 0:=by
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.1⟩)
      (fun _ _ _ => Real.log_natCast_nonneg _)
  refine he.trans ?_
  rw [triples,Finset.sum_product,H,pow_two,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [Finset.sum_product,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  have pp:=(Nat.mem_primesLE.mp hp).2
  have pq:=(Nat.mem_primesLE.mp hq).2
  have ht:(n.primesLE.filter (fun r => val3 (p,q,r) ≤ n))=(n/(p*q)).primesLE:=by
    apply Finset.ext
    intro r
    rw [Finset.mem_filter,Nat.mem_primesLE,Nat.mem_primesLE,Nat.le_div_iff_mul_le (Nat.mul_pos pp.pos pq.pos)]
    dsimp only [val3]
    rw [mul_comm r,mul_assoc]
    have hm:=Nat.le_mul_of_pos_left r pq.pos
    have hu:=Nat.le_mul_of_pos_left (q*r) pp.pos
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hm.trans (hu.trans h.1),h.2⟩,h.1⟩⟩
  rw [← Finset.sum_filter,ht,← theta_eq_sum_primesLE_log]
  have h1:=theta_le_log4_mul_x (Nat.cast_nonneg (α:=ℝ) (n/(p*q)))
  have h2:(↑(n/(p*q)):ℝ) ≤ (n:ℝ)/(p*q):=by
    rw [le_div_iff₀ (by exact_mod_cast (Nat.mul_pos pp.pos pq.pos))]
    exact_mod_cast Nat.div_mul_le_self n (p*q)
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 (Real.log_nonneg (by norm_num))).trans_eq
    (by rw [div_eq_mul_inv,mul_inv]; ring))
open Real Chebyshev
lemma theta_coarse (x:ℝ) (hx:0 ≤ x):θ x ≤ 1.39*x:=by
  refine le_trans (theta_le_log4_mul_x hx) (mul_le_mul_of_nonneg_right ?_ hx)
  rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9]
lemma log_lower (x y:ℝ) (hx:0 < x) (hy:0 < y) :
    y-x ≤ y*(Real.log y - Real.log x):=by
  have h:=Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have hh:=mul_le_mul_of_nonneg_left h hy.le
  rw [mul_sub y (x/y) 1,mul_div_cancel₀ _ hy.ne',mul_one] at hh
  linarith
lemma log_log_step (x:ℝ) (hx:1 < x) :
    (1:ℝ) / ((x+1)*Real.log (x+1)) ≤ Real.log (Real.log (x+1)) - Real.log (Real.log x):=by
  have hx0:0 < x:=by linarith
  have hx':1 < x+1:=by linarith
  have hl:=Real.log_pos hx
  have hl':=Real.log_pos hx'
  rw [div_le_iff₀ (by positivity)]
  have he:=log_lower x (x+1) hx0 (by positivity)
  have he':=log_lower _ _ hl hl'
  linarith [mul_le_mul_of_nonneg_left he' (show 0 ≤ x+1 by linarith)]
noncomputable def U (n:ℕ):=H n - θ n / ((n:ℝ)*Real.log n)
lemma U_succ (n:ℕ) (hn:1 < n) :
    U (n+1)=H n - θ n / ((↑(n+1:ℕ):ℝ)*Real.log (↑(n+1:ℕ))):=by
  have h:0 < (↑(n+1:ℕ):ℝ):=by positivity
  have hl:=Real.log_pos (by exact_mod_cast (show 1 < n+1 by omega):1 < (↑(n+1:ℕ):ℝ))
  simp only [U,H,theta_eq_sum_primesLE_log,Nat.primesLE_succ]
  split
  · rw [Finset.sum_insert (Nat.notMem_primesLE n),Finset.sum_insert (Nat.notMem_primesLE n),
      add_div,show Real.log (↑(n+1:ℕ)) / ((↑(n+1:ℕ):ℝ)*Real.log (↑(n+1:ℕ))) =
        (↑(n+1:ℕ):ℝ)⁻¹ by field_simp]
    ring
  · rfl
lemma U_step (n:ℕ) (hn:1 < n) :
    U (n+1)+1.39 / Real.log (↑(n+1:ℕ)) ≤
      U n+1.39 / Real.log n +
      1.39*(Real.log (Real.log (↑(n+1:ℕ))) - Real.log (Real.log n)):=by
  have hx:1 < (n:ℝ):=by exact_mod_cast hn
  have h0:0 < (n:ℝ):=by linarith
  have hl:=Real.log_pos hx
  have hl':=Real.log_pos (show (1:ℝ) < n+1 by linarith)
  have hd:0 ≤ (1:ℝ)/(n*Real.log n) - 1/((n+1)*Real.log ((n:ℝ)+1)):=by
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul (by linarith) (Real.log_le_log h0 (by linarith)) hl.le (by positivity)
  have hh:=mul_le_mul_of_nonneg_right (theta_coarse _ h0.le) hd
  have he:1.39*(n:ℝ) *
      (1 / (n*Real.log n) - 1 / ((n+1)*Real.log ((n:ℝ)+1))) =
      1.39 / Real.log n - 1.39 / Real.log ((n:ℝ)+1)+1.39*(1/((n+1)*Real.log ((n:ℝ)+1))):=by
    field_simp
    ring
  rw [he,mul_sub,← mul_div_assoc,← mul_div_assoc,mul_one] at hh
  rw [U_succ n hn,Nat.cast_add_one,U]
  linarith [log_log_step n hx]
lemma log16:2.77 < Real.log 16∧Real.log 16 < 2.78:=by
  rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]
  push_cast
  constructor<;>linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]
lemma H16:H 16 ≤ 1.35:=by
  have he:Nat.primesLE 16={2,3,5,7,11,13}:=by decide
  rw [H,he]
  norm_num [Finset.sum_insert]
lemma U_bound (n:ℕ) (hn:16 ≤ n) :
    U n+1.39 / Real.log n ≤ 0.6+1.39*Real.log (Real.log n):=by
  induction n,hn using Nat.le_induction with
  | base =>
    unfold U
    norm_num only [Nat.cast_ofNat]
    have hl:=log16.1
    have hu:=log16.2
    have hx:=log_lower 2 (Real.log 16) (by norm_num) (by linarith)
    have hlog:0.95 ≤ Real.log (Real.log 16):=by
      by_contra! h
      nlinarith [Real.log_two_gt_d9]
    have h':(1.39:ℝ) / Real.log 16 ≤ 0.51 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hz:0 ≤ θ 16 / (16*Real.log 16) :=
      div_nonneg (theta_nonneg _) (by linarith)
    linarith [H16]
  | succ n hn ih =>
    linarith [U_step n (by omega)]
lemma H_bound (n:ℕ) (hn:16 ≤ n) :
    H n ≤ 0.6+1.39*Real.log (Real.log n):=by
  have hx:1 < (n:ℝ):=by exact_mod_cast (show 1 < n by omega)
  have h0:0 < (n:ℝ):=by linarith
  have hl:=Real.log_pos hx
  refine le_trans ?_ (U_bound n hn)
  have he:=div_le_div_of_nonneg_right (theta_coarse _ h0.le)
    (show 0 ≤ (n:ℝ)*Real.log n by positivity)
  have he':(1.39:ℝ)*n/(n*Real.log n)=1.39/Real.log n:=by field_simp
  rw [he'] at he
  unfold U
  linarith
open Real Chebyshev
lemma H_log (n:ℕ) (hn:16 ≤ n) (hl:256 ≤ Real.log n) :
    Real.log 4*(H n)^2 ≤ 2*((C:ℝ)/X)*(Real.log n - 1):=by
  let t:=Real.sqrt (Real.log n)
  have ht:16 ≤ t:=(Real.le_sqrt (by norm_num) (by linarith)).mpr (by norm_num; linarith)
  have he:t^2=Real.log n:=Real.sq_sqrt (by linarith)
  have h:=Real.log_le_sub_one_of_pos (show 0 < t/16 by linarith)
  rw [Real.log_div (by linarith) (by norm_num)] at h
  have hh:Real.log (Real.log n)=2*Real.log t:=by
    conv_lhs => rw [← he,Real.log_pow]
    norm_num
  have hb:H n ≤ 0.53*t:=by linarith [H_bound n hn,log16.2]
  have hp:0 ≤ H n:=Finset.sum_nonneg fun _ _ => by positivity
  have h2:=pow_le_pow_left₀ hp hb 2
  have h4:Real.log 4 ≤ 1.39:=by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  refine le_trans (mul_le_mul_of_nonneg_right h4 (sq_nonneg _)) ?_
  rw [mul_pow,he] at h2
  norm_num only [C,X,Nat.cast_ofNat]
  linarith
noncomputable def gap (n:ℕ):ℝ:=Q 30 n*Real.log n - V n
lemma selected_succ (n:ℕ) :
    selected (n+1)=if sig (n+1)=sig 30 then insert (n+1) (selected n) else selected n:=by
  ext m
  have hm:1 ≤ n+1:=by omega
  split<;>simp only [selected,Finset.mem_filter,Finset.mem_Icc,Finset.mem_insert]<;>grind
lemma gap_step (n:ℕ) :
    gap (n+1)=gap n+(Q 30 n:ℝ)*(Real.log (↑(n+1:ℕ)) - Real.log n):=by
  have h:n+1 ∉ selected n:=by simp [selected]
  change ((selected (n+1)).card:ℝ)*Real.log (↑(n+1:ℕ)) - V (n+1) =
    ((selected n).card:ℝ)*Real.log n - V n +
      ((selected n).card:ℝ)*(Real.log (↑(n+1:ℕ)) - Real.log n)
  rw [V,V,selected_succ]
  split
  · rw [Finset.card_insert_of_notMem h,Finset.sum_insert h,Nat.cast_add_one]
    ring
  · ring
lemma gap_bound (n:ℕ) (hh:∀ j < n,Q 30 j*X ≤ C*j) :
    gap n ≤ ((C:ℝ)/X)*n:=by
  induction n with
  | zero => simp [gap,V,selected]
  | succ n ih =>
    have hC:0 ≤ (C:ℝ)/X:=by positivity
    have hX:0 < (X:ℝ):=by norm_num [X]
    have h1:(Q 30 n:ℝ) ≤ ((C:ℝ)/X)*n:=by
      rw [div_mul_eq_mul_div,le_div_iff₀ hX]
      exact_mod_cast hh n (by omega)
    rw [gap_step,Nat.cast_add_one,mul_add,mul_one]
    refine add_le_add (ih (fun j hj => hh j (by omega))) ?_
    by_cases e:n=0
    · simpa [e] using hC
    have hp:0 < (n:ℝ):=by positivity
    have hl:=Real.log_le_log hp (show (n:ℝ) ≤ n+1 by linarith)
    refine le_trans (mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hl)) ?_
    rw [mul_assoc]
    simpa using mul_le_mul_of_nonneg_left (log_delta n hp) hC
lemma far_case (n:ℕ) (hn:16 ≤ n) (hl:256 ≤ Real.log n)
    (hh:∀ j < n,Q 30 j*X ≤ C*j):Q 30 n*X ≤ C*n:=by
  have h1:=mul_le_mul_of_nonneg_right (H_log n hn hl) (Nat.cast_nonneg (α:=ℝ) n)
  have h2:=V_bound n
  have h3:=gap_bound n hh
  unfold gap at h3
  have h4:(Q 30 n:ℝ) ≤ ((C:ℝ)/X)*n:=by
    apply le_of_mul_le_mul_right _ (show 0 < Real.log n by linarith)
    linarith
  rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num [X]:0 < (X:ℝ))] at h4
  exact_mod_cast h4
section Cubic
variable {α:Type} [DecidableEq α]
def good (s:Finset α):=(triples s).filter
  (fun z => z.1 ≠ z.2.1∧z.1 ≠ z.2.2∧z.2.1 ≠ z.2.2)
def wt (f:α→ℕ) (z:α × α × α):=f z.1*f z.2.1*f z.2.2
lemma cubic_id (a b c:α) (v:ℕ) :
    (if a ≠ b∧a ≠ c∧b ≠ c then v else 0) +
      (if a=b then v else 0)+(if a=c then v else 0)+(if b=c then v else 0) =
      v+2*(if a=b∧b=c then v else 0):=by
  by_cases h:a=b
  · subst b
    by_cases h:a=c<;>simp [h]<;>omega
  · by_cases k:a=c
    · subst c
      simp [h,Ne.symm h]
    · by_cases t:b=c<;>simp [h,k,t]
omit [DecidableEq α] in
lemma cube_split (s:Finset α) (F:α × α × α→ℕ) :
    ∑ z ∈ triples s,F z=∑ a ∈ s,∑ b ∈ s,∑ c ∈ s,F (a,b,c):=by
  rw [triples,Finset.sum_product]
  simp_rw [Finset.sum_product]
omit [DecidableEq α] in
lemma cube_all (s:Finset α) (f:α→ℕ) :
    ∑ z ∈ triples s,wt f z=(∑ a ∈ s,f a)^3:=by
  rw [cube_split]
  simp only [wt,← Finset.mul_sum,← Finset.sum_mul]
  ring
lemma cube_12 (s:Finset α) (f:α→ℕ) :
    (∑ z ∈ triples s,if z.1=z.2.1 then wt f z else 0) =
      (∑ a ∈ s,f a^2)*(∑ a ∈ s,f a):=by
  rw [cube_split,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_eq_single_of_mem a ha]
  · simp [wt,← Finset.mul_sum,sq]
  · intro b _ hb
    simp [Ne.symm hb]
lemma cube_13 (s:Finset α) (f:α→ℕ) :
    (∑ z ∈ triples s,if z.1=z.2.2 then wt f z else 0) =
      (∑ a ∈ s,f a^2)*(∑ a ∈ s,f a):=by
  rw [cube_split,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [wt,Finset.sum_ite_eq,if_pos ha]
  ring
lemma cube_23 (s:Finset α) (f:α→ℕ) :
    (∑ z ∈ triples s,if z.2.1=z.2.2 then wt f z else 0) =
      (∑ a ∈ s,f a^2)*(∑ a ∈ s,f a):=by
  rw [cube_split,mul_comm,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  simp only [wt,Finset.sum_ite_eq,if_pos hb]
  ring
lemma cube_123 (s:Finset α) (f:α→ℕ) :
    (∑ z ∈ triples s,if z.1=z.2.1∧z.2.1=z.2.2 then wt f z else 0) =
      ∑ a ∈ s,f a^3:=by
  rw [cube_split]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_eq_single_of_mem a ha]
  · simp [wt,ha]
    ring
  · intro b _ hb
    simp [Ne.symm hb]
lemma cube (s:Finset α) (f:α→ℕ) :
    (∑ a ∈ s,f a)^3+2*(∑ a ∈ s,f a^3) -
      3*(∑ a ∈ s,f a^2)*(∑ a ∈ s,f a)=∑ z ∈ good s,wt f z:=by
  have h:=Finset.sum_congr (s₁:=triples s) rfl
    (fun z _ => cubic_id z.1 z.2.1 z.2.2 (wt f z))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,cube_all,cube_12,cube_13,cube_23,
    cube_123] at h
  rw [good,Finset.sum_filter,← h,mul_assoc 3]
  omega
end Cubic
abbrev Index:=(i:ℕ) × ℕ
def slots (a:ℕ→ℕ) (M:ℕ):Finset Index :=
  (range M).sigma fun i => range (a i)
def powerWord (w t M:ℕ) (a:ℕ→ℕ) :=
  ∑ i ∈ range M,a i*(1<<<(w*(t*i)))
def cubicWord (w M:ℕ) (a:ℕ→ℕ) :=
  let A:=powerWord w 1 M a
  let D:=powerWord w 2 M a
  let E:=powerWord w 3 M a
  A^3+2*E - 3*D*A
def depth (z:Index × Index × Index):=z.1.1+z.2.1.1+z.2.2.1
lemma slots_power (w t M:ℕ) (a:ℕ→ℕ) :
    powerWord w t M a=∑ z ∈ slots a M,((2:ℕ)^(w*z.1))^t:=by
  rw [slots,Finset.sum_sigma,powerWord]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,Nat.shiftLeft_eq,one_mul,
    ← pow_mul,mul_assoc,mul_comm t i]
lemma cubicWord_eq (w M:ℕ) (a:ℕ→ℕ) :
    cubicWord w M a=∑ z ∈ good (slots a M),(2:ℕ)^(w*depth z):=by
  simp only [cubicWord,slots_power,pow_one]
  rw [cube]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [wt,depth,mul_add,pow_add]
lemma band_digit (w M e i:ℕ) (hw:0 < w) (hi:i < M) :
    slice (w*i) w (2^(w*e)*grid w M)=if e ≤ i then 1 else 0:=by
  by_cases h:e ≤ i
  · have hh:=slice_grid w M (i-e) 1 hw (by omega) (Nat.one_lt_two_pow hw.ne')
    rw [one_mul] at hh
    rw [if_pos h,show w*i=w*e+w*(i-e) by rw [← mul_add,Nat.add_sub_of_le h],
      ← zero_add (2^(w*e)*_),slice_low _ _ _ _ _ (by positivity)]
    exact hh
  · rw [if_neg h,mul_comm (2^(w*e)),shift_band]
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
lemma cumulative {β:Type} (s:Finset β) (f:β→ℕ) (w M:ℕ)
    (hw:0 < w) (ht:s.card < 2^w) :
    ∀ i < M,slice (w*i) w ((∑ z ∈ s,2^(w*f z))*grid w M) =
      (s.filter fun z => f z ≤ i).card:=by
  classical
  induction s using Finset.induction_on with
  | empty => intro i _; simp [slice]
  | @insert b s hb ih =>
    rw [Finset.card_insert_of_notMem hb] at ht
    specialize ih (by omega)
    intro i hi
    rw [Finset.sum_insert hb,add_mul,slice_add]
    · rw [band_digit _ _ _ _ hw hi,ih _ hi,Finset.card_filter,Finset.card_filter,
        Finset.sum_insert hb]
    · intro j hj
      rw [band_digit _ _ _ _ hw (hj.trans_lt hi),ih _ (hj.trans_lt hi)]
      have h:=Finset.card_filter_le s (fun z => f z ≤ j)
      split<;>omega
lemma packed_count (w M i:ℕ) (a:ℕ→ℕ) (hw:0 < w) (hi:i < M)
    (ht:(∑ j ∈ range M,a j)^3 < 2^w) :
    slice (w*i) w (cubicWord w M a*grid w M) =
      ((good (slots a M)).filter fun z => depth z ≤ i).card:=by
  rw [cubicWord_eq]
  refine cumulative _ _ _ _ hw ?_ i hi
  refine lt_of_le_of_lt (Finset.card_filter_le _ _) ?_
  rw [triples,Finset.card_product,Finset.card_product,slots,Finset.card_sigma]
  simp only [Finset.card_range]
  rwa [← mul_assoc,← sq,← pow_succ]
def inc (c:ℕ→ℕ) (i:ℕ):=c (i+1) - c i
def Major (R:ℝ) (M:ℕ) (c:ℕ→ℕ) :=
  c 0=0∧∀ j ≤ M,∀ p:ℕ,(p:ℝ) < R^j→p.primeCounting ≤ c j
lemma crossing (c:ℕ→ℕ) (m M:ℕ) (h0:c 0 < m) (h:m ≤ c M) :
    ∃ i < M,c i < m∧m ≤ c (i+1):=by
  induction M with
  | zero => omega
  | succ M ih =>
    by_cases he:c M < m
    · exact ⟨M,by omega,he,h⟩
    obtain ⟨i,hi,hc⟩:=ih (by omega)
    exact ⟨i,by omega,hc⟩
lemma pi_strict {p q:ℕ} (hq:q.Prime) (h:p < q):p.primeCounting < q.primeCounting:=by
  rw [← Nat.primesLE_card_eq_primeCounting,← Nat.primesLE_card_eq_primeCounting]
  apply Finset.card_lt_card
  refine ⟨Nat.primesLE_mono h.le,fun e => ?_⟩
  exact h.not_ge (Nat.mem_primesLE.mp (e (Nat.mem_primesLE.mpr ⟨le_rfl,hq⟩))).1
lemma place (n M:ℕ) (c:ℕ→ℕ) (R:ℝ) (hM:Major R M c) (hn:(n:ℝ) < R^M) :
    ∃ f:ℕ→Index,(∀ p ∈ n.primesLE,f p ∈ slots (inc c) M∧R^(f p).1 ≤ p) ∧
      Set.InjOn f ↑n.primesLE:=by
  have ex (p:ℕ) (hp:p ∈ n.primesLE) :
      ∃ z ∈ slots (inc c) M,R^z.1 ≤ (p:ℝ)∧p.primeCounting=c z.1+z.2+1:=by
    obtain ⟨h1,h2⟩:=Nat.mem_primesLE.mp hp
    have h3:=pi_strict h2 h2.pos
    have ht:(p:ℝ) < R^M:=lt_of_le_of_lt (by exact_mod_cast h1) hn
    obtain ⟨i,hi,h4,h5⟩:=crossing c p.primeCounting M
      (by rw [hM.1]; omega) (hM.2 M le_rfl p ht)
    refine ⟨⟨i,p.primeCounting-c i-1⟩,Finset.mem_sigma.mpr
      ⟨Finset.mem_range.mpr hi,Finset.mem_range.mpr ?_⟩,?_,?_⟩
    · dsimp only [inc]
      omega
    · exact le_of_not_gt (fun e => h4.not_ge (hM.2 i hi.le p e))
    · dsimp only
      omega
  choose! f hf hg using ex
  refine ⟨f,fun p h => ⟨hf p h,(hg p h).1⟩,?_⟩
  intro p hp q hq e
  have he:=(hg p hp).2
  rw [e,← (hg q hq).2] at he
  rcases lt_trichotomy p q with h|h|h
  · exact False.elim ((pi_strict (Nat.mem_primesLE.mp hq).2 h).ne he)
  · exact h
  · exact False.elim ((pi_strict (Nat.mem_primesLE.mp hp).2 h).ne he.symm)
lemma slots_cover (n M k:ℕ) (c:ℕ→ℕ) (R:ℝ) (hR:1 < R)
    (hM:Major R M c) (hk:k < M) (hn:(n:ℝ) < R^(k+1)) :
    6*Q 30 n ≤ ((good (slots (inc c) M)).filter fun z => depth z ≤ k).card:=by
  obtain ⟨f,hm,hf⟩:=place n M c R hM (hn.trans_le (pow_le_pow_right₀ hR.le hk))
  refine (tri_count n).trans <| Finset.card_le_card_of_injOn
    (fun z => (f z.1,f z.2.1,f z.2.2)) ?_ ?_
  · rintro ⟨p,q,r⟩ h
    change (p,q,r) ∈ triSet n at h
    rw [triSet,Finset.mem_filter,triples,Finset.mem_product] at h
    dsimp only [val3] at h
    rw [Finset.mem_product] at h
    obtain ⟨⟨hp,hq,hr⟩,ht,hpq,hpr,hqr⟩:=h
    obtain ⟨mp,ap⟩:=hm p hp
    obtain ⟨mq,aq⟩:=hm q hq
    obtain ⟨mr,ar⟩:=hm r hr
    change (f p,f q,f r) ∈ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨mp,Finset.mem_product.mpr ⟨mq,mr⟩⟩,fun e => hpq (hf hp hq e),
      fun e => hpr (hf hp hr e),fun e => hqr (hf hq hr e)⟩,?_⟩
    change (f p).1+(f q).1+(f r).1 ≤ k
    apply Nat.le_of_lt_succ
    apply (pow_lt_pow_iff_right₀ hR).mp
    refine lt_of_le_of_lt ?_ hn
    rw [pow_add,pow_add,mul_assoc]
    have h0:=zero_lt_one.trans hR
    exact (mul_le_mul ap (mul_le_mul aq ar (by positivity) (by positivity))
      (by positivity) (by positivity)).trans (by exact_mod_cast ht)
  · rintro ⟨a,b,c⟩ h ⟨p,q,r⟩ h' e
    change (a,b,c) ∈ triSet n at h
    change (p,q,r) ∈ triSet n at h'
    rw [triSet,Finset.mem_filter,triples,Finset.mem_product] at h h'
    dsimp only at h h'
    rw [Finset.mem_product] at h h'
    simp only [Prod.mk.injEq] at e ⊢
    exact ⟨hf h.1.1 h'.1.1 e.1,hf h.1.2.1 h'.1.2.1 e.2.1,hf h.1.2.2 h'.1.2.2 e.2.2⟩
end TripleBound
def scale:ℕ:=10^10
def up (h:ℕ):ℕ→ℕ
  | 0 => scale
  | j+1 => (up h j*1001^h+(1000^h-1))/1000^h
def dn (h:ℕ):ℕ→ℕ
  | 0 => scale
  | j+1 => (dn h j*1001^h)/1000^h
noncomputable def ratio (h:ℕ):ℝ:=((1001:ℝ)/1000)^h
lemma scale_pos:0 < scale:=by decide
lemma ratio_gt (h:ℕ) (hh:0 < h):1 < ratio h :=
  one_lt_pow₀ (by norm_num) hh.ne'
lemma up_ceil (num den:ℕ) (hd:0 < den) :
    num ≤ (num+(den-1))/den*den:=by
  have hm:=Nat.mod_lt (num+(den-1)) hd
  have he:=Nat.div_add_mod' (num+(den-1)) den
  omega
lemma up_bound (h j:ℕ):ratio h^j*scale ≤ (up h j:ℝ):=by
  induction j with
  | zero => simp [up]
  | succ j ih =>
    have h1:(up h j:ℝ)*(1001:ℝ)^h ≤ ↑(up h (j+1))*(1000:ℝ)^h:=by
      exact_mod_cast up_ceil (up h j*1001^h) (1000^h) (by positivity)
    rw [show ratio h=(1001:ℝ)^h/1000^h by rw [ratio,div_pow]] at ih
    rw [pow_succ,mul_right_comm,show ratio h=(1001:ℝ)^h/1000^h by rw [ratio,div_pow],
      ← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right ih (by positivity)).trans h1
lemma dn_bound (h j:ℕ):(dn h j:ℝ) ≤ ratio h^j*scale:=by
  induction j with
  | zero => simp [dn]
  | succ j ih =>
    have h1:↑(dn h (j+1))*(1000:ℝ)^h ≤ (dn h j:ℝ)*(1001:ℝ)^h:=by
      exact_mod_cast Nat.div_mul_le_self (dn h j*1001^h) (1000^h)
    rw [show ratio h=(1001:ℝ)^h/1000^h by rw [ratio,div_pow]] at ih
    rw [pow_succ,mul_right_comm,show ratio h=(1001:ℝ)^h/1000^h by rw [ratio,div_pow],
      ← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact h1.trans (mul_le_mul_of_nonneg_right ih (by positivity))
lemma log_ratio (h j:ℕ) :
    (h:ℝ)*j/1001 ≤ Real.log (ratio h^j):=by
  have he:=log_lower 1000 1001 (by norm_num) (by norm_num)
  rw [ratio,Real.log_pow,Real.log_pow,Real.log_div (by norm_num) (by norm_num)]
  have hh:0 ≤ (h:ℝ)*j:=by positivity
  linarith [mul_le_mul_of_nonneg_left he hh]
def upperN (h j:ℕ):=max (2^25) ((up h j+(scale-1))/scale)
def farCount (h j:ℕ):=(1108*1001*upperN h j)/(1000*h*j-1201200)+1
def cap (tab:ℕ→ℕ) (h j:ℕ):=if h*j ≤ 17337 then tab (h*j) else farCount h j
lemma upperN_bound (h j:ℕ):ratio h^j ≤ (upperN h j:ℝ):=by
  apply le_of_mul_le_mul_right _ (show 0 < (scale:ℝ) by exact_mod_cast scale_pos)
  refine le_trans (up_bound h j) ?_
  exact_mod_cast (up_ceil (up h j) scale scale_pos).trans
    (Nat.mul_le_mul_right scale (show _ ≤ upperN h j from le_max_right _ _))
lemma farCount_bound (h j p:ℕ) (hj:17337 < h*j)
    (hp:(p:ℝ) < ratio h^j):p.primeCounting ≤ farCount h j:=by
  let t:=upperN h j
  have ht:2^25 ≤ t:=le_max_left _ _
  have ht':ratio h^j ≤ (t:ℝ):=upperN_bound h j
  have he:p ≤ t:=by exact_mod_cast (hp.trans_le ht').le
  have hg:=(log_ratio h j).trans <| Real.log_le_log
    (show 0 < ratio h^j by unfold ratio; positivity) ht'
  have hd:1201200 < 1000*h*j:=by nlinarith
  have hd':(0:ℝ) < 1000*(h:ℝ)*j-1201200 :=
    sub_pos.mpr (by exact_mod_cast hd)
  have hr:=pi_bound t ht
  have hb:0 < Real.log (t:ℝ) - 1.2:=by linarith
  have hc:(t.primeCounting:ℝ)*(1000*h*j-1201200) ≤ 1108*1001*t:=by
    have hv:=(le_div_iff₀ hb).mp hr
    have hu:=mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) t.primeCounting)
    linarith
  have hc':t.primeCounting*(1000*h*j-1201200) ≤ 1108*1001*t:=by
    exact_mod_cast (show (t.primeCounting:ℝ)*↑(1000*h*j-1201200:ℕ) ≤ 1108*1001*t by
      rw [Nat.cast_sub hd.le]; push_cast; exact hc)
  have hπ:p.primeCounting ≤ t.primeCounting:=by
    rw [← Nat.primesLE_card_eq_primeCounting,← Nat.primesLE_card_eq_primeCounting]
    exact Finset.card_le_card (Nat.primesLE_mono he)
  exact hπ.trans <| Nat.le_succ_of_le ((Nat.le_div_iff_mul_le (by omega)).mpr hc')
def Sampled (tab:ℕ→ℕ):=tab 0=0 ∧
  ∀ i ≤ 17337,(up 1 i / scale).primeCounting ≤ tab i
lemma cap_major (tab:ℕ→ℕ) (ht:Sampled tab) (h M:ℕ) :
    Major (ratio h) M (cap tab h):=by
  refine ⟨by simp [cap,ht.1],?_⟩
  intro j _ p hp
  rw [cap]
  split
  · rename_i hj
    have e:ratio 1^(h*j)=ratio h^j:=by rw [ratio,ratio,pow_one,pow_mul]
    have hh:=up_bound 1 (h*j)
    rw [e] at hh
    have hv:p ≤ up 1 (h*j)/scale:=by
      apply (Nat.le_div_iff_mul_le scale_pos).mpr
      have he:=mul_le_mul_of_nonneg_right hp.le (Nat.cast_nonneg (α:=ℝ) scale)
      exact_mod_cast he.trans hh
    refine le_trans ?_ (ht.2 _ hj)
    rw [← Nat.primesLE_card_eq_primeCounting,← Nat.primesLE_card_eq_primeCounting]
    exact Finset.card_le_card (Nat.primesLE_mono hv)
  · exact farCount_bound h j p (by omega) hp
def fetchDigit (t w i:Nat):Nat :=
  let w0:=128*w
  (((t>>>(i/128*w0))%(1<<<w0))>>>((i%128)*w))%(1<<<w)
lemma fetch_digit (t w i:ℕ):fetchDigit t w i=slice (w*i) w t:=by
  have h:i%128*w+w ≤ 128*w:=by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (Nat.mod_lt _ (by decide))
  simp only [fetchDigit,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,one_mul]
  change slice (i%128*w) w ((t/2^(i/128*(128*w)))%2^(128*w))=_
  rw [slice_mod h,slice,Nat.div_div_eq_div_mul,← pow_add,← mul_assoc,
    ← add_mul,Nat.div_add_mod' i 128,mul_comm i w,slice]
def wordPart (w t:Nat) (a:Nat→Nat) (z:Nat):Nat :=
  (List.range 128).foldl (fun acc i => acc+(a (128*z+i)<<<(w*(t*i)))) 0
def fastWord (w t K:Nat) (a:Nat→Nat):Nat :=
  (List.range K).foldl (fun acc z => acc+(wordPart w t a z<<<(w*(t*(128*z))))) 0
def fastCubic (w K:Nat) (a:Nat→Nat):Nat :=
  let A:=fastWord w 1 K a
  let D:=fastWord w 2 K a
  let E:=fastWord w 3 K a
  A^3+2*E - 3*D*A
lemma sum_fold (n:ℕ) (f:ℕ→ℕ) :
    (List.range n).foldl (fun acc i => acc+f i) 0=∑ i ∈ range n,f i:=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,Finset.sum_range_succ]
lemma fastWord_eq (w t K:ℕ) (a:ℕ→ℕ) :
    fastWord w t K a=powerWord w t (128*K) a:=by
  rw [fastWord,sum_fold K (fun z => wordPart w t a z<<<(w*(t*(128*z)))),powerWord]
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ,Nat.mul_succ 128,Finset.sum_range_add,ih]
    rw [add_right_inj,wordPart,sum_fold 128 (fun i => a (128*K+i)<<<(w*(t*i))),Nat.shiftLeft_eq,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Nat.shiftLeft_eq,one_mul,mul_assoc,← pow_add]
    rw [show w*(t*i)+w*(t*(128*K))=w*(t*(128*K+i)) by ring]
lemma fastCubic_eq (w K:ℕ) (a:ℕ→ℕ) :
    fastCubic w K a=cubicWord w (128*K) a:=by
  simp only [fastCubic,cubicWord,fastWord_eq]
def score (tab:ℕ→ℕ) (h w K start:Nat):Bool :=
  let M:=128*K
  let a:=inc (fun j => Nat.casesOn ((j+2)-1) 0 (cap tab h))
  let W:=fastCubic w K a*grid w M
  decide ((fastWord w 0 K a)^3 < (1<<<w)) &&
    (List.range (K-start/128)).all (fun z =>
    let b:=start/128+z
    let row:=(W>>>(b*(128*w)))%(1<<<(128*w))
    (List.range 128).all (fun i =>
      let j:=b*128+i
      decide (scale*X*((row>>>(i*w))%(1<<<w)) ≤ 6*C*dn h j)))
lemma interval_cover (R:ℝ) (hR:1 < R) (n:ℕ) (a b:ℕ)
    (hl:R^a ≤ n) (hu:(n:ℝ) < R^b) :
    ∃ k,a ≤ k∧k < b∧R^k ≤ n∧(n:ℝ) < R^(k+1):=by
  induction b with
  | zero =>
    have hm:R^a < R^0:=lt_of_le_of_lt hl hu
    exact False.elim (Nat.not_lt_zero _ ((pow_lt_pow_iff_right₀ hR).mp hm))
  | succ b ih =>
    by_cases h:(n:ℝ) < R^b
    · obtain ⟨k,hk,hk',hx⟩:=ih h
      exact ⟨k,hk,by omega,hx⟩
    have he:=(pow_lt_pow_iff_right₀ hR).mp (lt_of_le_of_lt hl hu)
    exact ⟨b,by omega,by omega,le_of_not_gt h,hu⟩
lemma score_sound (tab:ℕ→ℕ) (ht:Sampled tab) (h w K start n:ℕ)
    (hh:0 < h) (hw:0 < w) (hs:score tab h w K start=true)
    (hl:ratio h^start ≤ (n:ℝ)) (hu:(n:ℝ) < ratio h^(128*K)) :
    Q 30 n*X ≤ C*n:=by
  let M:=128*K
  let a:=inc (cap tab h)
  obtain ⟨k,ha,hb,hlo,hhi⟩:=interval_cover _ (ratio_gt h hh) n start M hl hu
  have hj:=slots_cover n M k _ _ (ratio_gt h hh) (cap_major tab ht h M) hb hhi
  have ht0:(fun j => Nat.casesOn ((j+2)-1) 0 (cap tab h))=cap tab h:=by
    funext j
    rw [show j+2-1=j+1 by omega]
  have ht1:fastWord w 0 K a=∑ j ∈ range M,a j:=by
    simp [fastWord_eq,powerWord,M]
  simp only [score,ht0,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hs
  have hv:(∑ j ∈ range M,a j)^3 < 2^w:=by
    rw [← ht1,← one_mul (2^w),← Nat.shiftLeft_eq]
    exact hs.1
  have he:=hs.2 (k/128-start/128) (List.mem_range.mpr (by unfold M at hb; omega))
    (k%128) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [Nat.add_sub_of_le (Nat.div_le_div_right ha),Nat.div_add_mod' k 128] at he
  change scale*X*fetchDigit (fastCubic w K a*grid w M) w k ≤ 6*C*dn h k at he
  rw [fastCubic_eq,fetch_digit,packed_count w M k a hw hb hv] at he
  have hp:dn h k ≤ n*scale:=by
    exact_mod_cast (dn_bound h k).trans (mul_le_mul_of_nonneg_right hlo
      (Nat.cast_nonneg (α:=ℝ) scale))
  have h1:=Nat.mul_le_mul_left (scale*X) hj
  have h2:=Nat.mul_le_mul_left (6*C) hp
  have h3:(6*scale)*(Q 30 n*X) ≤ (6*scale)*(C*n):=by
    calc
      _=scale*X*(6*Q 30 n):=by ring
      _ ≤ _:=h1
      _ ≤ _:=he
      _ ≤ _:=h2
      _=_:=by ring
  exact Nat.le_of_mul_le_mul_left h3 (Nat.mul_pos (by decide) scale_pos)
def strike (b n q:ℕ):ℕ :=
  if q < 2 then 0 else
  if b ≤ q*q then fromQ q n (q*q-b) else forbid b n q
def block (b n:ℕ):List ℕ→ℕ
  | [] => 0
  | q::qs => if b+n ≤ q*q then 0 else strike b n q|||block b n qs
def free (b n:ℕ) (qs:List ℕ):ℕ:=((1<<<n)-1)^^^block b n qs
lemma survive (b n j:ℕ) (qs:List ℕ) (hj:j < n) (hp:(b+j).Prime) :
    (free b n qs).testBit j=true:=by
  have hh:(block b n qs).testBit j=false:=by
    induction qs with
    | nil => simp [block]
    | cons q qs ih =>
      rw [block]
      split
      · simp
      rw [Nat.testBit_or,ih,Bool.or_false,strike]
      split
      · simp
      rename_i h
      have hq:0 < q:=by omega
      have he:q*q ≤ b+j→q ∣ b+j→False:=by
        intro hk hd
        have e:=(Nat.dvd_prime hp).mp hd |>.resolve_left (by omega)
        nlinarith
      apply Bool.eq_false_iff.mpr
      rw [ne_eq]
      split
      · rename_i hu
        have hm:q ∣ b+(q*q-b):=by rw [Nat.add_sub_of_le hu]; exact dvd_mul_right _ _
        rw [fromQ_bit _ _ _ _ hq hj,at_first _ _ _ _ hm]
        exact fun hi => he (by omega) hi.2
      · rw [forbid_bit _ _ _ _ hq hj]
        exact he (by omega)
  simp [free,Nat.testBit_xor,hh,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hj]
def primeColumn (lo hi:ℕ) (qs:List ℕ) (x:ℕ) :=
  let n:=hi-lo
  let a:=free (lo+1) n qs
  rr a (kPref ((n/32+1)*32) a) (x-lo)
lemma primeColumn_bound (lo hi x:ℕ) (qs:List ℕ)
    (hl:lo ≤ x) (hu:x ≤ hi) (hc:hi ≤ 2^25) :
    x.primeCounting ≤ lo.primeCounting+primeColumn lo hi qs x:=by
  let n:=hi-lo
  let a:=free (lo+1) n qs
  let k:=(n/32+1)*32
  have hk:32 ∣ k:=dvd_mul_left _ _
  have hk':k < 2^32:=by unfold k n; omega
  have hk'':x-lo < k:=by unfold k n; omega
  rw [← Nat.primesLE_card_eq_primeCounting,← Nat.primesLE_card_eq_primeCounting,add_comm]
  apply Nat.sub_le_iff_le_add.mp
  rw [← Finset.card_sdiff_of_subset (Nat.primesLE_mono hl)]
  change _ ≤ rr a (kPref k a) (x-lo)
  rw [rr_eq a k _ hk hk' hk'',pop]
  simp only [zero_add]
  rw [← Finset.card_filter]
  have step (p:ℕ) (hp:p ∈ x.primesLE \ lo.primesLE):lo < p∧p ≤ x∧p.Prime:=by
    obtain ⟨hp,hq⟩:=Finset.mem_sdiff.mp hp
    obtain ⟨h1,h2⟩:=Nat.mem_primesLE.mp hp
    exact ⟨lt_of_not_ge fun t => hq (Nat.mem_primesLE.mpr ⟨t,h2⟩),h1,h2⟩
  refine Finset.card_le_card_of_injOn (fun p => p-(lo+1)) ?_ ?_
  · intro p hp
    obtain ⟨h1,h2,h3⟩:=step p hp
    change p-(lo+1) ∈ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩
    apply survive _ _ _ _ (by unfold n; omega)
    rwa [Nat.add_sub_of_le h1]
  · intro p hp q hq e
    have h1:=(step p hp).1
    have h2:=(step q hq).1
    change p-(lo+1)=q-(lo+1) at e
    omega
def fine (i:ℕ):=up 1 i / scale
def pTest (tab:ℕ→ℕ) (qs:List ℕ) (a b:ℕ):Bool :=
  let lo:=fine a
  let hi:=fine b
  decide (hi ≤ 2^25) &&
  (List.range (b-a)).all (fun j =>
    let i:=a+j+1
    let x:=fine i
    decide (lo ≤ x) && decide (x ≤ hi) &&
    decide (tab a+primeColumn lo hi qs x ≤ tab i))
def Checked (tab:ℕ→ℕ) (b:ℕ):=∀ i ≤ b,(fine i).primeCounting ≤ tab i
lemma check_step (tab:ℕ→ℕ) (qs:List ℕ) (a b:ℕ)
    (ha:Checked tab a) (ht:pTest tab qs a b=true):Checked tab b:=by
  intro i hi
  by_cases h:i ≤ a
  · exact ha i h
  simp only [pTest,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ht
  have hx:=ht.2 (i-a-1) (List.mem_range.mpr (by omega))
  rw [show a+(i-a-1)+1=i by omega] at hx
  exact (primeColumn_bound _ _ _ _ hx.1.1 hx.1.2 ht.1).trans
    ((Nat.add_le_add_right (ha a le_rfl) _).trans hx.2)
def sieveTab:List Nat:=([
  0,
  0x400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001,
  0x1000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002,
  0x1400005000014000050000140000500001400005000014000050000140000500001400005000014000050000140000500001400005000014000050000140000500001400005000014000050000140000500001400005000014000050000140000500001400005000014000050000140000500001400005000014000050000140000500001400005000014000050000140000500001400005000014000050000140000500001400005000014000050000140000500001400005000014000050000140000500001400005000014000050000140000500001400005000014000050000140000500001400005000014000050000140000500001400005000014000050000140000500001400005000014000050000140000500001400005000014000050000140000500001400005000014000050000140000500001400005000014000050000140000500001400005000014000050000140000500001400005000014000050000140000500001400005000014000050000140000500001400005000014000050000140000500001400005000014000050000140000500001400005000014000050000140000500001400005000014000050000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004,
  0x2000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800005000014000050000140000500001400005,
  0x2c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008,
  0x44000110000440001100004400011000044000110000440001100004400011000044000110000440001100004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000340000d0000340000d0000340000d0000340000d0000340000d0000340000d0000340000d0000340000d0000340000d0000340000d0000340000d0000340000d0000340000d0000340000d0000340000d0000340000d0000340000d0000340000d0000340000d0000340000d0000340000d0000340000d0000340000d0000340000d0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b,
  0x64000190000640001900006400019000064000190000640001900006400019000064000190000640001900006400019000064000190000640001900006400019000064000190000640001900006400019000064000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001800006000018000060000180000600001700005c0001700005c0001700005c0001700005c0001700005c0001700005c0001700005c0001700005c0001700005c0001700005c0001700005c0001700005c0001700005c0001700005c0001700005c0001700005c0001700005c0001700005c0001700005c0001700005c0001700005c0001700005c0001700005c0001700005c0001700005c0001700005c0001700005c0001700005c0001700005c0001700005c0001700005c0001700005c0001700005c0001700005c000170000580001600005800016000058000160000580001600005800016000058000160000580001600005800016000058000160000580001600005800016000058000160000580001600005800016000058000160000580001600005800016000058000160000580001600005800016000058000160000580001600005800016000058000160000580001600005400015000054000150000540001500005400015000054000150000540001500005400015000054000150000540001500005400015000054000150000540001500005400015000054000150000540001500005400015000054000150000540001500005400015000054000150000540001500005400015000054000150000540001500005400015000054000150000540001500005400015000054000150000540001500005400015000054000150000540001500005400015000054000150000540001500005400015000054000150000540001500005400014000050000140000500001400005000014000050000140000500001400005000014000050000140000500001400005000014000050000140000500001400005000014000050000140000500001300004c0001300004c0001300004c0001300004c0001300004c0001300004c0001300004c0001300004c0001300004c0001300004c0001300004c0001300004c0001300004c0001300004c0001300004c0001300004c0001300004c0001300004c0001300004c0001300004c0001300004c0001300004c0001300004c0001300004c0001300004c0001300004c0001300004c0001300004c0001300004c0001200004800012000048000120000480001200004800012000048000120000480001200004800012000048000120000480001200004800012000048000120000480001200004800012000048000120000480001200004800012000048000120000480001200004800012000048000120000480001200004800012000048000120000480001200004800012000048000120000480001200004800012000048000120000480001200004800012000048000120000480001200004800012000048000120000480001200004800012000048000120000480001200004800012000048000120000480001200004800012000048000120000480001200004800012000048000110000440001100004400011000044000110000440001100004400011000044000110000440001100004400011,
  0x98000260000980002600009800026000098000260000980002600009800026000098000260000980002600009800026000098000260000980002600009800025000094000250000940002500009400025000094000250000940002500009400025000094000250000940002500009400025000094000250000940002500009400025000094000250000940002500009400025000094000250000940002500009400025000094000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400009000024000090000240000900002400008c0002300008c0002300008c0002300008c0002300008c0002300008c0002300008c000220000880002200008800022000088000220000880002200008800022000088000220000880002200008800022000088000220000880002200008800022000088000220000880002200008800022000088000220000880002200008800022000088000220000880002200008800022000088000220000880002200008800022000088000220000880002200008800022000088000220000880002200008800022000088000220000880002200008800022000088000220000880002200008800021000084000210000840002100008400021000084000210000840002100008400021000084000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000740001d0000740001d0000740001d0000740001d0000740001d0000740001d0000740001d0000740001d0000740001d0000740001d0000740001d0000740001d0000740001d0000740001d0000740001d0000740001d0000740001d0000740001d0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c00006c0001b00006c0001b00006c0001b00006c0001b00006c0001b00006c0001b00006c0001b00006c0001b00006c0001b00006c0001b00006c0001b00006c0001b00006c0001b00006c0001b00006c0001b00006c0001b00006c0001b00006c0001b00006c0001b0000680001a0000680001a0000680001a0000680001a0000680001a0000680001a0000680001a0000680001a0000680001a0000680001a0000640001900006400019000064000190000640001900006400019,
  0xec0003b0000ec0003b0000ec0003a0000e80003a0000e80003a0000e80003a0000e80003a0000e80003a0000e80003a0000e80003a0000e80003a0000e80003a0000e80003a0000e8000390000e4000390000e4000390000e4000390000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000370000dc000370000dc000370000dc000370000dc000370000dc000370000dc000370000dc000370000dc000370000dc000370000dc000370000dc000370000d8000360000d8000360000d8000360000d8000360000d8000360000d8000360000d8000360000d8000360000d8000360000d8000360000d8000360000d8000350000d4000350000d4000350000d4000350000d4000350000d4000350000d4000350000d4000350000d4000350000d4000350000d4000350000d4000350000d4000350000d4000350000d4000350000d4000350000d4000350000d4000350000d4000350000d4000350000d4000350000d0000340000d0000340000d0000340000d0000340000cc000330000cc000330000cc000330000cc000330000cc000330000cc000330000cc000330000cc000330000cc000330000cc000330000cc000330000cc000330000cc000330000c8000320000c8000320000c8000320000c8000320000c8000320000c8000320000c8000320000c8000320000c8000310000c4000310000c4000310000c4000310000c4000310000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000bc0002f0000bc0002f0000bc0002f0000bc0002f0000bc0002f0000bc0002f0000bc0002f0000bc0002f0000bc0002f0000bc0002f0000bc0002f0000bc0002f0000bc0002f0000bc0002f0000bc0002f0000bc0002f0000bc0002f0000bc0002f0000bc0002f0000bc0002f0000bc0002f0000bc0002f0000bc0002f0000bc0002f0000bc0002f0000bc0002f0000bc0002f0000bc0002e0000b80002e0000b80002e0000b80002e0000b80002e0000b80002e0000b80002e0000b80002e0000b80002e0000b80002e0000b80002e0000b80002e0000b80002e0000b80002e0000b80002e0000b80002e0000b80002e0000b80002e0000b80002e0000b80002e0000b80002e0000b80002e0000b80002e0000b80002e0000b80002e0000b80002e0000b80002e0000b80002e0000b80002e0000b80002e0000b40002d0000b40002d0000b40002d0000b40002d0000b40002d0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000b00002c0000ac0002b0000ac0002b0000ac0002b0000ac0002b0000ac0002b0000ac0002a0000a80002a0000a80002a0000a80002a0000a80002a0000a80002a0000a80002a0000a80002a0000a80002a0000a80002a0000a80002a0000a80002a0000a80002a0000a80002a0000a80002a0000a80002a0000a80002a0000a80002a0000a80002a0000a80002a0000a80002a0000a80002a0000a80002a0000a80002a0000a80002a0000a80002a0000a80002a0000a4000290000a4000290000a4000290000a4000290000a4000290000a4000290000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a0000280000a00002800009c0002700009c0002700009c0002700009c0002700009c0002700009c0002700009c0002700009c0002700009c0002700009c0002700009c0002700009c0002700009c0002700009c0002700009c0002700009c0002700009c0002700009c00026,
  0x1680005a0001680005900016400059000164000580001600005800016000058000160000580001600005800015c0005700015c0005700015c0005700015c0005700015c0005700015c0005700015c0005700015c0005700015c0005600015800056000158000560001580005600015800056000158000560001580005600015800055000154000550001540005500015400055000154000550001500005400015000054000150000540001500005400015000054000150000540001500005400014c0005300014c0005300014800052000148000520001480005200014800052000148000520001480005200014800052000148000520001480005200014800052000148000520001480005200014400051000144000510001440005000014000050000140000500001400005000014000050000140000500001400005000014000050000140000500001400005000014000050000140000500001400004f00013c0004f00013c0004f00013c0004f00013c0004f00013c0004f00013c0004f00013c0004f00013c0004f00013c0004f00013c0004e0001380004e0001380004e0001380004e0001380004e0001380004d0001340004d0001340004d0001340004d0001340004d0001340004d0001340004d0001340004d0001340004d0001340004d0001340004c0001300004c0001300004c0001300004c0001300004c0001300004c0001300004c0001300004c00012c0004b00012c0004b00012c0004b00012c0004b00012c0004b00012c0004a0001280004a0001280004a0001280004a0001280004a0001280004a0001280004a0001280004a000128000490001240004900012400049000124000490001240004900012400049000124000490001240004900012400048000120000480001200004800012000048000120000480001200004800012000048000120000480001200004800012000048000120000480001200004700011c0004700011c0004700011c0004700011c0004700011c0004700011c0004700011c0004700011c0004700011800046000118000460001180004600011800046000118000460001180004600011400045000114000450001140004400011000044000110000440001100004400011000044000110000440001100004400011000044000110000440001100004400011000044000110000440001100004400011000044000110000440001100004300010c0004300010c0004300010c0004300010c0004300010c0004300010c0004300010c0004300010c00043000108000420001080004200010800042000108000420001080004200010800042000108000420001080004200010800042000108000420001080004200010800042000108000420001080004200010800042000108000420001080004200010800042000108000420001080004200010800042000108000420001040004100010400041000104000410001040004100010400041000104000410001000004000010000040000100000400001000003f0000fc0003f0000fc0003f0000fc0003f0000fc0003f0000fc0003f0000fc0003f0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f40003d0000f40003d0000f40003d0000f40003d0000f40003d0000f40003d0000f40003d0000f40003d0000f40003d0000f40003d0000f40003d0000f40003d0000f40003d0000f40003d0000f40003d0000f40003d0000f40003d0000f40003c0000f00003c0000f00003c0000f00003c0000ec0003b0000ec0003b0000ec0003b0000ec0003b0000ec0003b,
  0x2240008900022000088000220000880002200008700021c0008700021c0008700021c0008700021c0008700021c0008700021800086000218000860002180008500021400085000214000850002140008500021400084000210000840002100008400021000084000210000840002100008300020c0008300020c0008300020c00082000208000820002080008200020800082000208000810002040008100020400081000204000810002040008000020000080000200000800002000008000020000080000200000800001fc0007f0001fc0007f0001fc0007f0001fc0007f0001fc0007f0001fc0007f0001fc0007f0001f80007e0001f80007e0001f80007e0001f80007e0001f80007e0001f80007e0001f40007d0001f40007d0001f40007d0001f40007d0001f40007d0001f40007d0001f40007d0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001ec0007b0001ec0007b0001ec0007b0001ec0007b0001ec0007a0001e80007a0001e80007a0001e4000790001e4000790001e4000790001e4000790001e4000790001e4000790001e4000790001e4000790001e4000790001e0000780001e0000780001dc000770001dc000770001dc000770001dc000770001dc000760001d8000760001d8000760001d8000760001d8000760001d4000750001d4000750001d4000750001d0000740001d0000730001cc000730001cc000730001cc000730001cc000730001cc000730001cc000730001cc000730001cc000720001c8000720001c8000720001c8000720001c8000720001c8000720001c8000720001c8000720001c8000720001c8000720001c4000710001c4000700001c0000700001c0000700001c0000700001bc0006f0001bc0006f0001bc0006f0001bc0006f0001bc0006f0001b80006e0001b80006e0001b80006e0001b80006e0001b80006e0001b40006d0001b40006c0001b00006c0001b00006c0001b00006c0001b00006c0001b00006b0001ac0006b0001ac0006b0001ac0006b0001ac0006b0001ac0006a0001a80006a0001a80006a0001a80006a0001a80006a0001a80006a0001a80006a0001a80006a0001a80006a0001a4000690001a4000690001a4000690001a4000690001a4000690001a4000680001a00006800019c0006700019c0006700019c0006700019c0006700019c0006700019c00066000198000660001980006600019800066000198000660001980006600019400065000194000650001940006500019400065000194000650001940006500019400065000194000650001940006500019000064000190000640001900006400019000064000190000640001900006300018c0006300018c0006300018c0006300018c0006300018c0006300018c0006300018c0006300018c0006300018c0006300018c0006300018c0006300018c0006300018c0006300018c0006300018c0006300018c0006300018c000620001880006200018800061000184000610001840006100018400061000184000610001840006100018400061000184000610001840006100018400061000184000610001840006100018000060000180000600001800006000018000060000180000600001800006000017c0005f00017c0005f00017c0005f00017c0005f0001780005e0001780005e0001780005e0001780005e0001780005e0001780005e0001780005e0001780005e0001740005d0001740005d0001740005d0001740005d0001700005c0001700005c0001700005c0001700005c0001700005c0001700005c0001700005c0001700005c0001700005b00016c0005b00016c0005b00016c0005b00016c0005b00016c0005b00016c0005b00016c0005b00016c0005b00016c0005b00016c0005b00016c0005b00016c0005b0001680005a0001680005a0001680005a,
  0x348000d1000340000d0000340000d0000340000cf00033c000cf000338000ce000334000cd000334000cd000334000cd000334000cd000334000cd000334000cd000334000cd000330000cc000330000cc000330000cc000330000cc00032c000cb00032c000cb00032c000cb00032c000cb00032c000ca000328000ca000328000ca000324000c9000320000c8000320000c8000320000c700031c000c700031c000c7000318000c6000318000c5000314000c5000314000c5000314000c5000314000c5000314000c4000310000c4000310000c4000310000c400030c000c300030c000c300030c000c2000308000c2000308000c2000304000c1000304000c1000304000c1000304000c1000300000c0000300000c0000300000c0000300000bf0002fc000bf0002fc000bf0002fc000bf0002fc000bf0002f8000be0002f4000bd0002f4000bd0002f4000bd0002f4000bd0002f4000bd0002f4000bd0002f4000bd0002f4000bd0002f4000bd0002f4000bc0002f0000bc0002f0000bc0002ec000bb0002ec000bb0002ec000bb0002e8000ba0002e8000ba0002e8000ba0002e8000b90002e4000b90002e4000b90002e0000b80002e0000b80002e0000b80002dc000b70002dc000b60002d8000b50002d4000b50002d4000b40002d0000b40002d0000b40002d0000b40002d0000b40002d0000b40002d0000b40002d0000b40002d0000b40002cc000b30002cc000b30002cc000b20002c8000b10002c4000b10002c4000b10002c4000b10002c4000b10002c4000b00002bc000af0002bc000af0002bc000af0002bc000af0002bc000af0002b8000ae0002b8000ae0002b8000ae0002b4000ad0002b0000ac0002b0000ac0002b0000ac0002b0000ac0002b0000ab0002ac000aa0002a8000aa0002a8000aa0002a8000a90002a4000a90002a4000a80002a0000a80002a0000a80002a0000a80002a0000a80002a0000a80002a0000a700029c000a700029c000a700029c000a6000298000a6000298000a6000298000a6000298000a5000294000a5000294000a5000294000a5000290000a4000290000a4000290000a400028c000a300028c000a3000288000a2000288000a2000288000a2000288000a2000288000a2000288000a2000288000a2000284000a1000284000a1000284000a1000284000a0000280000a0000280000a00002800009f00027c0009f00027c0009e0002780009e0002780009e0002780009e0002780009e0002740009d0002740009d0002740009d0002740009d0002740009d0002740009c0002700009c0002700009c0002700009c0002700009c00026c0009b00026c0009b0002680009a0002680009a0002680009a0002680009a0002680009a0002680009a0002680009a0002680009a0002680009a0002680009a0002680009a0002640009900026400099000264000980002600009700025c0009700025c0009700025800096000258000960002580009600025800096000258000960002580009600025800096000258000960002540009500025400095000250000940002500009300024c0009300024c0009200024800092000248000920002480009200024800092000248000920002480009200024800092000248000920002440009100024400091000244000910002440009100024400091000244000910002400009000023c0008f00023c0008f00023c0008e0002380008e0002340008d0002340008d0002340008d0002340008d0002340008d0002340008d0002300008c00022c0008b00022c0008b00022c0008b00022c0008b00022c0008b00022c0008b00022c0008b00022c0008a0002280008a0002280008a0002280008a0002280008a0002280008a0002280008a0002240008900022400089000224000890002240008900022400089000224000890002240008900022400089,
  0x51400144000510001440005100014400050c0014200050800141000504001400004fc0013f0004fc0013f0004fc0013f0004fc0013f0004f80013d0004f40013d0004f40013d0004f00013c0004f00013c0004f00013b0004e80013a0004e4001380004e0001380004e0001380004e0001370004dc001370004d8001360004d8001360004d8001350004d4001350004d4001350004d4001340004d0001340004d0001340004cc001320004c8001320004c8001320004c4001310004c4001300004c0001300004c00012f0004bc0012e0004b40012d0004b00012c0004b00012b0004ac0012b0004ac0012a0004a80012a0004a4001290004a4001290004a4001290004a4001290004a4001290004a4001290004a00012700049c0012700049c0012700049c0012700049c0012600049400125000494001250004940012500049400125000494001240004900012400048c0012300048c0012300048800122000488001220004880012200048400121000484001210004840012000047c0011f0004780011e0004740011d0004700011c0004700011b00046c0011b00046c0011b00046c0011b0004680011a0004680011a0004680011a0004680011a00046800119000464001190004640011900046000118000460001180004600011800045c0011700045c0011700045c00117000458001160004580011600045800116000454001140004500011400044c0011300044c00112000448001120004480011200044800112000448001120004480011100044400111000444001100004400011000043c0010f00043c0010f0004380010e0004380010e0004340010d0004340010d0004340010d0004300010b00042c0010b00042c0010b00042c0010b0004280010a0004280010a0004280010a000424001080004200010800041c0010700041c0010700041c0010700041c0010700041c0010700041c0010700041c001070004180010500041400104000410001040004100010300040c0010300040c0010300040c0010300040c0010300040c0010300040c0010200040800102000408001020004080010100040400101000404001000003fc000ff0003fc000ff0003f8000fe0003f4000fd0003f0000fc0003f0000fb0003ec000fb0003e8000fa0003e8000fa0003e8000fa0003e8000fa0003e8000f90003e4000f80003e0000f80003e0000f80003dc000f70003dc000f60003d8000f60003d8000f60003d4000f50003d4000f50003d0000f40003cc000f30003cc000f30003c8000f20003c8000f20003c8000f20003c8000f20003c4000f10003c4000f10003c4000f00003c0000f00003c0000f00003c0000f00003c0000ef0003bc000ef0003bc000ef0003bc000ef0003bc000ee0003b8000ee0003b8000ed0003b4000ed0003b0000eb0003ac000eb0003a8000e90003a4000e90003a4000e90003a4000e90003a0000e80003a0000e80003a0000e80003a0000e800039c000e700039c000e7000398000e6000394000e5000394000e4000390000e4000390000e400038c000e300038c000e3000388000e2000388000e1000384000e0000380000df00037c000df00037c000df00037c000df00037c000df00037c000de000378000de000378000de000378000de000374000dd000374000dd000374000dd000374000dd000374000dd000374000dd000374000dc000370000dc000370000dc000370000db00036c000db00036c000db000368000da000368000da000364000d9000364000d9000364000d9000364000d9000364000d9000364000d9000364000d9000364000d9000364000d9000364000d9000364000d9000364000d9000364000d8000360000d8000360000d800035c000d6000358000d6000358000d6000358000d6000358000d6000354000d5000354000d4000350000d300034c000d3000348000d2000348000d2,
  0x7dc001f60007d8001f50007d0001f40007d0001f30007cc001f30007c8001f10007c4001f10007c0001ef0007b8001ee0007b4001eb0007ac001eb0007a8001ea0007a4001e90007a4001e80007a0001e700079c001e700079c001e700079c001e7000794001e500078c001e2000788001e2000784001e1000784001e1000780001e0000780001e0000780001e000077c001df000778001de000778001de000778001dc000770001dc000770001dc000768001da000768001d9000760001d8000760001d800075c001d6000758001d6000754001d4000750001d3000748001d2000744001d1000740001cf000738001ce000738001ce000738001ce000738001ce000738001cd000734001cd000730001cb000728001c9000724001c9000724001c9000724001c9000720001c800071c001c6000718001c6000714001c5000710001c4000710001c300070c001c2000708001c1000704001c1000700001bf0006f8001be0006f8001be0006f8001be0006f8001be0006f4001bd0006f4001bd0006f4001bd0006ec001bb0006ec001ba0006e8001ba0006e8001ba0006e8001ba0006e4001b90006e0001b70006dc001b70006dc001b60006d8001b50006d4001b50006d4001b40006d0001b40006cc001b20006c8001b20006c8001b10006c4001b00006c0001af0006bc001af0006bc001ad0006b4001ad0006b4001ad0006b4001ad0006b4001ad0006b4001ac0006ac001ab0006a8001aa0006a4001a80006a0001a80006a0001a800069c001a700069c001a7000698001a6000698001a5000694001a5000690001a400068c001a3000688001a2000688001a2000684001a1000680001a0000680001a0000680001a00006800019f0006780019e0006740019d0006740019c0006700019b0006680019a0006680019a0006680019900066400199000664001990006640019800065c0019600065800195000650001940006500019400064c0019300064c00193000648001920006480019200064800191000644001900006400018f00063c0018f00063c0018e0006340018d0006340018d0006300018c0006280018a00062400189000624001880006200018700061c00185000614001840006100018300060c0018200060800182000604001810006000017f0005fc0017f0005f80017e0005f80017e0005f80017e0005f40017d0005f40017d0005f00017c0005ec0017b0005ec0017a0005e80017a0005e80017a0005e8001790005e0001780005e0001780005dc001770005dc001770005dc001770005dc001770005dc001760005d8001750005d0001740005cc001730005c8001720005c8001710005c4001710005c4001700005c0001700005c0001700005c0001700005bc0016f0005bc0016f0005bc0016f0005bc0016f0005bc0016f0005bc0016e0005b40016d0005b40016c0005b00016c0005ac0016b0005ac0016b0005ac0016a0005a8001690005a4001680005a0001680005a0001680005a00016700059c00166000598001660005940016500059400165000594001640005900016300058c00162000588001610005800016000057c0015f00057c0015e0005780015e0005780015e0005740015d0005740015c0005700015b00056c0015a00056400159000564001580005600015800056000158000560001580005600015800055c00156000558001560005580015600055400155000550001540005500015300054c0015200054800152000548001510005440014f00053c0014f00053c0014f00053c0014f00053c0014e0005380014e0005340014d0005300014b00052c0014b00052c0014b00052c0014b0005280014a0005280014a000524001490005200014800051c0014700051c0014700051c0014700051c0014700051c0014700051c001460005180014600051800146000518001460005180014500051400145,
  0xc3c0030f000c380030d000c340030d000c340030d000c300030c000c2c0030b000c2800309000c2400309000c2000307000c1c00307000c1400305000c0c00302000c04002ff000bf8002fd000bf4002fc000bec002fa000be4002f8000be0002f7000bd8002f5000bd4002f5000bd4002f5000bd0002f3000bc4002f1000bc4002f1000bc0002ef000bbc002ee000bb4002ec000bac002eb000ba8002ea000ba4002e7000b94002e4000b8c002e3000b8c002e2000b88002e2000b88002e2000b84002e1000b80002df000b78002dd000b70002dc000b70002dc000b70002db000b68002d8000b60002d7000b58002d5000b54002d5000b50002d2000b44002d1000b44002d1000b40002ce000b34002cc000b30002cc000b28002c9000b20002c7000b18002c5000b14002c4000b10002c4000b10002c4000b0c002c2000b08002c2000b04002c0000b00002c0000afc002be000af4002bd000af4002bc000aec002ba000ae8002b9000ae4002b9000ae4002b9000adc002b6000ad4002b5000ad4002b4000ad0002b3000acc002b2000ac8002b1000ac0002af000abc002af000ab8002ad000ab4002ad000ab4002ad000ab4002ac000aac002aa000aa0002a8000aa0002a7000a98002a5000a94002a5000a90002a4000a8c002a3000a88002a2000a88002a1000a80002a0000a780029d000a700029b000a6c0029a000a6800299000a6000297000a5c00296000a5400295000a5000293000a4400291000a4000290000a3c0028f000a380028e000a380028d000a340028c000a2c0028b000a280028a000a280028a000a280028a000a2400289000a2400288000a1c00287000a1c00285000a1000283000a0400281000a0400281000a0400280000a000027f0009fc0027f0009fc0027e0009f40027b0009ec0027b0009ec0027a0009e80027a0009e4002790009e0002780009dc002770009d8002750009d0002730009c8002700009c0002700009c00026f0009bc0026f0009bc0026e0009b40026c0009b00026b0009ac0026b0009ac0026a0009a4002690009a40026700099c0026700099c00267000998002650009900026300098800262000988002610009840026000097c0025f00097c0025f0009780025d0009700025b00096c0025a0009680025a000968002580009600025800095c0025700095c0025600095400255000954002550009500025400094c00253000948002520009440025100093c0024f00093c0024e0009380024e0009380024e0009380024e0009340024d0009300024b00092c0024a000924002490009200024700091800246000914002440009100024300090800242000900002400008fc0023f0008f80023e0008f80023e0008f80023e0008f40023d0008f40023d0008f00023b0008e80023a0008e8002390008e4002380008d8002360008d8002360008d4002350008d4002340008cc002320008c8002320008c4002300008c0002300008c00022f0008bc0022d0008b40022d0008b40022d0008b40022c0008ac0022a0008a4002290008a0002260008980022600089400225000894002250008940022500089000224000890002240008900022300088800222000888002200008800021f0008740021d0008700021b00086c0021b00086c0021a0008680021a000864002180008600021800085c0021700085c00215000850002140008500021400084c0021300084c0021100084400211000844002110008400020f0008380020e0008380020e0008340020d0008340020b00082c0020a0008280020a0008280020a000828002090008200020800081c0020700081800206000818002050008140020400080c002030008080020200080800202000804001ff0007fc001ff0007f8001fe0007f8001fe0007f8001fd0007f0001fc0007ec001fb0007e8001fa0007e4001f80007e0001f70007dc001f7,
  0x1334004cd001334004cc00132c004cb001324004c8001318004c6001314004c4001308004c2001304004bf0012f8004bc0012ec004ba0012e0004b80012d8004b50012cc004b30012c8004b00012bc004ad0012b4004ac0012ac004a90012a4004a800129c004a6001290004a2001284004a00012800049f00127c0049f00127c0049d00126c0049b001268004990012600049700125800494001248004920012440048e0012300048b00122800488001220004870012180048600121400482001208004800011fc0047f0011f80047c0011ec0047b0011e80047a0011e0004770011d8004750011cc004720011c4004700011bc0046d0011b40046b0011a80046a0011a40046800119c0046700119c0046500119400462001188004610011840045e0011700045c0011700045a0011640045800116000456001154004540011500045400114c004520011480045000113c0044e0011300044b0011240044900111c004470011180044500111400444001108004410010fc0043f0010f40043c0010ec004390010e0004360010d4004350010d0004330010c4004300010bc0042f0010b40042d0010b00042b0010a80042a0010a400427001098004250010900042300108c0042300108c004220010840042000107c0041e0010700041b00106c0041b00106800419001060004160010580041500105400414001050004130010480041100103c0040e0010340040b00102c0040b0010280040700101c004050010100040400100c0040300100800400000ffc003ff000ff8003fe000ff8003fc000fec003fa000fe4003f7000fd8003f5000fd0003f3000fcc003f2000fc8003f2000fc0003ef000fbc003ee000fb8003ee000fb4003ed000fac003eb000fa4003e8000f9c003e7000f94003e5000f94003e2000f84003e0000f7c003df000f78003dd000f70003db000f6c003db000f68003d9000f64003d9000f60003d6000f58003d5000f54003d3000f48003d2000f40003cf000f38003cd000f2c003cb000f2c003c9000f20003c8000f1c003c7000f18003c5000f10003c2000f04003c0000efc003be000ef0003ba000ee8003b8000edc003b6000ed8003b5000ecc003b1000ec4003b1000ebc003ae000eb8003ad000eb4003ad000eac003ab000eac003aa000ea8003aa000ea4003a9000ea0003a7000e9c003a5000e94003a4000e88003a2000e84003a1000e80003a0000e80003a0000e7c0039d000e700039b000e6c00399000e5c00397000e5800395000e5000394000e5000393000e4800392000e4800390000e3c0038f000e380038d000e340038d000e300038c000e2c0038a000e2800389000e2000388000e1c00386000e1400384000e0c00382000e0400380000df80037c000df00037a000de80037a000de800379000de000377000dd800376000dd400375000dcc00372000dc400371000dc000370000db40036c000db00036c000dac0036a000da400368000d9c00367000d9400365000d9400365000d8c00363000d8800362000d840035f000d7c0035d000d700035b000d6c00359000d6000358000d6000357000d5c00356000d5800355000d5000354000d5000353000d4800350000d3c0034e000d300034c000d300034b000d280034a000d280034a000d2800349000d2000348000d1800346000d1800344000d1000344000d1000343000d0800342000d0800342000d0400340000cfc0033e000cf40033b000ce80033a000ce400338000cdc00336000cd400334000cd000332000cc800331000cc00032f000cb80032d000cb00032b000cac0032b000ca800329000ca000327000c9800324000c9000324000c9000323000c8c00322000c8800321000c8000320000c780031e000c740031c000c700031b000c6c00319000c6400318000c5c00316000c5800315000c4c00312000c4800311000c4400311000c3c0030f,
  0x1e2400788001e1400783001e040077f001dfc0077d001dec0077a001de000778001dd800774001dcc00771001db80076c001db00076b001da000766001d9400764001d8c00762001d840075f001d700075b001d6800757001d5c00757001d5000753001d440074f001d2c00749001d2000748001d1800745001d0c00742001d040073f001cf40073a001ce000737001cdc00736001cd000731001cc00072d001cb000728001c9c00727001c9800723001c880071e001c700071b001c6800718001c5800714001c4c00712001c4400710001c380070c001c2800709001c1c00706001c0c00701001c00006fe001bf0006fa001be0006f4001bcc006f1001bc0006ef001bb0006eb001ba8006e9001b98006e5001b8c006e1001b7c006dd001b74006dc001b68006da001b64006d8001b54006d4001b48006d2001b3c006ce001b30006ca001b20006c6001b18006c4001b08006bf001af4006bb001ae0006b7001ad8006b5001acc006b2001ab8006ae001ab4006ac001aac006a7001a94006a3001a8c006a2001a80006a0001a740069c001a6400697001a5400694001a4c00692001a440068e001a340068c001a2c0068b001a2400688001a1c00686001a1400684001a0c006800019fc0067f0019f80067e0019ec0067a0019e0006780019d8006740019c8006720019c4006700019c00066e0019b0006690019a000665001990006630019840066100197c0065e0019740065a00196400658001958006540019440064e0019340064c00192c0064a001920006470019180064400190c00643001908006400018fc0063e0018f40063a0018e4006380018d8006350018cc006320018c4006310018bc0062d0018b00062a0018a40062900189c0062600189400622001888006220018800061e0018700061a0018640061800185400614001850006130018480061000183c0060e00182c0060a0018200060600181400604001804005ff0017f4005fc0017f0005fb0017e8005f90017dc005f60017d0005f30017c8005f10017bc005ef0017b4005ec0017a8005ea0017a4005e7001790005e4001784005e000177c005dd001770005db001760005d7001754005d4001744005cf00173c005cd001730005cb001724005c7001718005c400170c005c3001704005c00016fc005be0016f4005bb0016e4005b70016d4005b40016d0005b20016c4005b10016c4005ae0016b0005ac0016ac005a8001698005a6001690005a400168c005a00016800059f0016780059d0016700059a00166000596001650005930016440059000163c0058e0016340058d001628005880016180058500160c00581001604005810016000057f0015f40057c0015e8005780015e0005770015dc005760015d4005740015cc005710015c0005700015b80056e0015b40056c0015ac0056a00159c005660015940056400158800561001580005600015780055d0015700055c0015680055a001560005560015540055400154c005520015400054e0015340054d0015300054b00152c0054a001520005460015140054400150c005410015040053f0014f80053c0014e8005390014e4005380014e0005370014d4005340014cc005320014c40052f0014bc0052f0014b40052b0014a80052900149c005250014900052300148c005230014880052000147c0051f0014780051d00146c0051a0014600051800145800516001450005120014480051000143c0050e0014300050a0014280050900142000508001420005060014180050500140c00502001404005000013f4004fd0013f0004fa0013e8004f90013e0004f80013dc004f60013d8004f40013c8004f10013c0004ee0013b4004ed0013a8004e900139c004e6001394004e5001390004e300138c004e100137c004de001374004da001368004da001360004d5001354004d4001344004d1001344004cf00133c004cf,
  0x2f8000bdb002f5c00bd2002f3800bcc002f2400bc7002f1000bc3002f0800bbd002ef000bb9002edc00bb4002ec400bb0002eb800bad002ea800ba6002e9000ba3002e8000ba0002e7800b9a002e5c00b94002e4400b8f002e3400b8a002e1c00b83002e0000b7d002dec00b79002de000b72002db400b6a002d9c00b66002d9000b61002d8000b5e002d6c00b59002d5800b53002d4000b4e002d2c00b48002d1800b42002d0400b3e002ce800b38002cd000b32002cc800b2f002cb000b29002c9c00b23002c8000b1e002c6c00b1a002c5c00b15002c4800b10002c3400b0a002c2000b05002c0800afe002bf000afa002be800af7002bcc00af1002bbc00aed002ba400ae8002b9000ae3002b7c00add002b7000ad8002b5800ad2002b4000acf002b3000aca002b2400ac5002b0c00ac0002af800abc002ae400ab7002ad400ab2002ac400ab0002ab400aaa002aa400aa6002a9400aa4002a8800a9f002a7400a9a002a6400a96002a4c00a90002a3c00a8d002a3000a8b002a2400a86002a1000a82002a0000a7e0029e400a750029cc00a700029b400a6a00299c00a6700298c00a6000297400a5c00295c00a5500294c00a4f00293400a4d00292400a4700290c00a410028f800a3a0028d800a350028d000a320028c400a2f0028b800a2c0028ac00a2700289400a2200288000a1f00287400a1a00285c00a1600285000a1200283c00a0b00281800a0400280800a000027f8009fc0027ec009f70027d8009f40027cc009ef0027b8009ea002798009e400278c009df002770009dc002764009d6002754009d3002744009cf002730009cb002724009c6002710009c4002708009bc0026ec009b90026e4009b70026d4009b20026bc009ac0026a4009a6002688009a10026780099c00266c009990026600099600264c009900026380098b00262400987002610009820026040097f0025f40097b0025e0009740025c4009700025b40096800259800966002590009620025740095d00256c0095700255c00955002550009520025400094d00252c00947002514009430025080093f0024fc0093b0024e0009360024d0009320024c00092d0024a8009280024a0009260024940092300247c0091d0024680091900245c0091600245000913002444009100024340090b002424009060024180090400240c009000023f8008fb0023e0008f50023d0008f30023c4008ef0023b4008ec0023a4008e8002394008e100237c008de002370008da00235c008d4002344008cf002334008ca002328008c8002314008c3002304008bf0022f8008bb0022e4008b70022d0008b20022c4008b10022c4008ae0022b0008aa00229c008a6002290008a20022780089b002258008940022480088f00223c0088e0022300088a00222000886002210008810022000087e0021f00087a0021e4008790021d8008740021c8008710021b80086d0021b00086a0021a8008660021940086400218c008620021880085f0021740085c002168008580021580085400214800852002144008500021380084d0021300084a00211c00845002110008420020fc0083d0020ec0083a0020dc008360020d0008320020c00082e0020b00082a00209800824002088008210020800081c0020680081900205c00815002044008110020400080e00202c0080900201c0080400200800800001ffc007fd001fec007fa001fe0007f7001fd8007f3001fc8007f0001fb8007ed001fac007ea001fa0007e6001f8c007e2001f80007e0001f78007db001f60007d7001f54007d2001f44007cd001f30007ca001f20007c5001f10007c2001f08007c1001efc007be001eec007b9001edc007b7001ed4007b3001ec4007b0001ec0007ad001ea4007a8001e98007a4001e8c007a1001e780079d001e6c00798001e6000797001e5000793001e4800792001e400078e001e340078c,
  0x4af4012ba004adc012b3004abc012ab004a98012a2004a7401299004a5801292004a400128b004a1c012810049f80127a0049d8012720049b80126a00499c01263004978012580049540125200493c01249004918012440049000123b0048d8012320048b80122a0048940122200486c012180048480120d00482c01209004810012040047f0011fa0047d0011f00047ac011e7004784011db004760011d5004750011cd00472c011c700470c011bd0046e4011b60046cc011af0046a8011aa004694011a200467c0119c004660011960046440118d004624011850046040117c0045e4011740045b401169004598011620045800115c00454c0114e004528011460045080113e0044dc011340044c80112d0044a00112400447801119004454011120044380110a004420011030043ec010fa0043d0010f10043b8010e9004398010e4004380010da004354010cf004330010c9004310010c20042f4010ba0042d8010af0042b0010a8004290010a40042800109c004260010930042400108c00422c01087004218010830041fc0107a0041d4010710041c00106b00419c010640041840105c00415c0105300413c0104c004120010440041080103f0040e8010380040d0010300040b00102700409801020004070010170040480101000402c0100900401801001003ff400ffa003fd800ff3003fb400fe8003f9000fe0003f7000fdb003f6800fd5003f5000fd1003f3000fc8003f1400fc1003eec00fb9003edc00fb4003ec800fad003ea400fa8003e9000fa0003e7400f9b003e6400f96003e4800f8f003e2400f84003df800f7c003de400f76003dc000f6c003da800f68003d8c00f60003d7400f5b003d6000f53003d4000f4c003d1c00f43003d0000f3c003cdc00f33003cbc00f2b003ca000f24003c7c00f1c003c5c00f15003c4c00f10003c3000f09003c1400f02003c0000efc003be400ef5003bd000eed003ba400ee6003b8c00edf003b6c00ed8003b5000ed3003b4400ed1003b3000eca003b1000ec1003af800ebb003adc00eb5003ac000ead003aa800ea7003a9800ea1003a7400e98003a5400e94003a4400e8e003a3000e88003a1000e820039f800e7b0039dc00e730039c000e6c0039a400e6600398000e5e00396c00e5800395400e4f00393000e4800391400e430038f400e3c0038e800e370038d400e330038bc00e2c0038a400e2600388800e1e00386800e1800385c00e1100382c00e0700380c00e000037f000dfb0037dc00df40037b800dea0037a800de800379000de000377800ddb00375c00dd300373c00dcb00372000dc400370c00dbf0036ec00db80036dc00db20036c400dae0036a800da400368400d9e00366c00d9800365000d9000363000d8700361400d810035f800d7a0035dc00d750035c400d6c0035a800d6600358c00d6300358000d5e00357000d5900355c00d5300354000d4d00352800d4700351000d410034f400d3a0034e400d390034d000d330034b800d2d0034a000d2300348400d1c00346000d1600344800d0f00343000d0a00341c00d0400340800cfd0033e800cf70033cc00cf20033b800ceb00339c00ce600339000ce100337800cda00336000cd500334c00cd100333c00ccb00332000cc500330c00cbf0032f400cb90032cc00cb10032bc00cad0032ac00ca900329800ca400328000c9d00326c00c9900325c00c9500324800c9000323400c8a00321c00c8400320c00c810031f800c7b0031d800c740031c400c6d0031b000c6900319400c6200317c00c5b00316800c5700315400c5100314000c4e00312800c4800311400c430030fc00c3d0030e800c370030d000c2f0030ac00c2700308c00c1e00307000c1a00306000c1400304000c0f00303400c0b00301c00c0500301000c01002ffc00bfd002fec00bf7002fd000bf1002fbc00bed002fa000be5002f8c00be2,
  0x76e001db20076ac01da100766801d9500763801d8800760801d7a0075d401d6e0075a001d6000756801d5500753401d4700750001d3b0074cc01d2f00749c01d2000746001d1000742801d030073f001cf60073b001ce900738401cdf00735801ccf00731401cc10072e801cb20072b401ca500727801c9700723c01c8800720c01c7d0071d801c710071a801c6300716c01c5400714001c4800710801c400070ec01c340070b001c2100707401c1800704001c0a00701401bfe006fe401bf4006fa801be5006f7401bd8006f3c01bc7006f0001bbb006ed001bb0006ea801ba2006e6801b90006e2801b82006df801b78006dbc01b67006d8401b5c006d5c01b50006d2801b42006cf001b36006cbc01b27006c8001b1a006c5001b0e006c1801b00006bf001af9006bd801aed006b9c01ae1006b7001ad5006b3801acb006b1401abf006ae401ab2006aac01aa5006a8401a9a006a4801a8f006a3001a86006a0401a7b0069d801a700069a001a6300696401a5400694001a4900690001a380068c801a2e00689c01a1f00686801a1300683401a07006804019fa0067d4019f00067a4019e3006774019d5006748019d0006728019c40066fc019b90066d0019ac0066a40199f00666001990006628019840065f8019790065d40196e0065940195f00656c0195400653c01949006518019400064e0019350064bc0192b00649c01922006470019170064480190c006424019050063f4018f70063bc018e7006384018da00634c018cb006310018c00062f0018b70062c8018ac006298018a00062700189600624c0188c0062180187f0061ec018780061c40186f0061a00186100616c0185400613c0184b00611c018430060f0018340060b40182700608c0181d006060018130060400180a00601c01801005ff4017f5005fc4017eb005f94017de005f60017d4005f40017cc005f18017c2005ef0017b8005ec0017ab005e98017a2005e7c0179b005e540178f005e1c01783005dfc01778005dc00176b005da001760005d6c01754005d3401746005cf80173d005ce801734005cb80172a005c9001722005c6c01714005c3c0170d005c10016fe005be8016f2005bb8016ea005b90016dd005b60016d1005b30016c6005b0c016bf005aec016b4005ac0016aa005a900169e005a5c01693005a3401685005a040167a0059d00166f0059a401665005974016570059440164e00592401644005900016380058d4016310058ac016260058740161900584c0160d005814016020057f8015fb0057dc015f00057b4015e600578c015df005764015d3005738015ca00571c015c10056f4015b90056d0015ac005698015a20056680159400563c0158d005624015840056000157b0055dc015700055ac0156600558c0155e00555c015510055340154a005510015400054f0015380054c80152d00549801522005478015180054480150e005428015040053fc014fb0053d4014ef0053b0014eb005394014e1005370014d8005348014cf005328014c6005300014bc0052d4014b10052b0014a700528c0149d00526001491005224014860052000147c0051e0014720051b40146a00519801460005174014570051500144f00513001448005118014400050e8014380050d00142f0050a8014250050840141d0050580141000502801408005008013fe004fe4013f4004fbc013eb004f94013e2004f74013d8004f4c013ce004f24013c5004f00013bb004ed4013b2004eac013a7004e940139f004e6801393004e400138c004e2001383004df801378004dd40136f004db001368004d900135f004d7001358004d5401352004d2c01347004d0c0133e004cec01333004cbc0132b004c9801320004c7001318004c500130f004c2401306004c0c012fd004be0012f4004bc4012f0004bb4012e8004b88012df004b6c012d5004b40012cb004b20012c3,
  0xbcf402f3200bc9002f1800bc4402f0500bbdc02eea00bb7802ed500bb3402ec200bacc02ea600ba7802e9300ba1c02e7d00b9d802e6f00b98c02e5900b93402e4400b8e402e2c00b88002e1900b82802e0100b7dc02dec00b78802dd700b73402dc100b6d802dad00b69002d9700b62c02d8400b5e402d6f00b58c02d5800b52402d4100b4e002d2e00b49002d1900b44002d0700b3ec02cf000b39002cda00b32c02cc400b2f002cb000b28c02c9700b23c02c8600b1ec02c6b00b17c02c5400b12802c4200b0e402c3000b09002c1900b03402c0000afd402bef00af9802bdc00af4002bca00aef402bb300aea402ba100ae5c02b8d00ae1802b7a00adc002b6400ad5c02b4c00ad1802b3c00acc402b2700ac6802b1100ac1c02b0200abdc02aec00ab9402ad900ab4802ac700aad402aad00aa8802a9b00aa3c02a8700a9ec02a7400a9ac02a6000a94c02a4c00a91002a3b00a8c002a2700a87402a1500a82802a0400a7ec029f200a7b0029dc00a734029c200a6ec029b500a6a4029a400a66c0298e00a6100297b00a5cc0296500a5740295400a5240294100a4e00292e00a4a00291900a4440290b00a3f0028f100a3b4028e100a374028d500a330028bf00a2e8028af00a2900289a00a2440288600a1f80287100a1980285d00a15c0284d00a10c0283b00a0c00282600a0700281100a02002800009fe8027f5009fb8027e4009f68027d2009f1c027bd009ec4027a9009e8402796009e2802780009de80276f009da802762009d640274e009d140273b009cc40272c009c8c0271a009c4002703009be8026f3009ba8026e1009b5c026ce009b08026b9009ad0026ac009a8802697009a400268c009a0c0267c0099cc0266c0099940265d0099480264a00990c026370098b0026210098600260f009818025fe0097c8025e8009780025d5009730025c30096f4025b40096b4025a500966c02590009624025810095e8025740095a80256100955c0254e00951c0253d0094d80252e0094900251a009438025080093fc024f70093b4024e3009368024d500933c024c60092f4024b30092bc024a600927802492009234024870091f8024760091b80246500916c02456009138024430090f4024330090b0024260090700241500902802403008fe4023f0008fa0023de008f54023c9008f0c023bb008ec0023a9008e8c02399008e3c02385008dfc02378008dc002366008d7402357008d4802349008cfc02339008cc402328008c7802318008c4002306008bf0022ef008ba4022e2008b50022cf008b0c022bc008ad8022ad008a900229d008a6002291008a24022800089e00226f0089940225e00895c0224f008928022410088e8022330088a80222400886802212008818021fd0087d4021f000879c021de008750021cb008710021bd0086d0021a90086940219b008640021880086100217c0085dc021710085ac0216700858c021590085440214b008500021360084b00212400847c0211600843802107008400020f90083c8020ea008394020df008358020ce008310020bb0082c4020ac00829c020a100826402093008220020810081e4020740081b80206500816c0205500813402048008108020390080d00202c0080840201a0080500200b00801001ffc007fd801fef007fa801fe4007f6c01fd7007f2c01fc5007ef401fb7007ebc01fa8007e9001f9e007e5801f8f007e1c01f7d007de001f71007da801f60007d6c01f51007d2001f41007cec01f32007cb001f22007c7801f16007c4001f09007c0801ef6007bc401eea007b8001eda007b3801ec9007b0401ebd007ad801eac007a9001e9f007a5c01e91007a1801e820079ec01e720079b001e6600797401e5600793c01e4700790801e3e0078d801e2c0078a001e2200786801e1200783801e0800780401df90077d001ded00779c01de100776c01dd100772801dc0,
  0x12cd804b21012c4404b06012bc804adc012b3804abb012a9804a98012a2404a7401298804a5201291004a3601289804a19012814049f401278c049cf0126fc049af0126800498c0125dc0496301254c049400124a00491a012434048fd01239c048d5012304048b301227c0488a0121ec048670121740484c0120e40482701204c04807011fcc047e2011f38047c0011ec80479f011e4004780011db804760011d480473c011cc004720011c3804700011bc4046e2011b2c046b8011aa00469b011a24046790119a80465f0119340463e0118b40461b011828045fd0117c0045dd011730045bb0116a80459d01162c045790115b0045560115100453701149c04518011434044fb0113a4044d901132c044b901129c04497011210044790111b80445f01113c0443d0110b80441d01103c043fe010fb0043d9010f2c043ba010ea80439a010e2c04379010db00435c010d340433b010cbc0431e010c4c04301010bc8042df010b38042c1010ac40429f010a40042810109c00426601095c0424a0108e40422a010854042090107dc041ec010778041cc0106e4041a701064c041870105dc04165010560041470104e00412a0104700410a0103f8040ee010370040d0010308040b10102800409001020c040700101780404f0101040403801009c0401b0100440400700ffe003fe500ff6403fc700fed803fa500fe4c03f8500fdd803f6100fd5403f4200fcd003f2500fc5803f0700fbfc03ef000fb8c03ed700fb2403eba00fa9803e9300fa0c03e7200f98803e5200f91c03e3900f8c803e2300f85803e0700f7e803dec00f77003dcd00f6f003dae00f69003d9500f61c03d7b00f5ac03d5c00f52c03d3b00f4c403d2000f43c03d0000f3d803cea00f37003cca00f2f403cb000f27803c8f00f1fc03c7000f18403c5500f11803c3700f0a403c1e00f04c03c0500efe403bee00ef8003bd400ef2003bb900eeb403b9c00ee3803b7e00edac03b6200ed5003b4900ecf003b3100ec8403b1100ec1403af900ebbc03ae400eb5803aca00eae403aad00ea7803a9000ea0803a7500e9a403a5b00e93c03a4000e8b403a1f00e85003a0b00e7f4039f200e78c039d300e71c039bb00e6b8039a200e6480398300e5d80396c00e5740395200e5000393100e48c0391800e424038ff00e3c8038e600e368038cd00e300038b600e29c0389b00e23c0388400e1bc0386100e1600384a00e0f00383300e0940381b00e0500380500dfcc037e500df5c037ca00def8037b200de8c0379800de340377e00ddbc0376300dd640374e00dcfc0373200dca00371c00dc340370000dbc8036e400db64036cd00db08036b300da900369400da1c0367700d9b40365e00d94c0364700d8ec0363100d88c0361400d81c035fc00d7b8035df00d74c035c100d6cc035a700d6640358d00d6080357700d5a80356400d5540354800d4f40352d00d4800351400d420034fe00d3c8034e700d364034cf00d2f8034b400d2980349a00d2240348000d1d80346900d17c0345100d1180343a00d0b40342400d0640340d00d008033f300cfa0033dd00cf50033ca00cef8033b500ce980339c00ce500338800cde40336e00cd780335200cd200333900ccb80332500cc5c0330900cbec032ef00cb8c032d700cb30032c100cad0032a900ca740328d00ca100327e00c9c40326800c9680324d00c9040323500c8a80321e00c84c0320a00c7fc031f000c794031da00c73c031c400c6dc031aa00c6680318c00c6000317700c5b00316100c5440314500c4e00312c00c4840311700c4300310300c3e4030ed00c380030d500c324030c000c2d4030ab00c2880309400c2280307e00c1cc0306700c15c0304d00c1080303600c0b40302300c0600300a00c00402ff400bfa402fe100bf5802fce00bf0c02fb700beb402fa000be4c02f8a00bdfc02f7400bda802f6100bd4c02f48,
  0x1e024077ed01df34077af01de480777901dd640773c01dc900770e01dbe0076db01daf8076a101da140766501d91c0762b01d844075f501d76c075bb01d6740758401d5940754601d4b40751801d3e4074da01d30c074a901d2280746c01d14c0743b01d0740740401cf94073c901ce9c0739501cddc0736101cd000732801cc34072ee01cb64072be01ca7c0728601c9b40725101c8d00721701c7f4071e501c740071b701c6880718401c5a00714a01c4bc0711801c3e4070e101c314070ab01c24c0707601c16c0704101c0a00701001bfc406fd701bf0c06faa01be3806f7501bd6006f4101bc8806f0b01bbb006ed301bae406ea101ba1806e6f01b95c06e3b01b86406e0101b7a406dd201b6ec06d9c01b61406d6a01b52c06d2c01b44406cfe01b39406ccd01b2d406c9c01b21406c6701b14406c3201b06806c0301afac06bcd01aed006b9701adf406b6101ad1806b2a01ac4406af401ab7806ac101aaa006a8e01a9d806a5a01a91406a2f01a854069fc01a778069c101a6ac0699101a5e40696001a50c0692d01a4640690301a3a4068ce01a2e0068a401a22c0687201a1580684101a0980681301a000067e7019f34067b3019e6406780019dac06754019ce00671e019c14066e8019b3c066b8019a6c066840199900664f0198e806626019834065f7019770065c00196a8065910195ec06563019530065380194740650b0193c8064dc01930c064b10192640647b01919c064500190e80642601903c063f4018f88063c4018ec00639c018e2406373018d6806342018cb406318018c08062eb018b50062ba018a800628a0189c80625e01891406228018848061fa018798061d401870c061a90186600618101859c06157018508061270184580610201838c060cc0182c40609c01821806077018178060480180cc0601e01800405fea017f4805fba017e8c05f8c017dd405f62017d2405f39017c9405f0c017bcc05edd017b2805eb2017a8405e8c0179d005e5d01791c05e2c01786805e000177ac05dd10176f805dab01764805d7e0175b805d5c01750805d3101745c05d010173a805cd701730405cac01725c05c7e01719805c510170fc05c2901704c05bf7016f9005bd3016f0405ba9016e2005b6f016d6c05b42016cc005b1d016c1005aef016b6805ac2016ab405a96016a1005a7001696005a410168b405a19016818059f001676c059c50166d40599d0166380597701658c0594d0164f005929016444058fe0163b4058da016300058a801624c058800161b8058560161140583501608005811015fe0057e3015f30057bb015e7c05787015de405767015d4c0573b015c8405714015c04056ed015b6c056c4015acc056a0015a200566f01596c056420158d405629015850055ff0157a4055d801571c055ae01565c055820155b0055570155040552e015470055060153c8054dd01532c054b7015288054900151fc0546901514c0543901509c05417015004053f0014f6c053cb014edc053a3014e4405379014d900534d014ce805326014c4805301014bbc052db014b1c052b1014a7c0528f0149e405268014948052390148a40521a014828051f601478c051d10146f4051ad0146780518c0145ec0516c014558051400144b405117014418050f7014394050d301430c050b101427c0508d0141f40506c014174050460140d00502101403c04fff013fa404fd5013f0404fa8013e5c04f80013db404f5c013d0c04f2f013c7c04f15013bf004ee9013b5804ec7013ad004ea1013a4404e7f0139b404e5901391804e3401388c04e0f0137fc04de901376804dc90136e004d9f01364004d7a0135b404d5a01352404d3601348804d1101340004cf001336804cca0132d804ca801325404c7d0131a804c5a01312004c3401308004c0a012ffc04bee012f7804bce012ee004ba7012e5404b82012dcc04b65012d5404b42,
  0x2feec0bf8d02fd800bf3902fc280bede02fac80be8902f9540be2802f7e80bdcf02f6780bd6c02f5180bd1e02f3d80bcca02f27c0bc7902f1280bc1702ef900bbba02ee1c0bb5a02ecb40bb0602eb600baa902ea080ba5602e89c0b9f802e7480b9a102e5e40b94c02e47c0b8f602e31c0b89b02e1bc0b84502e0740b7ef02df240b79502dd9c0b74102dc540b6e302dad00b68702d9900b63302d83c0b5e602d6f40b59202d58c0b53c02d4400b4ef02d2f40b48f02d1bc0b44c02d0740b3eb02cefc0b39602cdb40b34502cc840b2ea02cb040b2a202c9e00b24e02c8980b1f902c73c0b1a902c5f00b15302c49c0b10102c3540b0a602c1ec0b05702c0ac0b00302bf6c0afb102be400af6902bd080af1902bbb00aec702ba640ae6c02b9200ae1d02b7ec0add402b6a80ad8202b5840ad3402b4100acd902b2d00ac9302b1ac0ac4002b06c0abf102af180ab9f02adf00ab5302ac9c0ab0202ab5c0aab102aa300aa6702a8f40aa0f02a7940a9ba02a6480a96c02a50c0a92302a3e40a8d002a2900a87902a1600a82c02a01c0a7e0029ee00a78f029d8c0a736029c2c0a6e2029af80a69c0299d40a64b02989c0a5fa02975c0a5b50296200a5660295000a5140293bc0a4cb0292940a47d0291680a43302902c0a3e8028ef00a393028db80a345028c840a2ff028b780a2bc028a5c0a26f0289100a21c0287d40a1cd0286a80a1830285700a13b0284600a0eb0283040a0990281c80a04e02808809ffe027f9009fbb027e4809f72027d2409f1f027bf409ed6027aa809e8402797c09e3c02784009def02774409db602764c09d7002752009d280273ec09cdc0272d409c8b0271a409c4402708009bfe026f5009bab026e2409b6d026d2009b27026bdc09ad0026ab009a8602698009a39026864099f8026748099ab02661c099600264d8099120263c8098c90262980987c02615009834026058097f3025f58097a9025e100975e025ce009716025bc4096d0025ad4096920259b00964d0258b80960c025798095c502569c095880255880953d025474094fa025340094af02523c0946c0251400942d02503c093f4024f30093af024e180935d024ce409317024bc0092d6024ac8092940249c4092540248c8092150247e4091d50246c40918e0245a00914102446c090f7024350090b60242480906d0241300902502401808fe9023f1008faa023e2c08f6a023d2c08f2b023c1c08ee1023aec08e9a0239e408e590238c808e120237b008dc502369408d7f02356c08d4102346008cf102336008cb902324808c7402314c08c3102305808bf7022f6008bb9022e5c08b75022d5408b2e022c2408aef022b3008aaf022a3808a6f02292808a3002282c089ee022724089a9022610089640225140892a02242c088e7022330088a80222000885e0221040882702202c087f0021f24087a6021e2008769021d1c08726021c14086e7021b10086a5021a100866402190c0862b02182c085ee02172c085aa0216600857302155408539021464084fb021378084bd02128c084860211ac0844e0210c00840e020fbc083d0020ebc0838e020dc008351020cdc08316020bf8082e1020afc0829f020a100826802091008221020804081de0206f0081a10206000815f0204fc0811d0203ec080e0020304080a502021c0806d0201440803a02006807ff801ff7007fbc01fe7c07f8001fd8007f4101fc8c07f0401fb8807eca01fac807e9301f9d407e5901f8f007e2001f80007de301f70c07da601f62807d7101f54c07d3901f44c07cfd01f38807cc001f26c07c7a01f18807c4201f0ac07c0c01efb007bce01eec807b9801ede807b6001ed1c07b2d01ec3c07afb01eb8007ac701eab407a9401e9c407a5501e8d007a1c01e7e0079e101e700079a301e61c0796801e5340792f01e440078f501e380078be01e27c0788101e1a40784f01e0e007821,
  0x4cb3c1328704c900131f704c6a01316404c468130d104c23c1304704c00012fb204bdcc12f2f04bba012e9e04b96812e1104b72c12d8904b4fc12cff04b2f812c7304b0dc12bf404aeb012b6004ac8012ad804aa2c12a4204a7ec129b504a5bc1292804a3ac1289f04a16412812049f181277f049ce4126f5049abc126720498c8125eb0496a812566049488124dd0492401244d049038123cd048e3412348048c18122c3048a00122330487ac121ab0485b01212204838c120a504817412014047f5811f8e047d3011f0e047b2411e8404791411e0504770811d730474b811cec04729011c6004707811bdf046e6811b55046c3c11acd046a1c11a53046864119d504664c11957046430118c10461e811830045fc0117a4045da81172e045bbc116ac0459a8116310457c8115ae0455bc1152f0453c0114aa0451a41142b044f84113a7044da011326044b8c112a604496c112200447801119f04458c111260443841109b04416811016043f7c10f9d043d4410f12043b5810e9f04397010e2304378810da204357410d1b04336c10c9804316410c11042f8010b97042d6010b17042b4c10a9604297010a1d0427641099804257c1091f042398108ad04219c1082f041fcc107ae041dd810732041bdc106c0041a0010644041824105c40416141054a041434104ca04125c1045b04107c103e5040eb410373040cc8102f0040ac0102720408e4101fc0407081018904052c101080403301008a0401241000603ff3c0ff8e03fd300ff1903fb640fe9b03f9880fe2703f7b80fdb403f5f80fd3c03f4000fcc203f21c0fc4a03f0400fbd903ee9c0fb6903ec900fae703eac40fa7b03e9140fa0a03e7180f98d03e56c0f91903e3700f8a203e1900f83003dfa80f7b903ddd00f73f03dc000f6c603da340f64e03d8540f5df03d6a40f56a03d4b40f4f303d3080f48503d10c0f40c03cf540f39b03cd7c0f32303cbb80f2b603ca080f24803c8380f1d603c6800f16303c4b00f0f203c2ec0f07e03c1240f00b03bf480ef9403bd740ef2103bbac0eeb703b9d00ee3903b7f80edc503b6340ed5603b4a00ecf603b2e40ec7c03b1080ec1003af5c0eb9603ad900eb3003abd40eabf03aa100ea5503a86c0e9eb03a6dc0e98803a5580e91e03a3a80e8b703a2100e84703a0480e7db039e800e772039cf00e6fc039b1c0e68e0399780e6240397bc0e5b70396140e54c03945c0e4e40392b00e4730391080e408038f440e396038d940e331038bc40e2ba038a140e2530388840e1f30386fc0e18c0385500e11b0383c00e0bc03821c0e05203806c0dfe2037eb40df7c037d1c0df0c037b600de9f0379d40de340377ec0ddc603764c0dd610374a80dcf60373240dc9303718c0dc33036ff00dbca036e5c0db61036ca80daf4036b180da8e0369580da2b0367ec0d9c603664c0d9620364ac0d8f50363180d89003616c0d824035fd00d7cb035e580d75f035cb80d6f3035af80d68503596c0d6270357ec0d5c803565c0d5630354d80d4fb0353380d4970351900d4300350000d3ce034e940d371034d140d315034b880d2af0349e80d23f0348500d1e20346d80d18503453c0d1180343a00d0b60342240d0560340900cfff033f300cf98033d840cf38033bf40cecc033a780ce740339180ce1103379c0cdb20335fc0cd4d0334780ccef0332dc0cc810331580cc28032ff80cbcd032e800cb71032cf80cb15032bbc0cac3032a500ca630328cc0ca040327440c99e0325c80c9450324380c8da0322bc0c8850321480c825031ff00c7d4031e940c776031d340c724031bc80c6bb031a500c6660318e40c60e0317740c5ae03160c0c5570314b40c4fc0313200c4930311880c43503101c0c3dd030ea00c37f030d2c0c323030bc40c2c7030a700c2680308dc0c20b0307700c1ae0306040c1560304a00c10003032c0c0a30301c40c0420300580bfe8,
  0x7b0801eba207ac881eab707a9001e9d307a58c1e8f607a1f81e808079e201e71e079a7c1e63a07971c1e5510793641e46c078ff41e39e078cbc1e2bb0788ec1e1c70785781e0e60781b81dff6077e181df15077a8c1de2f0777001dd4e0773741dc7c07700c1db98076cac1dabb0769181d9ca07653c1d8e80761c41d80c075e4c1d721075b0c1d6550757741d57a07543c1d49d0750d41d3c5074d781d2ef074a041d21207468c1d1300743001d063073fbc1cf80073c4c1ceaf0739141cdcf0735841cceb0732041cc13072eac1cb3e072b2c1ca5c0727c41c9900724a41c8b80721301c7e3071db41c704071a8c1c6430717541c5690714201c4970710b41c3c8070d801c2fb070a3c1c22b0706f01c1510703a01c0790700381bfa606fc9c1bebc06f94c1bde506f6101bd2406f2e81bc5006ef841bb7506ec1c1ba9706e8c01b9ce06e5a41b8f906e23c1b82606dee01b74806dbb81b68a06d86c1b5b806d5441b4f906d2341b42406ceec1b34806cb781b28306c8741b1bb06c5201b0e106c1fc1b01306bec81af4606bb801ae7a06b85c1adb406b53c1aced06b2081ac1f06aec01ab4406ab681aa7606a8581a9b106a5081a8da06a1c81a813069eb81a753069bbc1a6930698fc1a5da0695c81a50c0692a01a442068fa81a389068ca41a2cc0689cc1a20206865c1a1250683081a05806800819f9c067cf019edf0679f419e0d0676d819d600673e819c9606709819bc2066d8019b02066a8c19a450667941997e066478198c606618419801065e801973a065b8419687065878195bc06557c194fd06526019446064f9c1938c064ccc192d50649d8192130646b8191470643c01908b0640cc18fd8063de418f1a063b0418e6206382018dad06354c18cee0631f418c2b062f3018b6c062c4018ab706297818a070626981894306239c1888d0620c0187db061de01871c061af018660061848185ad061534184fb06127c18449060fd418394060ccc182d50609cc1821f0606fc1816306041c180ae06015c17ff805febc17f5405fbe417e9a05f90417de305f62817d2405f32417c7105f04817bbd05edac17b0005ea8017a5305e7c01799805e4fc178f005e2641783705df7c1777b05dca0176cb05d9e01762105d7101756d05d440174c605d1b81741f05cf481737405cc7c172c105c9dc1721705c7081716c05c454170bf05c1a01701805bf0016f6805bc4816eb205b96016dfc05b69016d4e05b41c16cb005b17416c0e05aef416b6905ac5416ac005a9ac16a1805a70c1697105a468168c605a1a816817059f1416764059c6c166c205999c1660e05970016560059420164ad05916416402058eb41635d058c28162ba05899c162120586fc1616b058464160c40581801600a057ecc15f66057c4415eb905797815e0f0576f415d6e05745c15cc10571b415c25056f2415b81056cb415ae0056a5015a3e0567c0159a0056554159040562c01585e056024157b8055d8c15715055ae415667055870155cc0555e4155320553a81548c055128153fb054e941535e054c1c152bd0549a8152160546fc15171054468150cd0541f015021053f5414f85053cb814ee7053a3c14e4c0537f014db505358414d090532d414c6705302814bc9052dec14b30052b7814a9805292c14a020526bc14960052428148bb0521c41482a051f6014784051cd4146f2051a9014652051814145b305159c1451c0513541447f0510cc143ee050e981435d050c34142c40509e41422c05077c1419c05054814108050308140730500a413fdd04fe7013f4b04fbdc13eb304f99c13e1604f74413d8d04f50013cf504f2b013c5f04f05813bc704ee1813b3e04ebc413aa704e98413a1704e70c1398004e4d8138ef04e26c1385404e004137c204ddd41372c04db881369604d9541360304d6e41357904d4b0134d604d2441344404cfe8133b304cda81331d,
  0xc593c315910c536c314250c4db0312a70c47dc311330c420030fbd0c3c1430e4b0c364030ce30c309c30b7b0c2ac0309f10c2528308980c1f7c307290c1a0c305d10c145c304560c0e74302e50c08b43016e0c02fc300060bfd282fe930bf7802fd1c0bf1a82fbaf0bebf82fa460be6582f8de0be0dc2f78c0bdb602f6240bd5e02f4b80bcff02f3480bca642f1eb0bc4902f0690bbef42ef130bb99c2ed9d0bb3bc2ec490bae442eae00ba8f02e9840ba32c2e81c0b9db42e6c30b98682e5700b92ec2e4070b8d782e2b20b880c2e1550b82682dfeb0b7cb02de7e0b77202dd1d0b71c82dbc60b6c482da620b66f82d9070b61842d7ad0b5c302d65c0b56ec2d50d0b51a02d3c30b4c382d2640b46d82d0f30b41442cfaa0b3c242ce580b36b02cd0a0b31642cba80b2bf82ca550b26bc2c9070b21842c7b60b1c042c6620b16e42c5140b11b82c3ce0b0c7c2c2820b07882c1330b02402bfdf0afcf82be940af7a82bd3c0af2602bbec0aed142baa60ae8182b95b0ae2f82b8230adde02b6da0ad8bc2b58e0ad37c2b43c0ace6c2b2f30ac9582b1b90ac4642b0770abf082af2c0aba402ade70ab5042ac9a0aaff02ab490aaab82aa0d0aa5e02a8d80aa0d02a7930a9bb42a6460a96882a5000a918c2a3bf0a8ca82a2820a87cc2a1550a82c42a01b0a7de429ecf0a78d029da30a73d029c630a6f2429b2e0a6a5c299fb0a65a0298cd0a608c2978d0a5bcc296520a56c4295130a51dc293dc0a4cf0292a00a4818291780a438c2904b0a3ee428f170a39bc28dce0a34b428c8c0a2fdc28b580a2adc28a110a25c0288dd0a213c287b30a1c68286880a17c0285560a12f02841a0a0e1c282f10a092c281b30a04582808a09ffec27f5d09fb7827e4c09f68c27d0209f1b827bd909ed1427abc09e8a82798f09e4082786209df2c2773509da982761109d610274e309d170273bd09ccac2729509c8342717809c3982704909bea826f1109b9f826df309b58026cd109b0bc26b9b09ac2826a7709a7882695209a3142682c099e4c267050999c8265e2099564264c50990b8263a7098c5c262830987c42615d09831c26034097e9825f20097a4425e040975c825cd909713825bbf096ce025a9f0968582599909641425875095fb025762095b1c256370956b825518095234253fd094ddc252eb094990251dc094548250cd0940e424fb1093ca024e8e09381c24d7909339c24c65092f7c24b4a092b0024a380926a82491809225424806091dbc246e4091954245d109151c244ad0910942439b090c30242870907f82417d0903b42406008ff4c23f4408fb2023e4708f71823d4b08f31023c4208ef0423b3108eaa423a2f08e6b42391a08e2582381e08de542370308d9ec235f408d59c234e208d184233de08cd74232d208c934231b908c4d8230b608c0bc22fb608bcbc22ea308b86022d9508b43022c7f08b00822b8208ac1c22a8808a80c2298008a3fc2287a089fc822770089bb82266d0897ac225610893882245e088f542235d088b70222660887782214d0883242204c087f1c21f47087b1021e3c0876f021d390872e821c39086edc21b30086ab421a320866f02194f0863382184f085f3021745085b202163f0856dc215400852fc2144a084f402134d084b542125908476c2115408434421058083f8c20f63083b6c20e6008378c20d6208337c20c6f082fcc20b7d082bfc20a810828082097b08241c2088b08201c20794081c7420698081880205a30814b4204c2081148203dc080db0202f30809bc201f40805b4200eb0801c41fffa07fe301ff0b07fa381fe1807f6901fd2b07f2e41fc4407ef181fb5107eb5c1fa6a07e7c01f97607e4241f88d07e05c1f7a607dcbc1f6b807d8f01f5c807d5781f4de07d19c1f3e807cdb41f2fd07ca081f20807c6601f12707c2d41f03607bf581ef6007bba81ee6c07b7e41ed7c07b4101ec9d,
  0x13dbec4f5df13d2a44f38313c96c4f12913bfd44eeda13b6744ec6a13ad284ea1f13a3a04e7cb139a644e56a1391144e31b1387944e0c4137e344de691374f44dc12136be84d9d71362b44d7921359c84d54c1350dc4d3091347a04d0c3133ea04ce751335084cc1b132be44c9d91322e84c78e1319b04c54413106c4c2f41307004c0a712fde44be5012f4804bc0412eb384b9bf12e2644b78612d9bc4b55212d0d04b30612c7f04b0c612bea04ae8e12b5ec4ac5d12ad284aa3712a4844a7f8129b8c4a5c91292b04a3a1128a2c4a16a12814049f3212783849cfc126fc849ae0126718498c1125e78496921255ec49464124d4c4922a12446c49002123bac48de012335448bbf122a84489991222244877912196c4853f1210cc4832312082c480ee11ff3c47ec511f6f847cb511ee3c47a7a11e5784784f11dd004762611d4604741c11cc644720311c3f44700011bbf846dea11b34846bd611aafc469b011a2944678d119a444657e11919c4635c11895c4615111811845f461178f045d2311704045af91167ac458e7115f4c456ce115700454ba114ea4452b0114678450a5113e8844e9d1136cc44cb0112e7444a9611262444891111e684469611168844494110e24442861105f44408710fdd843e6b10f5a443c6710edcc43a6210e5804386b10ddc44366410d5844345c10cd744325b10c5644306910bdb842e7010b5cc42c7410adfc42a7f10a5f842876109df44268f10962442493108e384228210861042082107e0041e8c10760841c95106e9c41aac1066bc418b0105ec4416c9105750414e11050044130f1048304110d10406040f2e1038d440d451030f440b3a102904409431021484075d1019c04057a1011f040382100a34401981002883ffc10ffad03fdb90ff3003fbd00feb503f9ef0fe3ac3f8140fdcc83f63f0fd54c3f4670fcdfc3f28a0fc66c3f09b0fbec03eebd0fb7083ecc50faf243eada0fa7943e8eb0fa0383e7160f98b03e5420f91683e3790f8a143e1910f82b03dfbc0f7b383dde40f73f43dc0d0f6ca03da530f65703d8760f5e543d6b90f57343d4ef0f4ff03d3170f48e83d1490f41ac3cf880f3a583cdb90f33583cbfd0f2c883ca420f25943c8790f1e843c6c80f17903c5050f10583c33f0f09343c1690f01e03bf880efabc3bdc10ef3983bbfd0eeca03ba360ee5443b8700eddf83b6a30ed6e03b4df0ecfec3b3130ec8c43b14b0ec1b43af940ebaa43adb10eb3803ac120ead0c3aa690ea61c3a8b20e9f143a6e40e983c3a53f0e91803a3790e8a6c3a1cc0e83a43a00a0e7cb839e440e75d839ca30e6f2839af80e6850399390e61783978a0e5a70395cf0e53e0394190e4d103925f0e4620390b50e3f8c38f030e38b838d600e31f038b9c0e2b28389f30e2464388490e1d94386980e16d8384d40e102c383200e09143816d0e026437fba0dfb8037dff0df4ec37c6e0dee3037ac50de774379120de130377750dda60375c20dd3b4374190dcd30372800dc6cc370e00dc03036f430db9cc36d960db30c36bfb0dac9836a520da5d4368bf0d9fbc3672a0d9954365790d92ac363da0d8c2c362330d8574360860d7edc35efd0d78a435d640d725c35bcd0d6c1c35a450d65ac358a20d5f8c3571a0d5950355870d530c353f30d4ce0352730d4670350d90d404c34f420d39fc34da60d338834c1e0d2d6c34a8d0d26f0348f00d20983476f0d1a8c345da0d1448344380d0e00342c30d07e4341340d01cc33fb80cfbe033e270cf5a433ca30cefa433b210ce97c339900ce32c3380c0cdd54336870cd6f4335020cd0e8333810ccb04331ff0cc4f4330790cbed032efc0cb90832d7c0cb32c32c090cad0032a7e0ca7283290e0ca14c327910c9b1c326190c9554324970c8f3c323000c88e43218b0c8348320110c7d1831e8a0c771431cfc0c70f431b7b0c6ac8319e90c64e43187d0c5ee831710,
  0x1ffaf07fce01febf47f9241fdcd47f5471fcdcc7f1871fbe6c7edb21faf407e9ea1fa0147e6261f90e07e25e1f81f87de9c1f731c7dad71f63b47d7031f54947d3511f45e07cfa41f37187cbdf1f27f07c8121f192c7c4631f0a887c0c61efc147bd261eed147b9671edeb47b5e41ed0047b2241ec1407ae741eb2887aac71ea3f07a72d1e95bc7a3991e86e479fe61e785879c3f1e69b4798ad1e5b88795101e4cfc791721e3ed878de21e302c78a4a1e21cc786a01e136c7830b1e04d077f661df6b877bdf1de85c7785a1dda14774be1dcc087714a1dbe0476dba1dafd876a2b1da188766a21d940c7633f1d862475fc01d77a075c2c1d6998758a11d5b64755321d4dd0751b61d3f9c74e201d313c74a921d23287471a1d1588743a61d078c740351cf9f473cbc1cec4c739421cde00735c71cd0107325d1cc27072ee71cb4cc72b861ca738728091c995c724a61c8b68721151c7da471db21c700071a471c6270716e51c54cc713741c4728710351c3a0c70cd91c2cd87097d1c1f147060f1c11c4702c21c04686ff681bf6cc6fbfd1be9246f8941bdbe46f5591bced06f2081bc19c6eec81bb4a86eb791ba7946e8461b9aac6e4f11b8d1c6e19c1b7ffc6de621b72a06db041b65a06d7b21b58606d4791b4b686d1461b3e706ce001b315c6cac31b245c6c77a1b176c6c43c1b0a9c6c1161afdc86bdd81af0c46ba981ae41c6b77e1ad7786b43e1acaac6b1171abdf06ade11ab1706aace1aa5206a7b41a98a46a4961a8c186a17d1a7fa869e4b1a72c869b1c1a6678697fb1a5928694be1a4c906918a1a3fcc68e5f1a332468b351a269c688171a1a30684f31a0db0681f31a01b467ee319f4f867bbf19e90c678c219dce06759f19d0546728f19c3d466f7619b7b466c6519ab8c6695a199f406664f1992e0663351986d866033197abc65d28196edc65a2a1962786572219569465444194ab865128193ec464e1819324864b1d1926986481b191a786452c190ed4642351902d863f4318f72863c4d18eb306394718df206363218d2e46334018c6ec6304518bab462d3318aed462a3e18a3706276618977062468188bbc6217c18805c61eaa1874f861bb718690c618ce185d6c615ec1852146130d1846b061042183b4060d5b182fac60a7818244c607a81818ec604b6180d44601e31801685fedf17f5d45fc1117eaac5f93e17df605f67317d4085f39e17c90c5f0d717bdb45edfb17b2845eb3d17a7085e86e179c185e5a11790c85e2d21785e05dff5177a605dd30176f485da741764905d79f1759105d4ed174e585d23817436c5cf761738405ccb0172d405c9f31722545c7411717805c471170c745c1b41701605befc16f6805bc3616eb785b97d16e07c5b6cb16d5b05b42016cb345b15e16bfdc5aea116b52c5abf316aa585a946169fb05a68e1694d85a3d81689ec5a12d167f6459e8e1674b059bda1669dc59922165f7c596921654b4593da164a1859147163f8058e7b16348c58bdd162a205893b161fa05868c1614fc583de160a2c5814415ffe857ea815f5b057c1615eb385798015e0d8576e515d6845745415cc14571b115c1a856f1615b73856c8315ad1856a0315a2dc56771159890564d5158e50562401583e455fbd15798c55d20156fa855aa015657c5581b155b545558f1551245530b15475055091153d6854e071532d854b6f152894548e9151e6c5465d151448543da150a385414a15003453ed214f63853c4514ec50539da14e2805375614d818534bb14cdec5323514c41852fc714b9e452d3d14b02852acf14a64452868149c30525d91492b8523761488c4520fb147f3c51e8714752c51c18146ba4519b414620c51750145890514e9144ebc5127f14455451026143bf450dc31431e050b47142874508e4141ec85068c14157050425140b94501c61402204ff4a13f8404fcd713eeb44fa7c13e5704f83b,
  0x338ff0ce0f93377cccdae0335fb8cd4d9334718cceab332e44cc87a3315e4cc26e32fd8ccbc4d32e508cb62832cc44cafea32b3b8ca9e9329b54ca3dc328358c9de2326b4cc97d03252f4c91b4323ad8c8bc9322330c85dc320b44c7fba31f3c8c79f831dbbcc73fb31c430c6e1231ac88c6815319464c6230317ce8c5c1a31646cc5639314d6cc504f313524c4a49311db0c447e310624c3eb830eed0c38b330d718c32ee30c038c2d2e30a948c2748309194c2183307a18c1bba306394c160e304c24c1031303548c0a82301e34c04c4300770bff0e2ff0b4bf9402fd970bf37a2fc268bedc02fabbcbe7fd2f94b8be2532f7e14bdcc12f67a8bd7182f50f0bd1472f39f0bcbb82f23acbc6112f0d48bc0882ef6ccbbadc2ee098bb5612ec9f4bafb92eb458baa2d2e9d04ba47e2e86b4b9eea2e707cb99622e59f0b93ae2e43acb8e372e2dbcb88bd2e17acb83162e0150b7da22debacb78262dd5ccb72a62dbff4b6d4c2daa58b67d32d94bcb62682d7eb8b5d112d68ecb578d2d53b8b52382d3ddcb4cd22d2878b477f2d133cb42192cfd48b3c9b2ce7a8b372e2cd238b32082cbd1cb2c9d2ca7b0b272c2c9234b21cd2c7c70b1c7f2c6748b174b2c5274b11fe2c3d3cb0cb32c2878b07692c132cb02102bfe00afcc52be89caf7962bd410af2682bbf00aed052ba9e4ae7e12b94e4ae2b02b805cadd982b6c1cad87c2b5788ad3562b42ccace0a2b2decac8de2b18a0ac39a2b0444abe6b2aef88ab9562adb08ab43e2ac690aaf252ab258aa9fa2a9d98aa4d92a896ca9fdf2a751ca9ac22a60cca95ac2a4c64a90902a3818a8b792a2404a86692a0f84a815829fb48a7c4c29e71ca775929d370a724929bee8a6d4f29ab98a68692997bca636a298358a5e64296fdca595e295bcca5483294870a4fbb29350ca4adf2921a8a45eb290dd8a40fb28fa2ca3c1828e6cca372f28d32ca325d28bfa0a2d6928abeca287c28982ca23ad28851ca1ef0287224a1a20285ef8a155c284ba0a108f2838a8a0bd52825a4a0703281298a024127ffb89fd9427ecf89f8db27d9c49f40927c6909ef3e27b3949eaa227a0fc9e5e3278df89e10f277b209dc5c2768849d7c92755bc9d3042742c49ce4b272fd09c9ac271d449c4fd270acc9c06526f7989bb7f26e5049b6ec26d2389b23726bfc09adb326ad4c9a903269acc9a46a26887899fdf26763499b3d266418996c626521499236263fd098daa262db898925261b889847d26090497ff525f72c97b8325e4cc976fa25d2c89726925c11096de925aed09696f259c94964d1258a749605a25786095bcf2566389575f2554cc952ea2542a894e7525313494a19251f84945a1250d949413324fbfc93cde24ea609386524d9049341124c7e492fcd24b64092b5524a4cc927122493a4922bc24822491e44247054919e4245f109158e244dac91135243c5490d01242b54908bd241a00904732409389002823f8588fbce23e6ec8f78b23d5648f34123c4608ef0323b3608ea9e23a21c8e6662390e88e21e23802c8ddf0236edc8d9b4235e088d574234d888d131233c788ccfc232ba48c8ba231a788c49a2309a88c05222f8f88bc1822e8008b7e422d7488b3bb22c6408af7922b5cc8ab5922a5288a75122951c8a3432284b489f2e22747489b0f2263b8896ec2253d4892f322433c88eb52232c888ab022227c8869b221244882a42201f887e6e21f1cc87a7921e2048766c21d1908726121c16486e4721b10486a4e21a0ec8663a2190fc862312180a085e3721712885a312160cc856312151188525f21419884e7c21320084a7f2121d0846762112008429521028483eb320f2f083ac520e358836db20d36c832ed20c41082f0b20b44482b2220a4b0827432094f0823632085d081f8220761881b8e206690817b22056e8813b120475080fe62037e880c00202854808322019608046a200a3c8009f,
  0x5336f54c8c3530f4d4bf0952e8414b50552bf7d4aaff5298614a10d5270914974252493948d5e5221394834c51f9e9479a451d33d46fd551ac314661c5184e145c7a515e65452aa513741448e7510fe543f1f50e9594358b50c30d42be0509bf54222a5075e9418a9504f4d40f0f5029214055e5001e93fb9c4fdb853f2134fb58d3e88f4f8eed3def14f68b53d5674f42f13cbea4f1d353c2924ef7cd3b9384ed1913afb84eac413a65e4e86b139cfb4e60c9393af4e3c4d38a444e1629380ed4df17d377a44dcc3136e4d4da685364f94d812135bb74d5c31352584d3689349264d11ad33fd04ced1d336a04cc7c132d564ca2d9324084c7e2931ad74c5939311ba4c3525308a94c0fc52ff914bec612f69b4bc8692ed904ba4892e4a24b80552db894b5bf92d2664b37892c95f4b13452c03b4aef5d2b7634acb412ae5f4aa82d2a5824a844d29c9d4a60b1293b84a3d6d28aca4a19f1281fa49f65d2792e49d2e92706249afd12676e498c4525ebf49697d255ed4945d924d254923412448249003d23b9f48dcf1232de48bad522a4e4897712217f487491218b248516121008482ebd20765480c891fef647eab11f64f47c8991edb347a5d51e5384784391dcc54761791d42f473f891cb8e471c711c2ce46fa491ba7846d8cd1b20246b7211a99946951d1a12f4673d5198ca4652c11908f46312d18804460ec517f6945ecfd1771545cbb516eaa45aa551667945898515e0f456771155d44546c914d9b4525ed145464504fd13d3e44e415134df44c38112cb144a2911246d44816d11c34446045113d0443f4110bad441ec51036343fd290fb4e43dd510f33843bc090ead7439b2d0e2bb437afd0da9c435aa50d2a2433ae50cac2431b710c2d842fb990bad442db290b2c742bb750aad7429b190a2ce427b2109aa3425a79092a7423ac108ab4421b49082e741fbb907afb41dc550730441bc3106b1f419c9106332417d5d05b66415df90538e413e6904bc7411f3d043be40ffc503c2540e1190347540c25502ca640a2fd024f840843d01d204065110156b40466500dbf4027ed006424009acffe923feb14ff6d83fcc2cfef523fad60fe77f3f8f0cfe0053f70d4fd8743f52a4fd0eb3f3494fc9413f1648fc1cc3ef844fba553eda44fb2ca3ebc48fab573e9e08fa3d53e80a8f9c5d3e6214f94b03e4398f8d333e2668f85e43e08b8f7e8b3deb50f77183dcdc4f6fc03dafecf68433d9280f60f43d7504f59863d5778f52263d39e0f4acb3d1c2cf43523cfeacf3bfa3ce174f34c73cc4a0f2d943ca7f4f26883c8b74f1f493c6eb8f18033c51c8f10d23c34b0f09873c1750f02413bfabcefb2e3bdeb4ef4073bc1fceece23ba550ee5c53b88f0edeae3b6c88ed7943b4fd8ed0723b3370ec95e3b17fcec2653afb0cebb543adf6ceb45f3ac38cead653aa790ea6663a8ba0e9f633a6f94e984d3a5320e914c3a3768e8a523a1b6ce835339ff60e7c5e39e3e0e759b39c8e4e6eba39ad08e67bd39913ce60db3975a8e5a03395aace5328393f08e4c613923d8e458b3908f0e3ec238ed0ce37e838d14ce30e638b610e2a1e389b10e2349387f90e1c8538643ce15b9384978e0f23382f38e08793814a4e01c437f9a0dfafc37dea4df44037c378ded9f37a944de6f4378e90de064377468dd9ee375a7cdd360374054dccc1372578dc607370b0cdbf7636f044db8d036d618db24e36bb74daba436a1c8da51836879cd9e99366d68d981d365384d9184363918d8b05361f4cd8471360530d7df635eb0cd777c35d164d712e35b7e4d6acb359e44d645f3584c0d5e22356ba8d57bf355284d51603538b8d4af8351f30d449f350618d3e4334ec18d380234d2fcd31af34ba1cd2b5d34a0c4d25183487acd1eb3346e54d187a345578d122e343c84d0bfb3423b8d05d5340b68cffb933f2c0cf99733d9d4cf34c33c100ced3533a890ce70f,
  0x7deac9f73387daf39f642d7d72c1f55127d3635f45eb7cf955f36d07cbd4df27e17c8121f18d57c4591f09ec7c0a79efb377bced9eec307b92b5edd517b5831ece957b1d31ebfeb7ae1f1eb1167aa729ea26e7a6bcde93a07a3159e84e079f67de764379bbc9e679e798129e58fb794641e4a71790d5de3c0378d275e2d5a78987de1f08785f0de1087782559e023277eb91df3a477b1a1de54a777879dd70c773f31dc8ab77062ddba3a76cca1dac0f76945dd9e07765be9d8fe4762361d81b575e9cdd738375b17dd654e7579d9d574f754141d4958750a45d3b6a74d289d2dab749ad5d1f98746269d1189742a4dd03ae73f2d1cf5d973bb6dce7be738335cd9af734b0dccbca7313d9cbe0772dde1cb06d72a659ca2a7726ed1c94de723821c871f7200cdc796271ca29c6bb5719345c5e02715c79c503d712519c429270eed1c34a470b7d9c27417082adc1a01704c7dc0c56701645bfed76fe029bf1666faa95be4036f7541bd6bb6f40e9bc9926f0b1dbbc1f6ed4e1bae7c6ea02dba15c6e6b75b94486e36a5b870a6e0225b79f76dcd59b6ccf6d9935b5fa76d6489b52726d2f95b45736cfc3db38796cc7fdb2b846c93fdb1e6f6c5ff1b117b6c2bfdb04806bf78daf77c6bc3c5aea766b9085addc76b5d29ad0c66b295dac3c86af54dab70a6ac245aaa476a8f3da9d916a5c41a90ac6a2931a83f869f639a772469c2c9a6a7c6990b5a5dfe695ef5a5130692b91a44a268f98da383868c679a2b5a689431a1ec468623da1254682fe9a05ad67fe259f94267cc499ecde679b019e0956769f59d4516738219c7da67067d9bb5466d5019af0a66a38d9a2b466724d99658664099989f9660fc597dc365de85971aa65ae8196596657dd99595d654d6d94d42651c95940fe64eb99934cb64bb0d928d1648a6991c87645a71910846429e59047563fa718f88b63cad58ecb7639af98e0c9636b4d8d4d0633b9d8c904630bbd8bd2462dc558b13e62ad2d8a571627da989967624e0988d89621ec1881cd61efd58761561c0d186a5e61921185ea3616325853156134818473d61061d83ba660d7818302660a93982498607a7981912604da580dab601fc58026a5ff2117f6ba5fc37d7eb535f96217dfde5f67bd7d4505f3ac17c9185f0ce57bda05edff57b2715eb2917a71c5e852979b8f5e5705790345e29e9784f05dfd5d779a65dd02d76e615da2f1763405d76c1758055d49bd74ccc5d1d19741a55cefd97366d5cc2c972b3b5c96c171fe55c69e9714f65c3df9709ea5c11c16fedb5be52d6f3e15bb9796e8c65b8cf96ddb55b61b96d2f35b36016c8035b0a2d6bd2e5adf3d6b25c5ab3796a76b5a87d569c995a5cb5691ba5a31a1687145a060567c0959daed6718a59b0a9666b759859d65bf25959f16511f592f156466d59054563bc358d9d16313858affd626b358858561c00585a2961146583041606d65805f55fc2057db815f18357b1355e7235787c55dcb8575dd15d21f5733595c799570a115bd3d56dfed5b2bc56b5dd5a82f568c4d59dd756626d5939c5639a5589585610a957f2155e7b1574b355bea156a875595ad56068556da5556455544cd54c15551c4d5422054f47d537db54cb2152dad54a2c1523815479395195b5450b550f26542865504fd54001d4fae753d7794f0e253af314e6cb5386d94dccf535f514d2c3]:List Nat)
def tab (i:Nat):Nat:=(sieveTab[i/512]?.getD 0>>>(i%512*22))%(1<<<22)
def small:List Nat:=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
def checked2500:Passed (pTest tab small 0 2500):=⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
def checked5000:Passed (pTest tab small 2500 5000):=⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
def checked7500:Passed (pTest tab small 5000 7500):=⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
def checked10000:Passed (pTest tab small 7500 10000):=⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
def checked12500:Passed (pTest tab small 10000 12500):=⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
def checked14683:Passed (pTest tab small 12500 14683):=⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
def checked15318:Passed (pTest tab small 14683 15318):=⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
def checked15703:Passed (pTest tab small 15318 15703):=⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
def checked15980:Passed (pTest tab small 15703 15980):=⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
def checked16197:Passed (pTest tab small 15980 16197):=⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
def checked16375:Passed (pTest tab small 16197 16375):=⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
def checked16526:Passed (pTest tab small 16375 16526):=⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
def checked16657:Passed (pTest tab small 16526 16657):=⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
def checked16773:Passed (pTest tab small 16657 16773):=⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
def checked16877:Passed (pTest tab small 16773 16877):=⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
def checked16971:Passed (pTest tab small 16877 16971):=⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
def checked17057:Passed (pTest tab small 16971 17057):=⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
def checked17136:Passed (pTest tab small 17057 17136):=⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
def checked17209:Passed (pTest tab small 17136 17209):=⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
def checked17277:Passed (pTest tab small 17209 17277):=⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
def checked17337:Passed (pTest tab small 17277 17337):=⟨by decide +kernel⟩
theorem sample_ok:Sampled tab:=by
  have h0:Checked tab 0:=by
    intro i hi
    have:i=0:=by omega
    subst i
    decide +kernel
  have h2500:=check_step tab small 0 2500 h0 checked2500.ok
  have h5000:=check_step tab small 2500 5000 h2500 checked5000.ok
  have h7500:=check_step tab small 5000 7500 h5000 checked7500.ok
  have h10000:=check_step tab small 7500 10000 h7500 checked10000.ok
  have h12500:=check_step tab small 10000 12500 h10000 checked12500.ok
  have h14683:=check_step tab small 12500 14683 h12500 checked14683.ok
  have h15318:=check_step tab small 14683 15318 h14683 checked15318.ok
  have h15703:=check_step tab small 15318 15703 h15318 checked15703.ok
  have h15980:=check_step tab small 15703 15980 h15703 checked15980.ok
  have h16197:=check_step tab small 15980 16197 h15980 checked16197.ok
  have h16375:=check_step tab small 16197 16375 h16197 checked16375.ok
  have h16526:=check_step tab small 16375 16526 h16375 checked16526.ok
  have h16657:=check_step tab small 16526 16657 h16526 checked16657.ok
  have h16773:=check_step tab small 16657 16773 h16657 checked16773.ok
  have h16877:=check_step tab small 16773 16877 h16773 checked16877.ok
  have h16971:=check_step tab small 16877 16971 h16877 checked16971.ok
  have h17057:=check_step tab small 16971 17057 h16971 checked17057.ok
  have h17136:=check_step tab small 17057 17136 h17057 checked17136.ok
  have h17209:=check_step tab small 17136 17209 h17136 checked17209.ok
  have h17277:=check_step tab small 17209 17277 h17209 checked17277.ok
  have h17337:=check_step tab small 17277 17337 h17277 checked17337.ok
  exact ⟨by decide +kernel,h17337⟩
lemma overlap (h j h' j':ℕ) (he:h*j ≤ h'*j') :
    ratio h^j ≤ ratio h'^j':=by
  rw [ratio,ratio,← pow_mul,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) he
lemma onset (he:up 1 17337 ≤ 2^25*scale):ratio 1^17337 ≤ (2:ℝ)^25:=by
  apply le_of_mul_le_mul_right _ (show 0 < (scale:ℝ) by exact_mod_cast scale_pos)
  exact (up_bound 1 17337).trans (by exact_mod_cast he)
lemma finish (tab:ℕ→ℕ) (ht:Sampled tab)
    (he:up 1 17337 ≤ 2^25*scale)
    (h1:score tab 1 112 227 17337=true)
    (h8:score tab 8 304 66 3600=true)
    (h128:score tab 128 1152 16 522=true)
    (hf:∀ j,1 ≤ j→j ≤ 2^25→Under j) (j:ℕ) (hj:1 ≤ j):Under j:=by
  induction j using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn:n ≤ 2^25
    · exact hf n hj hn
    refine ⟨?_,by unfold X; omega⟩
    by_cases ha:(n:ℝ) < ratio 1^(128*227)
    · exact score_sound tab ht 1 112 227 17337 n (by decide) (by decide) h1
        ((onset he).trans (by exact_mod_cast (le_of_not_ge hn))) ha
    by_cases hb:(n:ℝ) < ratio 8^(128*66)
    · exact score_sound tab ht 8 304 66 3600 n (by decide) (by decide) h8
        ((overlap _ _ _ _ (by decide)).trans (le_of_not_gt ha)) hb
    by_cases hc:(n:ℝ) < ratio 128^(128*16)
    · exact score_sound tab ht 128 1152 16 522 n (by decide) (by decide) h128
        ((overlap _ _ _ _ (by decide)).trans (le_of_not_gt hb)) hc
    apply far_case n (by omega)
    · refine le_trans ?_ (Real.log_le_log (by unfold ratio; positivity) (le_of_not_gt hc))
      exact le_trans (by norm_num) (log_ratio 128 (128*16))
    intro t ht'
    by_cases h:t=0
    · simp [h,Q]
    exact (ih t ht' (by omega)).1
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
def checkOnset:Passed (decide (up 1 17337 ≤ 2^25*scale)):=⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
def checkFine:Passed (score tab 1 112 227 17337):=⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
def checkMiddle:Passed (score tab 8 304 66 3600):=⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
def checkCoarse:Passed (score tab 128 1152 16 522):=⟨by decide +kernel⟩
theorem bounds (j:ℕ) (hj:1 ≤ j):Under j :=
  finish tab sample_ok (of_decide_eq_true checkOnset.ok)
    checkFine.ok checkMiddle.ok checkCoarse.ok finite_case j hj
end TripleCensus
open OMA.S_oeis_a395513 TripleCensus
theorem OMAR1.h2_proof:OMAR1.H2:=by
  intro j hj
  change Q 30 j*X ≤ Q 30 X*j∧(j < X→Q 30 j*X < Q 30 X*j)
  rw [peak]
  exact bounds j hj
theorem OMA.solution:type_of% @OMA.S_oeis_a395513.main :=
  OMAR1.main OMAR1.h1_proof OMAR1.h2_proof
