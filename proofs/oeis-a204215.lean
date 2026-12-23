import OMAStatements.S_oeis_a204215
namespace Z
open Finset PowerSeries OMA.S_oeis_a204215
def w(n v:ℕ):ℚ:=n+1-((v-n:ℕ):ℚ)
lemma d(n m t:ℕ)(e:t=m-n):∑ v∈range m,w n v=m*(n+1)-t*(t-1)/2:=by
  subst e
  induction m with
  | zero=>simp
  | succ m ih=>
    rw [sum_range_succ,ih,w]
    obtain h|h:=le_or_gt n m
    · rw [show m+1-n=m-n+1 by omega];push_cast [h];ring
    · rw [Nat.sub_eq_zero_of_le h,Nat.sub_eq_zero_of_le h.le];push_cast;ring
def F(n h:ℕ):=(Ico (h-n) (min (2*n) (h+n)+1)).sigma fun v=>Icc (v-n) n
lemma c(n h a s b r:ℕ)(H:a=min (2*n) (h+n)+1∧s=a-n∧b=h-n∧r=b-n∧b≤a):((F n h).card:ℚ)=a*(n+1)-s*(s-1)/2-(b*(n+1)-r*(r-1)/2):=by
  obtain ⟨rfl,h1,rfl,h2,h3⟩:=H
  rw [F,card_sigma,Nat.cast_sum,←d n _ s h1,←d n _ r h2,←sum_Ico_eq_sub _ h3]
  refine sum_congr rfl fun v hv=>?_
  simp at hv
  rw [Nat.card_Icc,w,Nat.cast_sub (by omega)]
  push_cast;ring
def S(n m:ℚ):ℚ:=(m*(334+1060*n+1360*n^2+840*n^3+210*n^4)-m^2*(255+480*n+300*n^2+60*n^3)+m^3*(140+170*n+50*n^2)-m^4*(45+30*n)+6*m^5)/60
lemma g(n m:ℕ):m≤n→∑ k∈range m,(((F n k).card:ℚ)^2+(F n (n+k)).card^2+(F n (n+n+k)).card^2)=S n m:=by
  induction m with
  | zero=>simp [S]
  | succ m ih=>
    intro
    rw [sum_range_succ,ih (by omega),c n m (m+n+1) (m+1) 0 0 (by omega),c n (n+m) (2*n+1) (n+1) m 0 (by omega),c n (n+n+m) (2*n+1) (n+1) (n+m) m (by omega),S,S]
    push_cast;ring
lemma A(n:ℕ):(a n:ℚ)=S n n+1:=by
  have e:↑(((range (3*n+1)).sigma fun h=>F n h×ˢF n h).image fun ⟨h,⟨y,x⟩,⟨z,u⟩⟩=>![0,x,y,h,z,u,0])=arrays n:=by
    ext v
    simp only [coe_image,Set.mem_image,mem_coe,mem_sigma,mem_range,mem_product,F,mem_Ico,mem_Icc]
    constructor
    · rintro ⟨⟨h,⟨y,x⟩,⟨z,u⟩⟩,H,rfl⟩
      refine ⟨rfl,rfl,fun i j e=>abs_le.mpr ?_⟩
      fin_cases i<;>fin_cases j<;>simp at e H⊢<;>omega
    · rintro ⟨e0,e6,l⟩
      simp [Fin.forall_fin_succ,abs_le] at l
      refine ⟨⟨v 3,⟨v 2,v 1⟩,⟨v 4,v 5⟩⟩,by simp;omega,?_⟩
      funext i
      fin_cases i<;>simp [e0,e6]
  unfold a
  rw [←e,Set.ncard_coe_finset,card_image_of_injective]
  · rw [card_sigma,show 3*n+1=n+n+n+1 by omega]
    simp only [card_product,←sq,sum_range_add,sum_range_one]
    push_cast
    rw [←sum_add_distrib,←sum_add_distrib,g n n le_rfl,c n (n+n+n+0) (2*n+1) (n+1) (n+n) n (by omega)]
    push_cast;ring
  rintro ⟨h,⟨y,x⟩,⟨z,u⟩⟩ ⟨h',⟨y',x'⟩,⟨z',u'⟩⟩ e
  simp_all [funext_iff,Fin.forall_fin_succ]
end Z
open PowerSeries OMA.S_oeis_a204215 Z in
theorem OMA.solution : type_of% @OMA.S_oeis_a204215.main := by
  refine ⟨?_,fun n hn=>?_⟩
  · rw [show ∀ f:PowerSeries ℚ,f*(1-X)^6=f-6•(f*X^1)+15•(f*X^2)-20•(f*X^3)+15•(f*X^4)-6•(f*X^5)+f*X^6 by intro;simp only [nsmul_eq_mul,Nat.cast_ofNat];ring,
      show (X:PowerSeries ℚ)*(51+167*X+135*X^2-6*X^3+6*X^4-X^5)=51•X^1+167•X^2+135•X^3-6•X^4+6•X^5-X^6 by simp only [nsmul_eq_mul,Nat.cast_ofNat];ring]
    ext k
    simp only [map_add,map_sub,map_nsmul,coeff_mul_X_pow',coeff_X_pow,coeff_mk,A]
    obtain _|_|_|_|_|_|_|k:=k<;>simp [S]<;>ring
  · obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le' hn
    apply Rat.intCast_injective
    simp [A,S];ring
