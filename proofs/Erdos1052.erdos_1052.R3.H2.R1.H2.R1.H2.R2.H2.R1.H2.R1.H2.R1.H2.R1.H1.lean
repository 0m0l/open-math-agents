import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Prime
import Mathlib.Data.Nat.Factorization.Divisors
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Finset.Card

/-! Uniqueness with twelve distinct prime factors. -/
namespace E1052C
def bpeLut : Array (Nat × Nat) := #[
⟨16,0x8080⟩,
⟨16,0x2492⟩,
⟨16,0x101⟩,
⟨16,0x197⟩,
⟨16,0x6⟩,
⟨16,0x19d⟩,
⟨16,0x1⟩,
⟨16,0xc080⟩,
⟨16,0x601⟩,
⟨24,0x808001⟩,
⟨16,0x2cb⟩,
⟨16,0x12⟩,
⟨24,0x249249⟩,
⟨16,0xc⟩,
⟨16,0x28f⟩,
⟨16,0x2b9⟩,
⟨16,0x0⟩,
⟨16,0x1a3⟩,
⟨16,0x1e⟩,
⟨16,0x602⟩,
⟨16,0x1ad⟩,
⟨16,0x9249⟩,
⟨16,0x3⟩,
⟨16,0x604⟩,
⟨24,0x20101⟩,
⟨16,0x1d3⟩,
⟨16,0x1c1⟩,
⟨16,0x9506⟩,
⟨16,0x29b⟩,
⟨16,0x1202⟩,
⟨16,0x295⟩,
⟨16,0x18⟩,
⟨16,0xa080⟩,
⟨16,0x505⟩,
⟨16,0x18b⟩,
⟨16,0x605⟩,
⟨16,0x1e3⟩,
⟨32,0x80808001⟩,
⟨16,0x189⟩,
⟨16,0x1ef⟩,
⟨16,0x2b7⟩,
⟨16,0x1e5⟩,
⟨16,0x299⟩,
⟨16,0x1a7⟩,
⟨16,0x24⟩,
⟨16,0x603⟩,
⟨24,0x10101⟩,
⟨16,0x10a⟩,
⟨16,0x1c7⟩,
⟨16,0xe080⟩,
⟨16,0x5e7⟩,
⟨16,0x5ab⟩,
⟨24,0x808002⟩,
⟨16,0x2b25⟩,
⟨16,0x25⟩,
⟨16,0xfb0c⟩,
⟨16,0x9e00⟩,
⟨24,0x605a5⟩,
⟨16,0x1c5⟩,
⟨16,0x2a⟩,
⟨16,0x13⟩,
⟨24,0x601⟩,
⟨16,0x9ff⟩,
⟨16,0xa91⟩,
⟨16,0x4f⟩,
⟨16,0xbd06⟩,
⟨16,0xbb3⟩,
⟨24,0x12028d⟩,
⟨16,0xe91e⟩,
⟨16,0xdd18⟩,
⟨24,0xf70602⟩,
⟨16,0x2fb⟩,
⟨24,0x1a3⟩,
⟨16,0x8000⟩,
⟨16,0x305⟩,
⟨16,0x205⟩,
⟨24,0x1d3⟩,
⟨16,0x4cb⟩,
⟨16,0x11⟩,
⟨16,0x202⟩,
⟨16,0x60c⟩,
⟨48,0x249249249249⟩,
⟨16,0x9d5⟩,
⟨24,0x601a7⟩,
⟨16,0x3d⟩,
⟨16,0x3a5⟩,
⟨16,0x931e⟩,
⟨16,0x1f⟩,
⟨16,0x2ef⟩,
⟨16,0x61d⟩,
⟨16,0x1201⟩,
⟨16,0xc02⟩,
⟨16,0x43⟩,
⟨16,0xd118⟩,
⟨16,0x606⟩,
⟨16,0x49⟩,
⟨24,0xa08080⟩,
⟨16,0x3b7⟩,
⟨16,0x399⟩,
⟨16,0x1204⟩,
⟨24,0x505⟩,
⟨16,0xc11⟩,
⟨24,0x1c1⟩,
⟨16,0x611⟩,
⟨16,0x9800⟩,
⟨16,0xc01⟩,
⟨16,0xb31e⟩,
⟨16,0xb⟩,
⟨16,0x30⟩,
⟨16,0xd⟩,
⟨16,0x2f5⟩,
⟨16,0x190⟩,
⟨16,0x38d⟩,
⟨16,0x8712⟩,
⟨16,0x609⟩,
⟨16,0xad06⟩,
⟨16,0xc06⟩,
⟨16,0x2b02⟩,
⟨16,0x48b⟩,
⟨24,0x0⟩,
⟨32,0x808001a4⟩,
⟨16,0x183⟩,
⟨24,0x808050⟩,
⟨16,0x8026⟩,
⟨16,0x281⟩,
⟨16,0x9049⟩,
⟨16,0x17⟩]
def bpeGo : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, w =>
    let p := w % 256
    let x := w / 256
    if p<128 then p + (bpeGo n x <<< 8) else
    if p = 255 then x % 256 + (bpeGo n (x/256) <<< 8) else
      let z := bpeLut[p-128]?.getD (0,0)
      z.2 + (bpeGo n x <<< z.1)
def jx (w : Nat) : Nat := bpeGo (w.log2/8+1) w
namespace Erdos1052Four
def quadBound (A B:Nat) : Nat:=
  let U:=B*15 / (A - B)
  let a:=A*U
  let b:=B*(U+1)
  let V:=7*b
  U+b*(V+1)*(a*V+1)
def hasFourth (A B x j:Nat) (ks ms:List Nat) : Bool:=
  let w:=227 ^ j
  ks.any fun k =>
    let e:=2 ^ k
    let a:=A*e*w
    let b:=B*(e+1)*(w+1)
    ms.any fun m =>
      let v:=5 ^ m
      let num:=a*v
      let den:=b*(v+1)
      let gap:=num - den
      gap > 0 && gap*x≤den && den % gap == 0
abbrev A:=(148767047:Nat)
abbrev B:=(148766720:Nat)
abbrev M:=quadBound A B
abbrev ks:=(List.range' 20 (Nat.log 2 M+1 - 20)).filter (· % 2 == 0)
abbrev ms:=(List.range' 5 (Nat.log 5 M+1 - 5)).filter (· % 2 == 0)
abbrev js:=(List.range' 2 (Nat.log 227 M+1 - 2)).filter (· % 2 == 0)
theorem zoB:hasFourth A B 908 2 ks ms=false:=by decide +kernel
theorem zoA:hasFourth A B 908 4 ks ms=false:=by decide +kernel
theorem zoz:hasFourth A B 908 6 ks ms=false:=by decide +kernel
theorem zoy:hasFourth A B 908 8 ks ms=false:=by decide +kernel
theorem zov:hasFourth A B 908 10 ks ms=false:=by decide +kernel
theorem zou:hasFourth A B 908 12 ks ms=false:=by decide +kernel
theorem zot:hasFourth A B 908 14 ks ms=false:=by decide +kernel
theorem zos:hasFourth A B 908 16 ks ms=false:=by decide +kernel
theorem zor:hasFourth A B 908 18 ks ms=false:=by decide +kernel
theorem zoq:hasFourth A B 908 20 ks ms=false:=by decide +kernel
theorem zop:hasFourth A B 908 22 ks ms=false:=by decide +kernel
theorem zoo:hasFourth A B 908 24 ks ms=false:=by decide +kernel
theorem zon:hasFourth A B 908 26 ks ms=false:=by decide +kernel
theorem zbq:js.any (fun j => hasFourth A B 908 j ks ms)=false:=by
  apply List.any_eq_false.mpr
  intro j hj
  obtain ⟨hj,hmod⟩:=List.mem_filter.mp hj
  have hr:j∈List.range' 2 25:=hj
  have hm:j % 2=0:=by simpa using hmod
  obtain ⟨hl,hh⟩:=List.mem_range'_1.mp hr
  have hs:j=2∨j=4∨j=6∨j=8∨j=10∨j=12∨j=14∨j=16∨j=18∨j=20∨j=22∨j=24∨j=26:=by omega
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [zoB,zoA,zoz,zoy,zov,zou,zot,zos,zor,zoq,zop,zoo,zon]
end Erdos1052Four
lemma mF1052 {y q:ℕ} (hy:IsPrimePow y) (hq:q.Prime) (hdvd:q∣y) :
    y.minFac=q:=by
  obtain ⟨p,k,hp,hk,rfl⟩:=(isPrimePow_nat_iff y).mp hy
  have hqp:q∣p:=hq.dvd_of_dvd_pow hdvd
  have heq:q=p:=(Nat.dvd_prime hp).mp hqp |>.resolve_left hq.ne_one
  subst heq
  exact hp.pow_minFac hk.ne'
lemma mandatory_components_bound {A B:ℕ} {xs:List ℕ}
    (hB:0<B) (hcop:Nat.Coprime A B)
    (hpp:∀ y∈xs,IsPrimePow y)
    (hpair:xs.Pairwise Nat.Coprime)
    (heq:A*xs.prod=B*(xs.map (·+1)).prod) :
    B.primeFactors.card≤xs.length ∧
      ∀ q∈B.primeFactors,∃ y∈xs,y.minFac=q∧q ^ B.factorization q∣y:=by
  have hdvd_prod:B∣xs.prod:=
    hcop.symm.dvd_of_dvd_mul_left (by rw [heq]; exact dvd_mul_right B _)
  have hex:∀ q∈B.primeFactors,∃ y∈xs,y.minFac=q∧q ^ B.factorization q∣y:=by
    intro q hq
    have hq_prime:q.Prime:=Nat.prime_of_mem_primeFactors hq
    have hpos_e:0<B.factorization q:=
      hq_prime.factorization_pos_of_dvd hB.ne' (Nat.dvd_of_mem_primeFactors hq)
    have hqdvd:q ^ B.factorization q∣xs.prod:=(Nat.ordProj_dvd B q).trans hdvd_prod
    obtain ⟨y,hy_mem,hq_dvd_y⟩:=
      hq_prime.prime.dvd_prod_iff.mp ((dvd_pow_self q hpos_e.ne').trans hqdvd)
    refine ⟨y,hy_mem,mF1052 (hpp y hy_mem) hq_prime hq_dvd_y,?_⟩
    have hperm:=List.perm_cons_erase hy_mem
    have hpair' : (y :: xs.erase y).Pairwise Nat.Coprime:=
      (hperm.pairwise_iff Nat.Coprime.symm).mp hpair
    have hcop_erase:Nat.Coprime q (xs.erase y).prod:=by
      refine Nat.coprime_list_prod_right_iff.mpr fun z hz => ?_
      exact ((List.pairwise_cons.mp hpair').1 z hz) |>.of_dvd_left hq_dvd_y
    rw [hperm.prod_eq,List.prod_cons] at hqdvd
    exact (hcop_erase.pow_left _).dvd_of_dvd_mul_right hqdvd
  have hsub:B.primeFactors ⊆ xs.toFinset.image Nat.minFac:=by
    intro q hq
    obtain ⟨y,hy_mem,hy_min,_⟩:=hex q hq
    exact Finset.mem_image.mpr ⟨y,List.mem_toFinset.mpr hy_mem,hy_min⟩
  have hcard:B.primeFactors.card≤xs.length:=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (List.toFinset_card_le xs))
  exact ⟨hcard,hex⟩
lemma prod_ratio_le_of_forall₂ {ls xs:List ℕ}
    (hl:∀ l∈ls,2≤l)
    (hle:List.Forall₂ (·≤·) ls xs) :
    (xs.map (·+1)).prod*ls.prod≤xs.prod*(ls.map (·+1)).prod:=by
  induction hle with
  | nil => simp
  | @cons l y ls ys hly hrest ih =>
    simp only [List.map_cons,List.prod_cons]
    have hstep:(y+1)*l≤y*(l+1):=by nlinarith
    have ih':=ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
    calc
      ((y+1)*(ys.map (·+1)).prod)*(l*ls.prod)
       =((y+1)*l)*((ys.map (·+1)).prod*ls.prod):=by ring
      _≤(y*(l+1))*(ys.prod*(ls.map (·+1)).prod):=
        Nat.mul_le_mul hstep ih'
      _=(y*ys.prod)*((l+1)*(ls.map (·+1)).prod):=by ring
lemma prune_by_lower_bounds {A B:ℕ} {ls xs:List ℕ}
    (hl:∀ l∈ls,2≤l)
    (hle:List.Forall₂ (·≤·) ls xs)
    (heq:A*xs.prod=B*(xs.map (·+1)).prod) :
    A*ls.prod≤B*(ls.map (·+1)).prod:=by
  have hxs_pos:0<xs.prod:=by
    clear heq
    induction hle with
    | nil => simp
    | @cons l y ls ys hly _ ih =>
      have hl0:2≤l:=hl l (List.mem_cons_self)
      rw [List.prod_cons]
      exact Nat.mul_pos (by omega) (ih fun z hz => hl z (List.mem_cons_of_mem _ hz))
  have hmono:=prod_ratio_le_of_forall₂ hl hle
  apply Nat.le_of_mul_le_mul_right _ hxs_pos
  calc
    (A*ls.prod)*xs.prod=(A*xs.prod)*ls.prod:=by ring
    _=(B*(xs.map (·+1)).prod)*ls.prod:=by rw [heq]
    _=B*((xs.map (·+1)).prod*ls.prod):=by ring
    _≤B*(xs.prod*(ls.map (·+1)).prod):=Nat.mul_le_mul_left _ hmono
    _=(B*(ls.map (·+1)).prod)*xs.prod:=by ring
lemma eq_minFac_pow_of_isPrimePow {y:ℕ} (hy:IsPrimePow y) :
    ∃ k:ℕ,1≤k∧y=y.minFac ^ k:=by
  obtain ⟨p,k,hp,hk,rfl⟩:=(isPrimePow_nat_iff y).mp hy
  rw [hp.pow_minFac hk.ne']
  exact ⟨k,hk,rfl⟩
lemma forall₂_map_minFac_le {xs:List ℕ} {lb:ℕ→ℕ}
    (hlb:∀ y∈xs,lb y.minFac≤y) :
    List.Forall₂ (·≤·) (xs.map (fun y => lb y.minFac)) xs:=by
  rw [List.forall₂_map_left_iff]
  exact List.forall₂_same.mpr hlb
def za4 (q L:ℕ) : ℕ:=q ^ Nat.clog q L
lemma nextPow_spec {q L y:ℕ} (hq:1<q) (hpow:∃ k,y=q ^ k)
    (hy:L≤y) : L≤za4 q L∧za4 q L≤y:=by
  obtain ⟨k,rfl⟩:=hpow
  exact ⟨(Nat.clog_le_iff_le_pow hq).mp le_rfl,
    Nat.pow_le_pow_right (by omega) ((Nat.clog_le_iff_le_pow hq).mpr hy)⟩
lemma list_prod_minFac_split {xs:List ℕ} {T:Finset ℕ} {g:ℕ→ℕ} {c:ℕ}
    (hpp:∀ y∈xs,IsPrimePow y)
    (hpair:xs.Pairwise Nat.Coprime)
    (hsub:T ⊆ xs.toFinset.image Nat.minFac)
    (hout:∀ q∈xs.toFinset.image Nat.minFac,q∉T→ g q=c) :
    (xs.map (fun y => g y.minFac)).prod =
      (∏ q∈T,g q)*c ^ (xs.length - T.card):=by
  have hnodup:xs.Nodup:=by
    refine hpair.imp_of_mem ?_
    intro a b ha _ hcop hab
    subst b
    have hh:a=1:=by simpa [Nat.Coprime] using hcop
    exact (hpp a ha).ne_one hh
  have hsep:(xs.toFinset:Set ℕ).Pairwise Nat.Coprime:=
    (List.pairwise_iff_coe_toFinset_pairwise hnodup).mpr hpair
  have hinj:Set.InjOn Nat.minFac (xs.toFinset:Set ℕ):=by
    intro a ha b hb hab
    by_contra hne
    have ha':=List.mem_toFinset.mp (show a∈xs.toFinset from ha)
    have hcop:=hsep ha hb hne
    have hmin_a:a.minFac.Prime:=Nat.minFac_prime (hpp a ha').ne_one
    have hdvd:a.minFac∣Nat.gcd a b:=
      Nat.dvd_gcd (Nat.minFac_dvd a) (hab.symm ▸ Nat.minFac_dvd b)
    rw [hcop.gcd_eq_one] at hdvd
    exact hmin_a.not_dvd_one hdvd
  let Q:=xs.toFinset.image Nat.minFac
  have hcardQ:Q.card=xs.length:=by
    dsimp [Q]
    rw [Finset.card_image_of_injOn hinj,List.toFinset_card_of_nodup hnodup]
  have hprod_eq:(xs.map (fun y => g y.minFac)).prod=∏ q∈Q,g q:=by
    dsimp [Q]
    rw [Finset.prod_image hinj,List.prod_toFinset _ hnodup]
  have hconst:(∏ q∈Q \ T,g q)=c ^ (xs.length - T.card):=by
    calc
      _=∏ q∈Q \ T,c:=by
        refine Finset.prod_congr rfl fun q hq => ?_
        obtain ⟨hqQ,hqT⟩:=Finset.mem_sdiff.mp hq
        exact hout q hqQ hqT
      _=_:=by rw [Finset.prod_const,Finset.card_sdiff_of_subset hsub,hcardQ]
  rw [hprod_eq,← Finset.prod_sdiff hsub,hconst,mul_comm]
theorem zdd {A B x:ℕ} {xs:List ℕ}
    (T:Finset ℕ) (need:ℕ→ℕ)
    (hx:2≤x) (hmin:∀ y∈xs,x≤y)
    (hpp:∀ y∈xs,IsPrimePow y) (hpair:xs.Pairwise Nat.Coprime)
    (hsub:T ⊆ xs.toFinset.image Nat.minFac)
    (hneed:∀ y∈xs,y.minFac∈T→need y.minFac≤y)
    (heq:A*xs.prod=B*(xs.map (·+1)).prod) :
    A*((∏ q∈T,za4 q (max x (need q)))*x ^ (xs.length - T.card)) ≤
      B*((∏ q∈T,(za4 q (max x (need q))+1))*(x+1) ^ (xs.length - T.card)):=by
  let lb (q:ℕ):=if q∈T then za4 q (max x (need q)) else x
  have hb (y:ℕ) (hy:y∈xs) :
      2≤lb y.minFac∧lb y.minFac≤y:=by
    by_cases h:y.minFac∈T
    · have hp:y.minFac.Prime:=Nat.minFac_prime (hpp y hy).ne_one
      obtain ⟨k,_,hk⟩:=eq_minFac_pow_of_isPrimePow (hpp y hy)
      have hs:=nextPow_spec hp.one_lt ⟨k,hk⟩ (max_le (hmin y hy) (hneed y hy h))
      simpa only [lb,if_pos h] using And.intro (hx.trans ((le_max_left _ _).trans hs.1)) hs.2
    · simpa only [lb,if_neg h] using And.intro hx (hmin y hy)
  have hlo:∀ l∈xs.map (fun y => lb y.minFac),2≤l:=by
    intro l hl
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hl
    exact (hb y hy).1
  have hh:=prune_by_lower_bounds hlo
    (forall₂_map_minFac_le (fun y hy => (hb y hy).2)) heq
  have hg:(xs.map (fun y => lb y.minFac)).prod =
      (∏ q∈T,lb q)*x ^ (xs.length - T.card):=
    list_prod_minFac_split hpp hpair hsub (fun q _ hq => if_neg hq)
  have hg' : (xs.map (fun y => lb y.minFac+1)).prod =
      (∏ q∈T,(lb q+1))*(x+1) ^ (xs.length - T.card):=
    list_prod_minFac_split (g:=fun q => lb q+1) (c:=x+1) hpp hpair hsub
      (fun q _ hq => by simp [lb,hq])
  rw [List.map_map,hg] at hh
  change A*((∏ q∈T,lb q)*x ^ (xs.length - T.card)) ≤
    B*(xs.map (fun y => lb y.minFac+1)).prod at hh
  rw [hg'] at hh
  have hs₁:(∏ q∈T,lb q)=∏ q∈T,za4 q (max x (need q)):=
    Finset.prod_congr rfl (fun q hq => if_pos hq)
  have hs₂:(∏ q∈T,(lb q+1))=∏ q∈T,(za4 q (max x (need q))+1):=
    Finset.prod_congr rfl (fun q hq => by simp [lb,hq])
  rwa [hs₁,hs₂] at hh
lemma step_balance_reduced {A B y:ℕ} {ys:List ℕ}
    (hB:0<B)
    (heq:A*(y :: ys).prod=B*((y :: ys).map (·+1)).prod) :
    let g:=Nat.gcd (A*y) (B*(y+1))
    let A':=(A*y) / g
    let B':=(B*(y+1)) / g
    0<B'∧Nat.Coprime A' B'∧A'*ys.prod=B'*(ys.map (·+1)).prod:=by
  dsimp only
  have hBy1:0<B*(y+1):=Nat.mul_pos hB (Nat.succ_pos y)
  have hg_pos:0<Nat.gcd (A*y) (B*(y+1)):=Nat.gcd_pos_of_pos_right _ hBy1
  have hg_dvd_A:Nat.gcd (A*y) (B*(y+1))∣A*y:=Nat.gcd_dvd_left _ _
  have hg_dvd_B:Nat.gcd (A*y) (B*(y+1))∣B*(y+1):=Nat.gcd_dvd_right _ _
  refine ⟨Nat.div_pos (Nat.le_of_dvd hBy1 hg_dvd_B) hg_pos,
    Nat.coprime_div_gcd_div_gcd hg_pos,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hg_pos
  calc
    Nat.gcd (A*y) (B*(y+1))*((A*y / Nat.gcd (A*y) (B*(y+1)))*ys.prod)
     =(Nat.gcd (A*y) (B*(y+1))*(A*y / Nat.gcd (A*y) (B*(y+1))))*ys.prod:=by ring
    _=(A*y)*ys.prod:=by rw [Nat.mul_div_cancel' hg_dvd_A]
    _=A*(y :: ys).prod:=by simp [mul_assoc]
    _=B*((y :: ys).map (·+1)).prod:=heq
    _=(B*(y+1))*(ys.map (·+1)).prod:=by simp [mul_assoc]
    _=(Nat.gcd (A*y) (B*(y+1))*(B*(y+1) / Nat.gcd (A*y) (B*(y+1)))) *
          (ys.map (·+1)).prod:=by rw [Nat.mul_div_cancel' hg_dvd_B]
    _=Nat.gcd (A*y) (B*(y+1)) *
          ((B*(y+1) / Nat.gcd (A*y) (B*(y+1)))*(ys.map (·+1)).prod):=by ring
structure zaa (r x A B:ℕ) (used:Finset ℕ) (xs:List ℕ) : Prop where
  length_eq:xs.length=r
  min_ge_two:2≤x
  lower:∀ y∈xs,x≤y
  prime_power:∀ y∈xs,IsPrimePow y
  sorted:xs.Pairwise (·<·)
  coprime_components:xs.Pairwise Nat.Coprime
  fresh:∀ y∈xs,y.minFac∉used
  even_present:2∈used∨∃ y∈xs,y.minFac=2∧1024≤y
  den_pos:0<B
  reduced:Nat.Coprime A B
  balance:A*xs.prod=B*(xs.map (·+1)).prod
theorem zaV {r x A B y:ℕ} {used:Finset ℕ} {ys:List ℕ}
    (h:zaa (r+1) x A B used (y :: ys)) :
    let g:=Nat.gcd (A*y) (B*(y+1))
    zaa r (y+1) ((A*y) / g) ((B*(y+1)) / g) (insert y.minFac used) ys:=by
  dsimp only
  have ⟨hb,hc,heq⟩:=step_balance_reduced h.den_pos h.balance
  have hs:=List.pairwise_cons.mp h.sorted
  have hp:=List.pairwise_cons.mp h.coprime_components
  refine ⟨?_,?_,fun z hz => hs.1 z hz,?_,hs.2,hp.2,?_,?_,hb,hc,heq⟩
  · simpa only [List.length_cons,Nat.add_right_cancel_iff] using h.length_eq
  · have:=h.lower y List.mem_cons_self
    have:=h.min_ge_two
    omega
  · exact fun z hz => h.prime_power z (List.mem_cons_of_mem _ hz)
  · intro z hz hmem
    rcases Finset.mem_insert.mp hmem with he | hu
    · have hq:y.minFac.Prime:=Nat.minFac_prime (h.prime_power y List.mem_cons_self).ne_one
      have hd:y.minFac∣Nat.gcd y z:=
        Nat.dvd_gcd (Nat.minFac_dvd y) (he ▸ Nat.minFac_dvd z)
      rw [(hp.1 z hz).gcd_eq_one] at hd
      exact hq.not_dvd_one hd
    · exact h.fresh z (List.mem_cons_of_mem _ hz) hu
  · rcases h.even_present with hu | ⟨z,hz,hmin,hlarge⟩
    · exact Or.inl (Finset.mem_insert_of_mem hu)
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact Or.inl (Finset.mem_insert.mpr (Or.inl hmin.symm))
      · exact Or.inr ⟨z,hz,hmin,hlarge⟩
def zjf (B:ℕ) (used:Finset ℕ) : Finset ℕ:=
  if 2∈used then B.primeFactors else insert 2 B.primeFactors
theorem zaJ {r x A B y₂:ℕ} {used:Finset ℕ} {xs:List ℕ}
    (h:zaa r x A B used xs)
    (hy₂:y₂∈xs) (hmin2:y₂.minFac=2) :
    2 ^ (padicValNat 2 B+(r - 1) - padicValNat 2 A)≤y₂:=by
  have:Fact (Nat.Prime 2):=⟨Nat.prime_two⟩
  obtain ⟨k,hk1,hy₂_eq⟩:=eq_minFac_pow_of_isPrimePow (h.prime_power y₂ hy₂)
  rw [hmin2] at hy₂_eq
  -- Zerlege `xs` an `y₂` über `List.perm_cons_erase hy₂`:
  have hperm:=List.perm_cons_erase hy₂
  have hpair' : (y₂ :: xs.erase y₂).Pairwise Nat.Coprime:=
    (hperm.pairwise_iff Nat.Coprime.symm).mp h.coprime_components
  have hodd_erase:∀ z∈xs.erase y₂,Odd z:=by
    intro z hz
    have hcop_y₂z:Nat.Coprime y₂ z:=(List.pairwise_cons.mp hpair').1 z hz
    have hn:¬ 2∣z:=by
      intro hz2
      have hd:2∣Nat.gcd y₂ z:=
        Nat.dvd_gcd (hmin2 ▸ Nat.minFac_dvd y₂) hz2
      rw [hcop_y₂z.gcd_eq_one] at hd
      exact Nat.prime_two.not_dvd_one hd
    exact Nat.not_even_iff_odd.mp (fun hz => hn (even_iff_two_dvd.mp hz))
  have hlen_erase:(xs.erase y₂).length=r - 1:=by
    rw [List.length_erase_of_mem hy₂,h.length_eq]
  -- `2 ^ (r - 1)` teilt `((xs.erase y₂).map (·+1)).prod`:
  have hdivaux (l:List ℕ) (hl:∀ z∈l,Odd z) :
      2 ^ l.length∣(l.map (·+1)).prod:=by
    induction l with
    | nil => simp
    | cons z zs ih =>
      simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
      have h2z:2∣z+1:=even_iff_two_dvd.mp ((hl z List.mem_cons_self).add_one)
      exact mul_dvd_mul h2z (ih fun w hw => hl w (List.mem_cons_of_mem _ hw))
  have hdvd_succ:=hdivaux (xs.erase y₂) hodd_erase
  rw [hlen_erase] at hdvd_succ
  -- `2 ^ (padicValNat 2 B+(r - 1))` teilt `A*xs.prod`:
  have hdvd_rhs:2 ^ (padicValNat 2 B+(r - 1))∣A*xs.prod:=by
    rw [h.balance,(hperm.map (·+1)).prod_eq,List.map_cons,List.prod_cons,pow_add]
    have hB2:2 ^ padicValNat 2 B∣B:=pow_padicValNat_dvd
    exact mul_dvd_mul hB2 (dvd_mul_of_dvd_right hdvd_succ (y₂+1))
  -- Bewertung auf der linken Seite ausrechnen:
  have hs_pos (l:List ℕ) : 0<(l.map (·+1)).prod:=by
    induction l with
    | nil => simp
    | cons w ws ih =>
      simpa only [List.map_cons,List.prod_cons] using Nat.mul_pos (Nat.succ_pos w) ih
  have hA0:A≠0:=by
    intro ha
    have hbal0:=h.balance
    rw [ha,zero_mul] at hbal0
    exact (Nat.mul_pos h.den_pos (hs_pos xs)).ne' hbal0.symm
  have hxs0:xs.prod≠0:=by
    refine List.prod_ne_zero fun hy0 => ?_
    have:=h.lower 0 hy0
    have:=h.min_ge_two
    omega
  have hoddprod (l:List ℕ) (hl:∀ z∈l,Odd z) : Odd l.prod:=by
    induction l with
    | nil => exact odd_one
    | cons z zs ih =>
      rw [List.prod_cons]
      exact (hl z List.mem_cons_self).mul (ih fun w hw => hl w (List.mem_cons_of_mem _ hw))
  have herase_odd:=hoddprod (xs.erase y₂) hodd_erase
  have herase_ndvd2:¬ 2∣(xs.erase y₂).prod:=fun hd =>
    Nat.not_even_iff_odd.mpr herase_odd (even_iff_two_dvd.mpr hd)
  have hval_le:=(padicValNat_dvd_iff_le (mul_ne_zero hA0 hxs0)).mp hdvd_rhs
  have herase0:(xs.erase y₂).prod≠0:=by
    intro hz
    exact herase_ndvd2 (hz.symm ▸ dvd_zero 2)
  have hy₂0:y₂≠0:=by rw [hy₂_eq]; positivity
  rw [padicValNat.mul hA0 hxs0,hperm.prod_eq,List.prod_cons,
    padicValNat.mul hy₂0 herase0,padicValNat.eq_zero_of_not_dvd herase_ndvd2,add_zero,
    hy₂_eq,padicValNat.prime_pow] at hval_le
  rw [hy₂_eq]
  exact Nat.pow_le_pow_right (by decide:1≤(2:ℕ)) (by omega)
def zas (r A B q:ℕ) : ℕ:=
  if q=2 then
    max 1024 (max (2 ^ (padicValNat 2 B+(r - 1) - padicValNat 2 A)) (q ^ B.factorization q))
  else q ^ B.factorization q
def zet (r x A B:ℕ) (used:Finset ℕ) : Bool:=
  let T:=zjf B used
  let L:=fun q => za4 q (max x (zas r A B q))
  decide (r<T.card ∨
    B*((∏ q∈T,(L q+1))*(x+1) ^ (r - T.card)) <
      A*((∏ q∈T,L q)*x ^ (r - T.card)))
lemma ratio_pow_bound {y:ℕ} (hy:1≤y) (k:ℕ) :
    (y+1) ^ (k+1)≤y ^ k*(y+(2 ^ (k+1) - 1)):=by
  induction k with
  | zero => simp
  | succ k ih =>
    let C:=2 ^ (k+1) - 1
    have hc:2 ^ (k+1+1) - 1=2*C+1:=by
      have hp:0<(2:ℕ) ^ (k+1):=by positivity
      rw [pow_succ]
      dsimp [C]
      omega
    calc
      (y+1) ^ (k+1+1)=(y+1) ^ (k+1)*(y+1):=pow_succ _ _
      _≤y ^ k*(y+C)*(y+1):=Nat.mul_le_mul_right _ ih
      _=y ^ k*(y*y+(C+1)*y+C):=by ring
      _≤y ^ k*(y*y+(C+1)*y+C*y):=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left C hy) _)
      _=y ^ (k+1)*(y+(2 ^ (k+1+1) - 1)):=by rw [hc,pow_succ]; ring
lemma succ_prod_mono (xs:List ℕ) : xs.prod≤(xs.map (·+1)).prod:=by
  induction xs with
  | nil => simp
  | cons y ys ih => simpa only [List.prod_cons,List.map_cons] using Nat.mul_le_mul (Nat.le_succ y) ih
def za9 (r A B:ℕ) : ℕ:=B*(2 ^ r - 1) / (A - B)
theorem zb1 {r x A B y:ℕ} {used:Finset ℕ} {ys:List ℕ}
    (h:zaa (r+1) x A B used (y :: ys)) : y≤za9 (r+1) A B:=by
  have hy:2≤y:=h.min_ge_two.trans (h.lower y List.mem_cons_self)
  have hlo:∀ z∈y :: ys,y≤z:=by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact le_rfl
    · exact ((List.pairwise_cons.mp h.sorted).1 z hz).le
  have hf:=forall₂_map_minFac_le (lb:=fun _ => y) hlo
  have hbound:=prune_by_lower_bounds (fun l hl => by
    obtain ⟨_,_,rfl⟩:=List.mem_map.mp hl
    exact hy) hf h.balance
  have hcp:∀ l:List ℕ,(l.map (fun _ => y)).prod=y ^ l.length:=by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [pow_succ,Nat.mul_comm]
  have hcp' : ∀ l:List ℕ,(l.map (fun _ => y+1)).prod=(y+1) ^ l.length:=by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [pow_succ,Nat.mul_comm]
  have hbound' : A*y ^ (r+1)≤B*(y+1) ^ (r+1):=by
    rw [List.map_map] at hbound
    change A*((y :: ys).map (fun _ => y)).prod≤B*((y :: ys).map (fun _ => y+1)).prod at hbound
    simpa only [hcp,hcp',h.length_eq] using hbound
  have hs0 (l:List ℕ) : 0<(l.map (·+1)).prod:=by
    induction l with
    | nil => simp
    | cons a l ih => simpa only [List.map_cons,List.prod_cons] using Nat.mul_pos (Nat.succ_pos a) ih
  have hs:=hs0 ys
  have hpos:(y :: ys).prod<((y :: ys).map (·+1)).prod:=by
    simp only [List.prod_cons,List.map_cons]
    exact (Nat.mul_le_mul_left _ (succ_prod_mono ys)).trans_lt
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self y) hs)
  have hBA:B<A:=by
    by_contra hh
    have hc:=Nat.mul_le_mul_right (y :: ys).prod (Nat.le_of_not_gt hh)
    have hd:=Nat.mul_lt_mul_of_pos_left hpos h.den_pos
    exact (not_lt_of_ge hc) (hd.trans_eq h.balance.symm)
  have hz:y ^ r*(A*y)≤y ^ r*(B*(y+(2 ^ (r+1) - 1))):=by
    have hh:=hbound'.trans (Nat.mul_le_mul_left B (ratio_pow_bound (by omega) r))
    rw [pow_succ y r] at hh
    calc
      _=A*(y ^ r*y):=by ac_rfl
      _≤B*(y ^ r*(y+(2 ^ (r+1) - 1))):=hh
      _=_:=by ac_rfl
  have hh:=Nat.le_of_mul_le_mul_left hz (pow_pos (by omega:0<y) _)
  have hlin:(A - B)*y≤B*(2 ^ (r+1) - 1):=by
    rw [Nat.sub_mul]
    rw [Nat.mul_add] at hh
    omega
  exact (Nat.le_div_iff_mul_le (by omega:0<A - B)).mpr (by simpa [Nat.mul_comm] using hlin)
theorem zdO {zs:List ℕ}
    (h:zaa 12 3 2 1 ∅ (3 :: 5 :: zs)) : False:=by
  have hlen:zs.length=10:=by
    have hl:=h.length_eq
    simp only [List.length_cons] at hl
    omega
  have hbal:5*zs.prod=4*(zs.map (·+1)).prod:=by
    have hb:=h.balance
    simp only [List.prod_cons,List.map_cons] at hb
    omega
  have hcop3:∀ z∈zs,Nat.Coprime 3 z:=by
    have hp:=(List.pairwise_cons.mp h.coprime_components).1
    exact fun z hz => hp z (List.mem_cons_of_mem _ hz)
  have hndvd3_prod:¬ 3∣5*zs.prod:=by
    rw [Nat.prime_three.dvd_mul]
    rintro (h5 | hzs)
    · norm_num at h5
    · obtain ⟨z,hz,h3z⟩:=Nat.prime_three.prime.dvd_prod_iff.mp hzs
      exact (Nat.prime_three.coprime_iff_not_dvd.mp (hcop3 z hz)) h3z
  have hmod1:∀ z∈zs,z % 3=1∧(z+1) % 3=2:=by
    intro z hz
    have hnot_z:¬ 3∣z:=Nat.prime_three.coprime_iff_not_dvd.mp (hcop3 z hz)
    have hnot_z1:¬ 3∣z+1:=by
      intro hd
      apply hndvd3_prod
      rw [hbal]
      exact dvd_mul_of_dvd_right (dvd_trans hd (List.dvd_prod (List.mem_map.mpr ⟨z,hz,rfl⟩))) 4
    have hmod_z:z % 3≠0:=fun hm => hnot_z (Nat.dvd_of_mod_eq_zero hm)
    have hmod_z1:(z+1) % 3≠0:=fun hm => hnot_z1 (Nat.dvd_of_mod_eq_zero hm)
    omega
  have hprod_mod (l:List ℕ) (hm:∀ z∈l,z % 3=1∧(z+1) % 3=2) :
      l.prod % 3=1∧(l.map (·+1)).prod % 3=(2 ^ l.length) % 3:=by
    induction l with
    | nil => simp
    | cons w ws ih =>
      obtain ⟨hw,hw1⟩:=hm w List.mem_cons_self
      obtain ⟨ih1,ih2⟩:=ih (fun z hz => hm z (List.mem_cons_of_mem _ hz))
      simp only [List.prod_cons,List.map_cons,List.length_cons]
      refine ⟨?_,?_⟩
      · rw [Nat.mul_mod,hw,ih1]
      · rw [Nat.mul_mod,hw1,ih2,pow_succ']
        exact (Nat.mul_mod 2 (2 ^ ws.length) 3).symm
  obtain ⟨hm1,hm2⟩:=hprod_mod zs hmod1
  have hcontra:(5*zs.prod) % 3=(4*(zs.map (·+1)).prod) % 3:=by rw [hbal]
  rw [Nat.mul_mod 5,hm1,Nat.mul_mod 4,hm2,hlen] at hcontra
  norm_num at hcontra
theorem zdN {ys:List ℕ}
    (h:zaa 11 4 3 2 {3} (5 :: ys)) : False:=by
  apply zdO (zs:=ys)
  have hcop:∀ z∈5 :: ys,Nat.Coprime 3 z:=by
    intro z hz
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro hd
    apply h.fresh z hz
    rw [mF1052 (h.prime_power z hz) Nat.prime_three hd]
    simp
  refine ⟨?_,by decide,?_,?_,List.pairwise_cons.mpr ⟨?_,h.sorted⟩,
    List.pairwise_cons.mpr ⟨hcop,h.coprime_components⟩,by simp,?_,
    by decide,by decide,?_⟩
  · have hh:=h.length_eq
    simp only [List.length_cons] at ⊢ hh
    omega
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact le_rfl
    · exact (by decide:3≤4).trans (h.lower z hz)
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Nat.prime_three.isPrimePow
    · exact h.prime_power z hz
  · exact fun z hz => (by decide:3<4).trans_le (h.lower z hz)
  · rcases h.even_present with hh | ⟨z,hz,hz₂,hlarge⟩
    · simp at hh
    · exact Or.inr ⟨z,List.mem_cons_of_mem _ hz,hz₂,hlarge⟩
  · have hh:=congrArg (fun t:ℕ => 2*t) h.balance
    simp only [List.prod_cons,List.map_cons] at ⊢ hh
    omega
theorem zcz {A B y z:ℕ}
    (hB:0<B) (hy:0<y) (hz:0<z)
    (h:A*(y*z)=B*((y+1)*(z+1))) :
    B<A∧B<(A - B)*y∧B<(A - B)*z ∧
      ((A - B)*y - B)*((A - B)*z - B)=A*B:=by
  have hlt:y*z<(y+1)*(z+1):=by nlinarith
  have hBA:B<A:=by
    by_contra hn
    have hc:=Nat.mul_le_mul_right (y*z) (Nat.le_of_not_gt hn)
    exact (not_lt_of_ge hc) ((Nat.mul_lt_mul_of_pos_left hlt hB).trans_eq h.symm)
  have heq:A*y*z=(B*(y+1))*z+B*(y+1):=by nlinarith
  have heq' : A*z*y=(B*(z+1))*y+B*(z+1):=by nlinarith
  have hyB:B*(y+1)<A*y:=by
    have hh:(B*(y+1))*z<(A*y)*z:=by
      rw [heq]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos hB (Nat.succ_pos _))
    exact Nat.lt_of_mul_lt_mul_right hh
  have hzB:B*(z+1)<A*z:=by
    have hh:(B*(z+1))*y<(A*z)*y:=by
      rw [heq']
      exact Nat.lt_add_of_pos_right (Nat.mul_pos hB (Nat.succ_pos _))
    exact Nat.lt_of_mul_lt_mul_right hh
  have hdy:B<(A - B)*y:=by rw [Nat.sub_mul]; rw [Nat.mul_add] at hyB; omega
  have hdz:B<(A - B)*z:=by rw [Nat.sub_mul]; rw [Nat.mul_add] at hzB; omega
  refine ⟨hBA,hdy,hdz,?_⟩
  zify [hBA.le,hdy.le,hdz.le] at h ⊢
  linear_combination ((A:ℤ) - (B:ℤ))*h
theorem zcp {A B y z:ℕ}
    (hB:0<B) (hy:0<y) (hyz:y<z)
    (h:A*(y*z)=B*((y+1)*(z+1))) :
    ∃ d:ℕ,0<d∧d∣A*B∧d*d<A*B ∧
      y=(B+d) / (A - B)∧z=(B+A*B / d) / (A - B):=by
  obtain ⟨hBA,hdy,hdz,he⟩:=zcz hB hy (hy.trans hyz) h
  let d:=(A - B)*y - B
  let e:=(A - B)*z - B
  have hd:0<d:=by dsimp [d]; omega
  have hh:d*e=A*B:=he
  have hde:d<e:=by
    have hm:=Nat.mul_lt_mul_of_pos_left hyz (by omega:0<A - B)
    dsimp [d,e]
    omega
  have hq:A*B / d=e:=by rw [← hh,Nat.mul_div_cancel_left _ hd]
  refine ⟨d,hd,⟨e,hh.symm⟩,?_,?_,?_⟩
  · rw [← hh]
    exact Nat.mul_lt_mul_of_pos_left hde hd
  · have hs:B+d=(A - B)*y:=by dsimp [d]; omega
    rw [hs,Nat.mul_div_cancel_left _ (by omega:0<A - B)]
  · have hs:B+e=(A - B)*z:=by dsimp [e]; omega
    rw [hq,hs,Nat.mul_div_cancel_left _ (by omega:0<A - B)]
def zjd (A B:ℕ) (ds:List ℕ) : List (ℕ × ℕ):=
  ds.filterMap fun d =>
    let y:=(B+d) / (A - B)
    let z:=(B+A*B / d) / (A - B)
    if 0<d∧d∣A*B∧d*d<A*B ∧
        0<y∧y<z∧A*(y*z)=B*((y+1)*(z+1)) then some (y,z) else none
def zaA (A B:ℕ) : ℕ:=(B+A*B) / (A - B)
theorem zbv {A B y z:ℕ} (hB:0<B) (hy:0<y)
    (hyz:y<z) (h:A*(y*z)=B*((y+1)*(z+1))) :
    y≤zaA A B∧z≤zaA A B:=by
  obtain ⟨d,_,_,_,_,hz⟩:=zcp hB hy hyz h
  have hh:z≤zaA A B:=by
    rw [hz,zaA]
    exact Nat.div_le_div_right (Nat.add_le_add_left (Nat.div_le_self _ _) _)
  exact ⟨hyz.le.trans hh,hh⟩
theorem zbJ {A B e w:ℕ}
    (hB:0<B) (h:A*(e*w)=B*((e+1)*(w+1))) :
    w=B*(e+1) / (A*e - B*(e+1)):=by
  have hb:0<B*(e+1):=Nat.mul_pos hB (Nat.succ_pos e)
  have he:A*e*w=(B*(e+1))*w+B*(e+1):=by nlinarith
  have hc:B*(e+1)<A*e:=by
    apply Nat.lt_of_mul_lt_mul_right (show (B*(e+1))*w<(A*e)*w from ?_)
    rw [he]
    exact Nat.lt_add_of_pos_right hb
  have hm:(A*e - B*(e+1))*w=B*(e+1):=by
    rw [Nat.sub_mul,he]
    omega
  calc
    w=((A*e - B*(e+1))*w) / (A*e - B*(e+1)):=
      (Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hc)).symm
    _=_:=congrArg (fun t => t / (A*e - B*(e+1))) hm
def zjg (x A B:ℕ) (used:Finset ℕ) : List ℕ:=
  (List.range (Nat.log 2 (zaA A B)+1)).filterMap fun k =>
    let e:=2 ^ k
    let w:=B*(e+1) / (A*e - B*(e+1))
    if 1024≤e∧x≤e∧x≤w∧Odd w∧IsPrimePow w∧w.minFac∉used ∧
        A*(e*w)=B*((e+1)*(w+1)) then some (e*w) else none
def zaG (A B:ℕ) : ℕ:=
  let U:=za9 3 A B
  B*(U+1)*(A*U+1)
theorem zb5 {x A B a b c e:ℕ} {used:Finset ℕ}
    (h:zaa 3 x A B used [a,b,c]) (he:e∈[a,b,c]) :
    e≤zaG A B:=by
  let G:=Nat.gcd (A*a) (B*(a+1))
  let C:=A*a / G
  let D:=B*(a+1) / G
  have ha:=zb1 h
  have hs:zaa 2 (a+1) C D (insert a.minFac used) [b,c]:=zaV h
  have hb:0<b:=lt_of_lt_of_le (by decide:0<2)
    (hs.min_ge_two.trans (hs.lower b List.mem_cons_self))
  have hbc:=(List.pairwise_cons.mp hs.sorted).1 c List.mem_cons_self
  have hbal:C*(b*c)=D*((b+1)*(c+1)):=by simpa using hs.balance
  have hc:=(zbv hs.den_pos hb hbc hbal).2
  have hCD:zaA C D≤D*(C+1):=by
    unfold zaA
    exact (Nat.div_le_self _ _).trans_eq (by ring)
  have hD:D≤B*(za9 3 A B+1):=
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right ha 1))
  have hC:C≤A*za9 3 A B:=
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ ha)
  have hc' : c≤zaG A B:=
    hc.trans (hCD.trans (Nat.mul_le_mul hD (Nat.add_le_add_right hC 1)))
  rcases List.mem_cons.mp he with rfl | he
  · have hab:=(List.pairwise_cons.mp h.sorted).1 b List.mem_cons_self
    exact hab.le.trans (hbc.le.trans hc')
  · rcases List.mem_cons.mp he with rfl | he
    · exact hbc.le.trans hc'
    · simp only [List.mem_singleton] at he
      simpa only [he] using hc'
theorem zbl {x A B:ℕ} {xs:List ℕ} {used:Finset ℕ}
    (h:zaa 3 x A B used xs) (h2:2∉used) :
    ∃ k y z:ℕ,
      1024≤2 ^ k∧x≤2 ^ k∧2 ^ k≤zaG A B ∧
      xs.Perm (2 ^ k :: [y,z])∧y<z ∧
      ∀ g:ℕ,g=Nat.gcd (A*2 ^ k) (B*(2 ^ k+1)) →
        0<B*(2 ^ k+1) / g ∧
        (A*2 ^ k / g)*(y*z)=(B*(2 ^ k+1) / g)*((y+1)*(z+1)):=by
  obtain ⟨e,he,he₂,hlarge⟩:=h.even_present.resolve_left h2
  obtain ⟨k,_,hk⟩:=eq_minFac_pow_of_isPrimePow (h.prime_power e he)
  rw [he₂] at hk
  have heBound:e≤zaG A B:=by
    obtain ⟨a,tl,rfl⟩:=List.exists_cons_of_ne_nil (l:=xs) (by
      intro hh
      simp [hh] at he)
    obtain ⟨b,ts,rfl⟩:=List.exists_cons_of_ne_nil (l:=tl) (by
      intro hh
      have hl:=h.length_eq
      simp [hh] at hl)
    have hlen:ts.length=1:=by
      have hh:=h.length_eq
      simp only [List.length_cons] at hh
      omega
    obtain ⟨c,rfl⟩:=List.length_eq_one_iff.mp hlen
    exact zb5 h he
  have hp:=List.perm_cons_erase he
  have hlen:(xs.erase e).length=2:=by rw [List.length_erase_of_mem he,h.length_eq]
  obtain ⟨y,tl,hyt⟩:=List.exists_cons_of_ne_nil (l:=xs.erase e) (by
    intro hh
    simp [hh] at hlen)
  have htl:tl.length=1:=by
    rw [hyt,List.length_cons] at hlen
    omega
  obtain ⟨z,rfl⟩:=List.length_eq_one_iff.mp htl
  have hsort:=h.sorted.sublist (List.erase_sublist (a:=e) (l:=xs))
  rw [hyt] at hsort hp
  have hyz:=(List.pairwise_cons.mp hsort).1 z List.mem_cons_self
  have hbal:A*(e :: [y,z]).prod=B*((e :: [y,z]).map (·+1)).prod:=by
    rw [← hp.prod_eq,← (hp.map (·+1)).prod_eq]
    exact h.balance
  obtain ⟨hb,_,hfrac⟩:=step_balance_reduced h.den_pos hbal
  rw [hk] at hp hb hfrac
  refine ⟨k,y,z,hk ▸ hlarge,hk ▸ h.lower e he,hk ▸ heBound,hp,hyz,?_⟩
  intro g hg
  subst g
  exact ⟨hb,by simpa using hfrac⟩
def zhe (n:ℕ) : List (ℕ × ℕ):=
  let ps:=n.primeFactorsList
  ps.dedup.map (fun p => (p,ps.count p))
def zgX:List (ℕ × ℕ)→List ℕ
  | [] => [1]
  | (p,e) :: ts => (zgX ts).flatMap fun d =>
      (List.range (e+1)).map fun i => p ^ i*d
def zje (n:ℕ) : List ℕ:=
  (zgX (zhe n)).filter (fun d => decide (d*d<n))
def zfW (x A B:ℕ) (used:Finset ℕ) : List ℕ:=
  (List.range (Nat.log 2 (zaG A B)+1)).flatMap fun k =>
    let e:=2 ^ k
    if max 1024 (2 ^ (padicValNat 2 B+(3 - 1) - padicValNat 2 A))≤e∧x≤e then
      let g:=Nat.gcd (A*e) (B*(e+1))
      let C:=A*e / g
      let D:=B*(e+1) / g
      (zjd C D (zje (C*D))).filterMap fun yz =>
        let y:=yz.1
        let z:=yz.2
        if x≤y∧x≤z∧IsPrimePow y∧IsPrimePow z ∧
            y.minFac∉used∧z.minFac∉used ∧
            Nat.Coprime e y∧Nat.Coprime e z∧Nat.Coprime y z then
          some (e*(y*z)) else none
    else []
def zaL (x A B q:ℕ) (used:Finset ℕ) : List ℕ:=
  (List.range (Nat.log 2 (zaG A B)+1)).flatMap fun k =>
    let e:=2 ^ k
    if max 1024 (2 ^ (padicValNat 2 B+(3 - 1) - padicValNat 2 A))≤e∧x≤e then
      let g:=Nat.gcd (A*e) (B*(e+1))
      let C:=A*e / g
      let D:=B*(e+1) / g
      (List.range (Nat.log q (zaA C D)+1)).filterMap fun m =>
        let v:=q ^ m
        let u:=D*(v+1) / (C*v - D*(v+1))
        if x≤v∧x≤u∧C*(v*u)=D*((v+1)*(u+1)) ∧
            IsPrimePow u∧u.minFac∉used∧Nat.Coprime e u∧Nat.Coprime v u then
          some (e*(v*u))
        else none
    else []
theorem zaM
    {x A B q:ℕ} {used:Finset ℕ} {xs:List ℕ}
    (h:zaa 3 x A B used xs) (h2:2∉used)
    (hq:q∈B.primeFactors) (hq2:q≠2) :
    xs.prod∈zaL x A B q used:=by
  obtain ⟨k,y,z,hlarge,hx,hb,hp,hyz,hfrac⟩:=zbl h h2
  let e:ℕ:=2 ^ k
  let g:=Nat.gcd (A*e) (B*(e+1))
  let C:=A*e / g
  let D:=B*(e+1) / g
  obtain ⟨hD,hbal⟩:=hfrac g rfl
  have he:e∈xs:=hp.mem_iff.mpr List.mem_cons_self
  have hy:y∈xs:=hp.mem_iff.mpr (by simp)
  have hz:z∈xs:=hp.mem_iff.mpr (by simp)
  have hy0:0<y:=lt_of_lt_of_le (by decide:0<2)
    (h.min_ge_two.trans (h.lower y hy))
  obtain ⟨hyb,hzb⟩:=zbv hD hy0 hyz hbal
  have hk:k≤Nat.log 2 (zaG A B):=
    (Nat.le_log_iff_pow_le (by decide:1<(2:ℕ))
      (by omega:zaG A B≠0)).mpr hb
  have hk0:k≠0:=by
    intro hk0
    simp [hk0] at hlarge
  have he₂:e.minFac=2:=Nat.prime_two.pow_minFac hk0
  have hdyn:=zaJ h he he₂
  have hcop:=(hp.pairwise_iff Nat.Coprime.symm).mp h.coprime_components
  have hs:=List.pairwise_cons.mp hcop
  have hyzCop:=(List.pairwise_cons.mp hs.2).1 z List.mem_cons_self
  obtain ⟨v,hv,hvbase,_⟩:=
    (mandatory_components_bound h.den_pos h.reduced h.prime_power h.coprime_components
      h.balance).2 q hq
  have hve:v≠e:=by
    intro heq
    exact hq2 (hvbase.symm.trans ((congrArg Nat.minFac heq).trans he₂))
  have hvpair:v=y∨v=z:=by
    have hh:=(List.mem_cons.mp (hp.mem_iff.mp hv)).resolve_left hve
    simpa using hh
  obtain ⟨m,_,hm⟩:=eq_minFac_pow_of_isPrimePow (h.prime_power v hv)
  rw [hvbase] at hm
  have finish (u:ℕ) (hu:u∈xs) (hvb:v≤zaA C D)
      (hprod:y*z=v*u) (hcu:Nat.Coprime e u) (hcvu:Nat.Coprime v u)
      (hbal' : C*(v*u)=D*((v+1)*(u+1))) :
      xs.prod∈zaL x A B q used:=by
    have hqgt:=(Nat.prime_of_mem_primeFactors hq).one_lt
    have hbound0:zaA C D≠0:=by
      have hh:=h.min_ge_two.trans (h.lower v hv)
      omega
    have hmlog:m≤Nat.log q (zaA C D):=
      (Nat.le_log_iff_pow_le hqgt hbound0).mpr (hm ▸ hvb)
    have hvalue:D*(v+1) / (C*v - D*(v+1))=u:=
      (zbJ hD hbal').symm
    have hcond:x≤v∧x≤u∧C*(v*u)=D*((v+1)*(u+1)) ∧
        IsPrimePow u∧u.minFac∉used∧Nat.Coprime e u∧Nat.Coprime v u:=
      ⟨h.lower v hv,h.lower u hu,hbal',h.prime_power u hu,h.fresh u hu,hcu,hcvu⟩
    apply List.mem_flatMap.mpr
    refine ⟨k,List.mem_range.mpr (Nat.lt_succ_of_le hk),?_⟩
    dsimp only
    rw [if_pos ⟨max_le hlarge hdyn,hx⟩]
    apply List.mem_filterMap.mpr
    refine ⟨m,List.mem_range.mpr (Nat.lt_succ_of_le hmlog),?_⟩
    change (if x≤q ^ m∧x≤D*(q ^ m+1) / (C*q ^ m - D*(q ^ m+1))∧_ then _ else _)=_
    rw [← hm,hvalue,if_pos hcond]
    exact congrArg some (by simpa [e,← hprod] using hp.prod_eq.symm)
  rcases hvpair with rfl | rfl
  · exact finish z hz hyb rfl (hs.1 z (by simp)) hyzCop hbal
  · exact finish y hy hzb (Nat.mul_comm y v) (hs.1 y (by simp)) hyzCop.symm
      (by simpa only [Nat.mul_comm y v,Nat.mul_comm (y+1) (v+1)] using hbal)
def zdW (x A B:ℕ) (used:Finset ℕ) : List ℕ:=
  let q:=(B / 2 ^ padicValNat 2 B).minFac
  if q∈B.primeFactors∧q≠2 then zaL x A B q used
  else zfW x A B used
def zbi (A B:ℕ) : ℕ:=
  let U:=za9 4 A B
  let C:=A*U
  let D:=B*(U+1)
  let V:=7*D
  U+D*(V+1)*(C*V+1)
theorem zbI {x A B e:ℕ} {used:Finset ℕ} {xs:List ℕ}
    (h:zaa 4 x A B used xs) (he:e∈xs) :
    e≤zbi A B:=by
  obtain ⟨a,tl,rfl⟩:=List.exists_cons_of_ne_nil (l:=xs) (by intro hnil; simp [hnil] at he)
  let g:=Nat.gcd (A*a) (B*(a+1))
  let C:=A*a / g
  let D:=B*(a+1) / g
  have ha:=zb1 h
  have hs:zaa 3 (a+1) C D (insert a.minFac used) tl:=zaV h
  rcases List.mem_cons.mp he with rfl | he
  · exact ha.trans (Nat.le_add_right _ _)
  · obtain ⟨b,ts,rfl⟩:=List.exists_cons_of_ne_nil (l:=tl) (by intro hnil; simp [hnil] at he)
    obtain ⟨c,us,rfl⟩:=List.exists_cons_of_ne_nil (l:=ts)
      (by intro hnil; simpa [hnil] using hs.length_eq)
    have hlen:us.length=1:=by simpa using hs.length_eq
    obtain ⟨d,rfl⟩:=List.length_eq_one_iff.mp hlen
    have H:=zb5 hs he
    have hD:D≤B*(za9 4 A B+1):=
      (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right ha 1))
    have hC:C≤A*za9 4 A B:=
      (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ ha)
    have hU:za9 3 C D≤7*(B*(za9 4 A B+1)):=by
      have hh:za9 3 C D≤7*D:=by
        simpa [za9,Nat.mul_comm] using Nat.div_le_self (D*7) (C - D)
      exact hh.trans (Nat.mul_le_mul_left _ hD)
    exact H.trans ((Nat.mul_le_mul (Nat.mul_le_mul hD (Nat.add_le_add_right hU 1))
      (Nat.add_le_add_right (Nat.mul_le_mul hC hU) 1)).trans (Nat.le_add_left _ _))
theorem zej {x A B q₁ q₂:ℕ} {used:Finset ℕ} {xs:List ℕ}
    (h:zaa 4 x A B used xs) (h2:2∉used)
    (hq₁:q₁∈B.primeFactors) (hq₂:q₂∈B.primeFactors)
    (h₁:q₁≠2) (h₂:q₂≠2) (hneq:q₂≠q₁) :
    ∃ k m j u:ℕ,
      xs.Perm [2 ^ k,q₁ ^ m,q₂ ^ j,u] ∧
      2 ^ (padicValNat 2 B+3 - padicValNat 2 A)≤2 ^ k ∧
      x≤2 ^ k∧x≤q₁ ^ m∧x≤q₂ ^ j∧x≤u ∧
      2 ^ k≤zbi A B∧q₁ ^ m≤zbi A B ∧
      q₂ ^ j≤zbi A B ∧
      A*(2 ^ k*(q₁ ^ m*(q₂ ^ j*u))) =
        B*((2 ^ k+1)*((q₁ ^ m+1)*((q₂ ^ j+1)*(u+1)))):=by
  obtain ⟨e,he,he₂,_⟩:=h.even_present.resolve_left h2
  have mandatory:=(mandatory_components_bound h.den_pos h.reduced h.prime_power
    h.coprime_components h.balance).2
  obtain ⟨v,hv,hv₁,_⟩:=mandatory q₁ hq₁
  obtain ⟨w,hw,hw₂,_⟩:=mandatory q₂ hq₂
  have hve:v≠e:=by
    intro heq
    exact h₁ (hv₁.symm.trans ((congrArg Nat.minFac heq).trans he₂))
  have hwe:w≠e:=by
    intro heq
    exact h₂ (hw₂.symm.trans ((congrArg Nat.minFac heq).trans he₂))
  have hwv:w≠v:=by
    intro heq
    exact hneq (hw₂.symm.trans ((congrArg Nat.minFac heq).trans hv₁))
  have hv':=(List.mem_erase_of_ne hve).2 hv
  have hw':=(List.mem_erase_of_ne hwv).2 ((List.mem_erase_of_ne hwe).2 hw)
  have he':=List.perm_cons_erase he
  have hperm:=he'.trans (((List.perm_cons_erase hv').trans
    ((List.perm_cons_erase hw').cons v)).cons e)
  have huLen:(((xs.erase e).erase v).erase w).length=1:=by
    have hh:=hperm.length_eq
    simp only [List.length_cons,h.length_eq] at hh
    omega
  obtain ⟨u,hu⟩:=List.length_eq_one_iff.mp huLen
  rw [hu] at hperm
  have hum:u∈xs:=hperm.mem_iff.mpr (by simp)
  have hbal:=h.balance
  rw [hperm.prod_eq,(hperm.map (·+1)).prod_eq] at hbal
  have heMin:=zaJ h he he₂
  obtain ⟨k,_,hk⟩:=eq_minFac_pow_of_isPrimePow (h.prime_power e he)
  obtain ⟨m,_,hm⟩:=eq_minFac_pow_of_isPrimePow (h.prime_power v hv)
  obtain ⟨j,_,hj⟩:=eq_minFac_pow_of_isPrimePow (h.prime_power w hw)
  rw [he₂] at hk
  rw [hv₁] at hm
  rw [hw₂] at hj
  refine ⟨k,m,j,u,?_,?_,?_,?_,?_,h.lower u hum,?_,?_,?_,?_⟩
  · simpa only [hk,hm,hj] using hperm
  · simpa only [hk] using heMin
  · simpa only [hk] using h.lower e he
  · simpa only [hm] using h.lower v hv
  · simpa only [hj] using h.lower w hw
  · simpa only [hk] using zbI h he
  · simpa only [hm] using zbI h hv
  · simpa only [hj] using zbI h hw
  · simpa [hk,hm,hj] using hbal
theorem zbM (b t:ℕ)
    (hb:(b:ZMod 3)=-1)
    (hn:((b ^ t+1:ℕ) : ZMod 3)≠0) : Even t:=by
  by_contra ht
  have ho:Odd t:=Nat.not_even_iff_odd.mp ht
  apply hn
  push_cast
  rw [hb,ho.neg_one_pow]
  norm_num
theorem zdf {k m j u:ℕ}
    (hu:(u:ZMod 3)≠0)
    (h:148767047*(2 ^ k*(5 ^ m*(227 ^ j*u))) =
      148766720*((2 ^ k+1)*((5 ^ m+1)*((227 ^ j+1)*(u+1))))) :
    Even k∧Even m∧Even j:=by
  have hp:=congrArg (fun n:ℕ => (n:ZMod 3)) h
  simp only [Nat.cast_mul,Nat.cast_ofNat] at hp
  have hn:(148767047:ZMod 3)*((2:ZMod 3) ^ k*((5:ZMod 3) ^ m *
      ((227:ZMod 3) ^ j*(u:ZMod 3))))≠0:=by
    exact mul_ne_zero (by decide)
      (mul_ne_zero (pow_ne_zero _ (by decide))
        (mul_ne_zero (pow_ne_zero _ (by decide)) (mul_ne_zero (pow_ne_zero _ (by decide)) hu)))
  simp only [Nat.cast_pow,Nat.cast_ofNat] at hp
  rw [hp] at hn
  have hn2:((2 ^ k+1:ℕ) : ZMod 3)≠0:=by
    intro hz
    simp [hz] at hn
  have hn5:((5 ^ m+1:ℕ) : ZMod 3)≠0:=by
    intro hz
    simp [hz] at hn
  have hn227:((227 ^ j+1:ℕ) : ZMod 3)≠0:=by
    intro hz
    simp [hz] at hn
  exact ⟨zbM 2 k (by decide) hn2,
    zbM 5 m (by decide) hn5,zbM 227 j (by decide) hn227⟩
def quadBound (A B:Nat) : Nat:=
  let U:=B*15 / (A - B)
  let a:=A*U
  let b:=B*(U+1)
  let V:=7*b
  U+b*(V+1)*(a*V+1)
def hasFourth (A B x j:Nat) (ks ms:List Nat) : Bool:=
  let w:=227 ^ j
  ks.any fun k =>
    let e:=2 ^ k
    let a:=A*e*w
    let b:=B*(e+1)*(w+1)
    ms.any fun m =>
      let v:=5 ^ m
      let num:=a*v
      let den:=b*(v+1)
      let gap:=num - den
      gap > 0 && gap*x≤den && den % gap == 0
abbrev A:=(148767047:Nat)
abbrev B:=(148766720:Nat)
abbrev M:=quadBound A B
abbrev ks:=(List.range' 20 (Nat.log 2 M+1 - 20)).filter (· % 2 == 0)
abbrev ms:=(List.range' 5 (Nat.log 5 M+1 - 5)).filter (· % 2 == 0)
abbrev js:=(List.range' 2 (Nat.log 227 M+1 - 2)).filter (· % 2 == 0)
theorem zdD {k m j u:ℕ}
    (hk:k∈ks) (hm:m∈ms) (hu:908≤u)
    (h:148767047*(2 ^ k*(5 ^ m*(227 ^ j*u))) =
      148766720*((2 ^ k+1)*((5 ^ m+1)*((227 ^ j+1)*(u+1))))) :
    hasFourth A B 908 j ks ms=true:=by
  let n:ℕ:=A*2 ^ k*227 ^ j*5 ^ m
  let d:ℕ:=B*(2 ^ k+1)*(227 ^ j+1)*(5 ^ m+1)
  have heq:n*u=d*(u+1):=by
    simpa only [n,d,A,B,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
  have hd:0<d:=by dsimp [d,B]; positivity
  have hl:d<n:=by
    have hh:d*u<n*u:=by
      rw [heq,Nat.mul_add,Nat.mul_one]
      omega
    exact Nat.lt_of_mul_lt_mul_right hh
  have hm' : (n - d)*u=d:=by
    rw [Nat.sub_mul,heq,Nat.mul_add,Nat.mul_one]
    omega
  have h908:(n - d)*908≤d:=(Nat.mul_le_mul_left (n - d) hu).trans_eq hm'
  have hmod:d % (n - d)=0:=Nat.mod_eq_zero_of_dvd ⟨u,hm'.symm⟩
  apply List.any_eq_true.mpr
  refine ⟨k,hk,List.any_eq_true.mpr ⟨m,hm,?_⟩⟩
  change (decide (n - d > 0) && decide ((n - d)*908≤d) && (d % (n - d) == 0))=true
  simp [Nat.sub_pos_of_lt hl,h908,hmod]
theorem zc3
    (zbq:js.any (fun j => hasFourth A B 908 j ks ms)=false)
    (xs:List ℕ)
    (h:zaa 4 908 148767047 148766720 {3,7,11,13,19,31,37,907} xs) : False:=by
  obtain ⟨k,m,j,u,hp,hkmin,hxk,hxm,hxj,hxu,hbk,hbm,hbj,hbal⟩:=
    zej h (by decide) (by decide +kernel:5∈Nat.primeFactors 148766720)
      (by decide +kernel:227∈Nat.primeFactors 148766720)
      (by decide) (by decide) (by decide)
  have hum:u∈xs:=hp.mem_iff.mpr (by simp)
  have hu:(u:ZMod 3)≠0:=by
    intro hz
    have hdvd:3∣u:=(ZMod.natCast_eq_zero_iff u 3).mp hz
    have hbase:=mF1052 (h.prime_power u hum) (by decide:Nat.Prime 3) hdvd
    exact h.fresh u hum (by simp [hbase])
  obtain ⟨hkEven,hmEven,hjEven⟩:=zdf hu hbal
  have hM:zbi (148767047:ℕ) 148766720=M:=by rfl
  have hm0:M≠0:=by decide +kernel
  have hkhi:k≤Nat.log 2 M:=
    (Nat.le_log_iff_pow_le (by decide:1<2) hm0).mpr (hM ▸ hbk)
  have hmhi:m≤Nat.log 5 M:=
    (Nat.le_log_iff_pow_le (by decide:1<5) hm0).mpr (hM ▸ hbm)
  have hjhi:j≤Nat.log 227 M:=
    (Nat.le_log_iff_pow_le (by decide:1<227) hm0).mpr (hM ▸ hbj)
  have hk20:20≤k:=by
    have hpow:2 ^ (20:ℕ)≤2 ^ k:=by
      convert hkmin using 1
      decide +kernel
    exact (pow_le_pow_iff_right₀ (by decide:1<(2:ℕ))).mp hpow
  have hm5:5≤ m:=by
    by_contra hn
    have hh:=pow_le_pow_right' (by decide:1≤(5:ℕ)) (show m≤4 by omega)
    exact (by decide:¬ 908≤(5:ℕ) ^ 4) (hxm.trans hh)
  have hj2:2≤j:=by
    by_contra hn
    have hh:=pow_le_pow_right' (by decide:1≤(227:ℕ)) (show j≤1 by omega)
    exact (by decide:¬ 908≤(227:ℕ) ^ 1) (hxj.trans hh)
  have hk:k∈ks:=List.mem_filter.mpr
    ⟨List.mem_range'_1.mpr ⟨hk20,by omega⟩,by simpa using Nat.even_iff.mp hkEven⟩
  have hm:m∈ms:=List.mem_filter.mpr
    ⟨List.mem_range'_1.mpr ⟨hm5,by omega⟩,by simpa using Nat.even_iff.mp hmEven⟩
  have hj:j∈js:=List.mem_filter.mpr
    ⟨List.mem_range'_1.mpr ⟨hj2,by omega⟩,by simpa using Nat.even_iff.mp hjEven⟩
  exact List.any_eq_false.mp zbq j hj (zdD hk hm hxu hbal)
def zme:ℕ→ℕ→ℕ→ℕ→Finset ℕ→List ℕ
  | 0,_,A,B,used => if A=B∧2∈used then [1] else []
  | 1,x,A,B,used =>
      if A=B+1∧x≤B∧IsPrimePow B∧B.minFac∉used ∧
        (2∈used∨B.minFac=2∧1024≤B) then [B] else []
  | r+2,x,A,B,used =>
      if r+2=4∧x=908∧A=148767047∧B=148766720∧used={3,7,11,13,19,31,37,907} then [] else
      if r+2=3∧2∉used then zdW x A B used else
      if r+2=2∧2∉used then zjg x A B used else
      if zet (r+2) x A B used then [] else
        (List.range' x (za9 (r+2) A B+1 - x)).flatMap fun y =>
          if IsPrimePow y∧y.minFac∉used∧zet (r+2) y A B used=false ∧
              ¬ (r+2=11∧x=4∧A=3∧B=2∧used={3}∧y=5) then
            let g:=Nat.gcd (A*y) (B*(y+1))
            (zme (r+1) (y+1) (A*y / g) (B*(y+1) / g)
              (insert y.minFac used)).map (fun n => y*n)
          else []
termination_by structural r => r
example:zme 4 908 148767047 148766720 {3,7,11,13,19,31,37,907}=[]:=by decide +kernel
structure zc7 where
  r:ℕ
  x:ℕ
  A:ℕ
  B:ℕ
  used:Finset ℕ
  deriving DecidableEq
def zfR (s:zc7) (y:ℕ) : Prop:=
  IsPrimePow y∧y.minFac∉s.used∧zet s.r y s.A s.B s.used=false ∧
  ¬ (s.r=11∧s.x=4∧s.A=3∧s.B=2∧s.used={3}∧y=5)
instance (s:zc7) (y:ℕ) : Decidable (zfR s y):=
  inferInstanceAs (Decidable (_∧_∧_∧_))
theorem zaZ {r x A B y:ℕ} {used:Finset ℕ} {ys:List ℕ}
    (h:zaa r x A B used (y :: ys)) (h2:2∉used) (hy2:y.minFac=2) :
    1024≤y:=by
  obtain ⟨z,hz,hz2,hlarge⟩:=h.even_present.resolve_left h2
  rcases List.mem_cons.mp hz with rfl | hz
  · exact hlarge
  · have hcop:=(List.pairwise_cons.mp h.coprime_components).1 z hz
    have hd:2∣Nat.gcd y z:=
      Nat.dvd_gcd (hy2 ▸ Nat.minFac_dvd y) (hz2 ▸ Nat.minFac_dvd z)
    rw [hcop.gcd_eq_one] at hd
    exact absurd hd Nat.prime_two.not_dvd_one
theorem zaY
    {r x A B p:ℕ} {used:Finset ℕ} {xs:List ℕ}
    (h:zaa r x A B used xs)
    (hp:p.Prime) (hd:p∣B) (hu:p∈used) : False:=by
  have hm:p∈B.primeFactors:=Nat.mem_primeFactors.mpr ⟨hp,hd,h.den_pos.ne'⟩
  obtain ⟨z,hz,hbase,_⟩:=(mandatory_components_bound h.den_pos h.reduced h.prime_power
    h.coprime_components h.balance).2 p hm
  have hf:=h.fresh z hz
  rw [hbase] at hf
  exact hf hu
theorem zcr {r x A B y:Nat} {used:Finset Nat} {xs:List Nat}
    (h:zaa r x A B used xs) (hy0:y∈xs) :
    za4 y.minFac (max x (zas r A B y.minFac))≤y:=by
  obtain ⟨_,hex⟩:=
    mandatory_components_bound h.den_pos h.reduced h.prime_power h.coprime_components h.balance
  have hn:xs.Nodup:=h.sorted.imp (fun hab => Nat.ne_of_lt hab)
  have hc:(xs.toFinset:Set ℕ).Pairwise Nat.Coprime:=
    (List.pairwise_iff_coe_toFinset_pairwise hn).mpr h.coprime_components
  have hinj:Set.InjOn Nat.minFac (xs.toFinset:Set ℕ):=by
    intro a ha b hb heq
    by_contra hne
    have ha':=List.mem_toFinset.mp (show a∈xs.toFinset from ha)
    have hprime:=Nat.minFac_prime (h.prime_power a ha').ne_one
    have hd:=Nat.dvd_gcd (Nat.minFac_dvd a) (heq.symm ▸ Nat.minFac_dvd b)
    rw [(hc ha hb hne).gcd_eq_one] at hd
    exact hprime.not_dvd_one hd
  have htwo (hu:2∉used) : ∃ y∈xs,y.minFac=2∧1024≤y:=
    h.even_present.resolve_left hu
  have hneed:∀ y∈xs,zas r A B y.minFac≤y:=by
    intro y hy
    have hge:y.minFac ^ B.factorization y.minFac≤y:=by
      by_cases hmem:y.minFac∈B.primeFactors
      · obtain ⟨z,hz,he,hd⟩:=hex y.minFac hmem
        have hzy:z=y:=hinj (List.mem_toFinset.mpr hz) (List.mem_toFinset.mpr hy) he
        subst z
        exact Nat.le_of_dvd (lt_of_lt_of_le (by decide:0<2) (h.min_ge_two.trans (h.lower y hy))) hd
      · rw [Nat.factorization_eq_zero_of_not_dvd
          (by intro hd; exact hmem (Nat.mem_primeFactors.mpr
            ⟨Nat.minFac_prime (h.prime_power y hy).ne_one,hd,h.den_pos.ne'⟩)),pow_zero]
        exact (lt_of_lt_of_le (by decide:0<2) (h.min_ge_two.trans (h.lower y hy)))
    by_cases hq:y.minFac=2
    · have hnot:2∉used:=by simpa [hq] using h.fresh y hy
      obtain ⟨z,hz,he,hlarge⟩:=htwo hnot
      have hzy:=hinj (List.mem_toFinset.mpr hz) (List.mem_toFinset.mpr hy) (he.trans hq.symm)
      subst z
      simpa only [zas,if_pos hq] using max_le hlarge (max_le (zaJ h hy hq) hge)
    · simpa only [zas,if_neg hq] using hge
  obtain ⟨k,_,hk⟩:=eq_minFac_pow_of_isPrimePow (h.prime_power y hy0)
  have hp:=Nat.minFac_prime (h.prime_power y hy0).ne_one
  exact (nextPow_spec hp.one_lt ⟨k,hk⟩ (max_le (h.lower y hy0) (hneed y hy0))).2
def zaE (p n e:Nat) : Prop:=p^e∣n∧¬ p^(e+1)∣n
instance (p n e:Nat) : Decidable (zaE p n e):=by
  unfold zaE
  infer_instance
theorem zal {p n e:Nat} (hp:p.Prime) (hn:n≠0) (h:zaE p n e) :
    padicValNat p n=e:=by
  let _:Fact p.Prime:=⟨hp⟩
  have he:e≤padicValNat p n:=(padicValNat_dvd_iff_le hn).mp h.1
  have hn' : ¬ e+1≤padicValNat p n:=fun hle =>
    h.2 ((padicValNat_dvd_iff_le hn).mpr hle)
  omega
theorem zaS {r cut A B:Nat} {used:Finset Nat} {xs:List Nat}
    (T:Finset Nat) (need:Nat→Nat)
    (hcut:2≤ cut)
    (hT:∀ p∈T,(p=2∧2∉used)∨(p.Prime∧p∣B))
    (hneed:∀ p∈T,need p≤zas r A B p)
    (hbad:B*((∏ p∈T,(za4 p (max cut (need p))+1))*(cut+1) ^ (r-T.card)) <
      A*((∏ p∈T,za4 p (max cut (need p)))*cut ^ (r-T.card))) :
    ¬ zaa r cut A B used xs:=by
  intro h
  have hsub:T ⊆ xs.toFinset.image Nat.minFac:=by
    intro p hp
    rcases hT p hp with ⟨rfl,hnot⟩ | ⟨hprime,hd⟩
    · obtain ⟨y,hy,he,_⟩:=h.even_present.resolve_left hnot
      exact Finset.mem_image.mpr ⟨y,List.mem_toFinset.mpr hy,he⟩
    · have hpm:=Nat.mem_primeFactors.mpr ⟨hprime,hd,h.den_pos.ne'⟩
      obtain ⟨y,hy,he,_⟩:=(mandatory_components_bound h.den_pos h.reduced
        h.prime_power h.coprime_components h.balance).2 p hpm
      exact Finset.mem_image.mpr ⟨y,List.mem_toFinset.mpr hy,he⟩
  have bound (y:Nat) (hy:y∈xs) (hmin:y.minFac∈T) : need y.minFac≤y:=by
    have hp:=Nat.minFac_prime (h.prime_power y hy).ne_one
    have hl:=zcr h hy
    have hg:max cut (zas r A B y.minFac) ≤
        za4 y.minFac (max cut (zas r A B y.minFac)):=
      (Nat.clog_le_iff_le_pow hp.one_lt).mp (Nat.le_refl _)
    exact (hneed y.minFac hmin).trans ((le_max_right cut _).trans (hg.trans hl))
  have hl:=zdd T need hcut h.lower h.prime_power h.coprime_components hsub bound h.balance
  rw [h.length_eq] at hl
  exact (not_lt_of_ge hl) hbad
theorem zaW {r cut x A B y:Nat} {used:Finset Nat} {ys:List Nat}
    (h:zaa r x A B used (y::ys)) (hc:2≤ cut)
    (hcut:¬ zaa r cut A B used (y::ys)) : y<cut:=by
  by_contra hb
  have hy:cut≤y:=Nat.le_of_not_gt hb
  apply hcut
  refine ⟨h.length_eq,hc,?_,h.prime_power,h.sorted,h.coprime_components,h.fresh,
    h.even_present,h.den_pos,h.reduced,h.balance⟩
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact hy
  · exact hy.trans ((List.pairwise_cons.mp h.sorted).1 u hu).le
theorem zdZ {r x A B:Nat} {used:Finset Nat} {xs:List Nat}
    (h:zaa (r+1) x A B used xs) : B<A:=by
  by_contra hn
  have ha:A≤B:=Nat.le_of_not_gt hn
  cases xs with
  | nil =>
    have hl:=h.length_eq
    simp at hl
  | cons y ys =>
    have hp:0<ys.prod:=List.prod_pos (fun z hz =>
      (h.prime_power z (List.mem_cons_of_mem _ hz)).pos)
    have hlt:y*ys.prod<(y+1)*(ys.map (·+1)).prod:=
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self y) hp).trans_le
        (Nat.mul_le_mul_left _ (succ_prod_mono ys))
    have hbad:A*(y*ys.prod)<B*((y+1)*(ys.map (·+1)).prod):=
      (Nat.mul_le_mul_right _ ha).trans_lt (Nat.mul_lt_mul_of_pos_left hlt h.den_pos)
    exact (Nat.ne_of_lt hbad) h.balance
def zav (a b:Nat) (old:List Nat) (y:Nat) : Bool:=
  if y % 2 == 0 then false else
  let d:=b*(y+1)
  let B:=d / Nat.gcd (a*y) d
  if old.any (fun p => B%p == 0) then false else
  let p:=y.minFac
  !(old.contains p) && p^(Nat.log p y) == y && B%p != 0
def zcX (p y:Nat) : Bool:=p^(Nat.log p y) == y
theorem zbH {y:Nat} (h:IsPrimePow y) :
    zcX y.minFac y=true:=by
  obtain ⟨k,_,hk⟩:=eq_minFac_pow_of_isPrimePow h
  have hp:=Nat.minFac_prime h.ne_one
  unfold zcX
  have hlog:=(congrArg (Nat.log y.minFac) hk).trans (Nat.log_pow hp.one_lt k)
  exact beq_iff_eq.mpr (by rw [hlog]; exact hk.symm)
def zay (x a b:Nat) : Nat:=max x (b/(a-b)+1)
theorem zbe {r x a b y:Nat} {used:Finset Nat}
    {ys:List Nat} (h:zaa (r+2) x a b used (y::ys)) :
    zay x a b≤y:=by
  let g:=Nat.gcd (a*y) (b*(y+1))
  have hs:zaa (r+1) (y+1) (a*y/g) (b*(y+1)/g) (insert y.minFac used) ys:=
    zaV h
  have hp:=zdZ hs
  have h0:b*(y+1)<a*y:=by
    by_contra hn
    exact (Nat.not_le_of_lt hp) (Nat.div_le_div_right (Nat.le_of_not_gt hn))
  have hab:b<a:=by
    by_contra hn
    have hu:a*y≤b*y:=Nat.mul_le_mul_right y (Nat.le_of_not_gt hn)
    rw [Nat.mul_add,Nat.mul_one] at h0
    omega
  have h1:b<y*(a-b):=by
    rw [Nat.mul_sub,Nat.mul_comm y a,Nat.mul_comm y b]
    rw [Nat.mul_add,Nat.mul_one] at h0
    omega
  exact max_le (h.lower y List.mem_cons_self) ((Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hab)).mpr h1)
def zbz (r x a b:Nat) (old:List Nat) (y:Nat) : Bool:=
  zav a b old y &&
    !decide (r=11∧x=4∧a=3∧b=2∧old.toFinset={3}∧y=5)
theorem zbA {r x a b cut y:Nat} {ws old:List Nat}
    (h:zaa (r+2) x a b old.toFinset (y::ws))
    (hcut0:2≤ cut) (hcut:¬ zaa (r+2) cut a b old.toFinset (y::ws))
    (htwo:2∉old.toFinset)
    (hcutEven:cut≤ max 1024 (2 ^ (padicValNat 2 b+((r+2)-1) - padicValNat 2 a)))
    (hold:∀ p∈old,p.Prime) :
    y∈(List.range' (zay x a b) (cut-zay x a b)).filter
      (zbz (r+2) x a b old):=by
  have hx:=zbe h
  have hhi:y<cut:=zaW h hcut0 hcut
  have hm:y.minFac≠2:=by
    intro heq
    have h1024:=zaZ h htwo heq
    have hdy:=zaJ h List.mem_cons_self heq
    exact (Nat.not_le_of_lt hhi) (hcutEven.trans (max_le h1024 hdy))
  have hpp:=h.prime_power y List.mem_cons_self
  have hfresh:=h.fresh y List.mem_cons_self
  have hymod:y % 2≠0:=by
    have hz:=Nat.two_dvd_ne_zero.mp (fun he => hm ((Nat.minFac_eq_two_iff y).mpr he))
    omega
  let B:=b*(y+1) / Nat.gcd (a*y) (b*(y+1))
  have hs:=zaV h
  have hdvd (p:Nat) (hp:p.Prime) (hu:p∈insert y.minFac old.toFinset) : B % p≠0:=
    fun he => zaY hs hp (Nat.dvd_iff_mod_eq_zero.mpr he) hu
  have old0:old.any (fun p => B % p == 0)=false:=by
    cases ht:old.any (fun p => B % p == 0) with
    | false => rfl
    | true =>
      obtain ⟨p,hp,hz⟩:=List.any_eq_true.mp ht
      exact (hdvd p (hold p hp) (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hp)) (beq_iff_eq.mp hz)).elim
  have hp0:y.minFac∉old:=fun hp => hfresh (List.mem_toFinset.mpr hp)
  have hp1:B % y.minFac≠0:=
    hdvd _ (Nat.minFac_prime hpp.ne_one) (Finset.mem_insert_self _ _)
  have hpw:y.minFac ^ Nat.log y.minFac y=y:=
    beq_iff_eq.mp (zbH hpp)
  have hnot:¬ (r+2=11∧x=4∧a=3∧b=2∧old.toFinset={3}∧y=5):=by
    intro hn
    obtain ⟨hr,hx0,ha,hb,hu,hy⟩:=hn
    apply zdN (ys:=ws)
    simpa only [hr,hx0,ha,hb,hu,hy] using h
  have hnotB:decide (r+2=11∧x=4∧a=3∧b=2∧old.toFinset={3}∧y=5)=false:=decide_eq_false hnot
  exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨hx,by omega⟩,by
    rw [zbz,hnotB]
    simp [zav,hymod,← show B=b*(y+1) / Nat.gcd (a*y) (b*(y+1)) from rfl,
      old0,hp0,hp1,hpw]⟩
def zkk (r va vb:Nat) : Nat:=
  max 1024 (max (2^(vb+(r-1)-va)) (2^vb))
def zaP (r x A B va vb:Nat) : Prop:=
  2≤x∧0<A∧0<B∧zaE 2 A va∧zaE 2 B vb ∧
  let L:=za4 2 (max x (zkk r va vb))
  B*((L+1)*(x+1)^(r-1))<A*(L*x^(r-1))
instance (r x A B va vb:Nat) : Decidable (zaP r x A B va vb):=by
  unfold zaP
  infer_instance
theorem zch {r x A B va vb:Nat} {used:Finset Nat} {xs:List Nat}
    (htwo:2∉used) (h:zaP r x A B va vb) :
    ¬ zaa r x A B used xs:=by
  obtain ⟨hx,hA,hB,ha,hb,hbad⟩:=h
  have hva:=zal Nat.prime_two hA.ne' ha
  have hvb:=zal Nat.prime_two hB.ne' hb
  have hf2:=(Nat.factorization_def B Nat.prime_two).trans hvb
  refine zaS {2} (fun _ => zkk r va vb) hx ?_ ?_ ?_
  · intro j hj
    have he:=Finset.mem_singleton.mp hj
    exact Or.inl ⟨he,htwo⟩
  · intro j hj
    rw [Finset.mem_singleton.mp hj]
    simp [zkk,zas,hva,hvb,hf2]
  · simpa only [Finset.prod_singleton,Finset.card_singleton] using hbad
def zca (r va vb p q vp vq j:Nat) : Nat:=
  if j=2 then max 1024 (max (2^(vb+(r-1)-va)) (2^vb))
  else if j=p then p^vp else q^vq
def zaX (r x A B p q va vb vp vq:Nat) : Prop:=
  let T:Finset Nat:={2,p,q}
  let l:=fun j => za4 j (max x (zca r va vb p q vp vq j))
  B*((∏ j∈T,(l j+1))*(x+1)^(r-T.card)) <
    A*((∏ j∈T,l j)*x^(r-T.card))
instance (r x A B p q va vb vp vq:Nat) :
    Decidable (zaX r x A B p q va vb vp vq):=by
  unfold zaX
  infer_instance
def zaN (r x A B p q va vb vp vq:Nat) : Prop:=
  2≤x∧0<A∧0<B∧2<p∧2<q∧0<vp∧0<vq ∧
  zaE 2 A va∧zaE 2 B vb∧zaE p B vp∧zaE q B vq ∧
  zaX r x A B p q va vb vp vq
instance (r x A B p q va vb vp vq:Nat) :
    Decidable (zaN r x A B p q va vb vp vq):=by
  unfold zaN
  infer_instance
theorem zbm {r x A B p q va vb vp vq:Nat}
    {used:Finset Nat} {xs:List Nat}
    (htwo:2∉used) (hp:p.Prime) (hq:q.Prime)
    (h:zaN r x A B p q va vb vp vq) :
    ¬ zaa r x A B used xs:=by
  obtain ⟨hx,hA,hB,hp2,hq2,hvp,hvq,ha,hb,hP,hQ,hr⟩:=h
  have va0:=zal Nat.prime_two hA.ne' ha
  have vb0:=zal Nat.prime_two hB.ne' hb
  have fb:=(Nat.factorization_def B Nat.prime_two).trans vb0
  have fp:=(Nat.factorization_def B hp).trans (zal hp hB.ne' hP)
  have fq:=(Nat.factorization_def B hq).trans (zal hq hB.ne' hQ)
  have dp:p∣B:=dvd_trans (dvd_pow_self p hvp.ne') hP.1
  have dq:q∣B:=dvd_trans (dvd_pow_self q hvq.ne') hQ.1
  refine zaS {2,p,q} (zca r va vb p q vp vq) hx ?_ ?_ hr
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact Or.inl ⟨rfl,htwo⟩
    · exact Or.inr ⟨hp,dp⟩
    · exact Or.inr ⟨hq,dq⟩
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · simp [zca,zas,va0,vb0,fb]
    · simp [zca,zas,hp2.ne',fp]
    · by_cases he:j=p
      · subst j
        simp [zca,zas,hp2.ne',fp]
      · simp [zca,zas,hq2.ne',he,fq]
structure zaQ where
  r:Nat
  x:Nat
  a:Nat
  b:Nat
  old:List Nat
  lo:Nat
  hi:Nat
  p:Nat
  q:Nat
  va:Nat
  vb:Nat
  vp:Nat
  vq:Nat
  heads:List Nat
def zbX (s:zaQ) : Prop:=
  if s.p=0 then zaP (s.r+2) s.hi s.a s.b s.va s.vb
  else (2≤ s.p∧s.p.minFac=s.p)∧(2≤ s.q∧s.q.minFac=s.q) ∧
    zaN (s.r+2) s.hi s.a s.b s.p s.q s.va s.vb s.vp s.vq
instance (s:zaQ) : Decidable (zbX s):=by
  unfold zbX
  infer_instance
def zaI (s:zaQ) : Prop:=
  2∉s.old.toFinset∧s.old.all (fun p => decide (2≤p∧p.minFac=p))=true ∧
  zbX s∧2≤ s.hi∧0< s.a∧0< s.b ∧
  zaE 2 s.a s.va∧zaE 2 s.b s.vb ∧
  s.hi≤ max 1024 (2^(s.vb+(s.r+2-1)-s.va))∧s.lo=zay s.x s.a s.b ∧
  (List.range' s.lo (s.hi-s.lo)).filter (zbz (s.r+2) s.x s.a s.b s.old)=s.heads
instance (s:zaQ) : Decidable (zaI s):=by
  unfold zaI
  infer_instance
theorem zbo (s:zaQ) {y:Nat} {ws:List Nat}
    (h:zaI s)
    (hs:zaa (s.r+2) s.x s.a s.b s.old.toFinset (y::ws)) : y∈s.heads:=by
  obtain ⟨htwo,hold,hc,hi,ha,hb,hva,hvb,he,hl,hr⟩:=h
  have hc' : ¬ zaa (s.r+2) s.hi s.a s.b s.old.toFinset (y::ws):=by
    unfold zbX at hc
    split at hc
    · exact zch htwo hc
    · obtain ⟨hp,hq,hw⟩:=hc
      exact zbm htwo (Nat.prime_def_minFac.mpr hp) (Nat.prime_def_minFac.mpr hq) hw
  have ev:s.hi≤ max 1024 (2^(padicValNat 2 s.b+((s.r+2)-1) - padicValNat 2 s.a)):=by
    rw [zal Nat.prime_two ha.ne' hva,zal Nat.prime_two hb.ne' hvb]
    exact he
  have hm:=zbA (cut:=s.hi) hs hi hc' htwo ev
    (fun p hp => Nat.prime_def_minFac.mpr (of_decide_eq_true (List.all_eq_true.mp hold p hp)))
  rw [← hl,hr] at hm
  exact hm
structure CoverageKey where
  r:Nat
  x:Nat
  a:Nat
  b:Nat
  used:Finset Nat
  deriving DecidableEq
def CoverageKey.next (s:CoverageKey) (y:Nat) : CoverageKey:=
  let g:=Nat.gcd (s.a*y) (s.b*(y+1))
  ⟨s.r-1,y+1,s.a*y/g,s.b*(y+1)/g,insert y.minFac s.used⟩
def zkt (read:Nat→Option (CoverageKey × List Nat)) (e:Nat × Nat) : List Nat:=
  match read e.2 with
  | none => []
  | some (_,v) => v.map (fun n => e.1*n)
def zdz (read:Nat→Option (CoverageKey × List Nat))
    (i:Nat) (s:CoverageKey) (out:List Nat) (edges:List (Nat × Nat)) : Prop:=
  (∀ e∈edges,e.2 < i ∧ ∃ c v,read e.2=some (c,v)∧c=s.next e.1) ∧
  out=edges.flatMap (zkt read)
structure KeyAndOut where
  r:Nat
  x:Nat
  a:Nat
  b:Nat
  old:List Nat
  out:List Nat
def KeyAndOut.proofView (s:KeyAndOut) : CoverageKey × List Nat:=
  (⟨s.r,s.x,s.a,s.b,s.old.toFinset⟩,s.out)
def za1 (read:Nat→Option KeyAndOut) (i:Nat) : Option (CoverageKey × List Nat):=
  (read i).map KeyAndOut.proofView
def zkw (as bs:List Nat) : Bool:=
  as.all (fun a => bs.contains a) && bs.all (fun b => as.contains b)
theorem zhi {as bs:List Nat} (h:zkw as bs=true) :
    as.toFinset=bs.toFinset:=by
  obtain ⟨ha,hb⟩:=Bool.and_eq_true_iff.mp h
  apply Finset.ext
  intro p
  simp only [List.mem_toFinset]
  exact ⟨fun hp => List.contains_iff_mem.mp (List.all_eq_true.mp ha p hp),
    fun hp => List.contains_iff_mem.mp (List.all_eq_true.mp hb p hp)⟩
def zcL (s t:KeyAndOut) : Bool:=
  (s.r == t.r) && (s.x == t.x) && (s.a == t.a) && (s.b == t.b) && zkw s.old t.old
theorem zbO {s t:KeyAndOut} (h:zcL s t=true) :
    s.proofView.1=t.proofView.1:=by
  obtain ⟨rs,xs,aa,bb,us,os⟩:=s
  obtain ⟨rt,xt,aaT,bt,ut,ot⟩:=t
  simp only [zcL,Bool.and_eq_true,beq_iff_eq,and_assoc] at h
  obtain ⟨hr,hx,ha,hb,hst⟩:=h
  change CoverageKey.mk rs xs aa bb us.toFinset=CoverageKey.mk rt xt aaT bt ut.toFinset
  rw [hr,hx,ha,hb,zhi hst]
def zjk (s:KeyAndOut) (y:Nat) : KeyAndOut:=
  let g:=Nat.gcd (s.a*y) (s.b*(y+1))
  ⟨s.r-1,y+1,s.a*y/g,s.b*(y+1)/g,y.minFac::s.old,[]⟩
theorem zjQ (s:KeyAndOut) (y:Nat) :
    (zjk s y).proofView.1=s.proofView.1.next y:=by
  simp only [zjk,KeyAndOut.proofView,CoverageKey.next,List.toFinset_cons]
def zjP (read:Nat→Option KeyAndOut) (i:Nat) (s:KeyAndOut) (e:Nat×Nat) : Bool:=
  decide (e.2 < i) &&
    match read e.2 with
    | none => false
    | some c => zcL c (zjk s e.1)
def zea (read:Nat→Option KeyAndOut) (i:Nat) (edges:List (Nat×Nat)) : Bool:=
  match read i with
  | none => false
  | some s => edges.all (zjP read i s) &&
      decide (s.out=edges.flatMap (zkt (za1 read)))
theorem zhd {read:Nat→Option KeyAndOut} {i:Nat} {s:KeyAndOut}
    {edges:List (Nat×Nat)} (hr:read i=some s) (h:zea read i edges=true) :
    zdz (za1 read) i s.proofView.1 s.out edges:=by
  unfold zea at h
  rw [hr] at h
  obtain ⟨hl,ho⟩:=Bool.and_eq_true_iff.mp h
  refine ⟨?_,of_decide_eq_true ho⟩
  intro e he
  have hc:=List.all_eq_true.mp hl e he
  unfold zjP at hc
  obtain ⟨hi,hk⟩:=Bool.and_eq_true_iff.mp hc
  refine ⟨of_decide_eq_true hi,?_⟩
  cases hread:read e.2 with
  | none => simp [hread] at hk
  | some c =>
    rw [hread] at hk
    refine ⟨c.proofView.1,c.out,by simp [za1,hread,KeyAndOut.proofView],?_⟩
    exact (zbO hk).trans (zjQ s e.1)
def zdc (t:zaQ) : KeyAndOut:=
  ⟨t.r+2,t.x,t.a,t.b,t.old,[]⟩
def zgY (key:CoverageKey) (es:List (Nat×Nat)) : Prop:=
  ∀ {y:Nat} {xs:List Nat},
    zaa key.r key.x key.a key.b key.used (y::xs)→y∈es.map Prod.fst
theorem zdT {read:Nat→Option KeyAndOut} {i:Nat} {raw:KeyAndOut}
    {row:zaQ} {edges:List (Nat × Nat)}
    (hr:read i=some raw) (hc:zea read i edges=true)
    (hk:zcL raw (zdc row)=true)
    (hh:row.heads=edges.map Prod.fst) (he:zaI row) :
    zgY raw.proofView.1 edges∧zdz (za1 read) i raw.proofView.1 raw.out edges:=by
  refine ⟨?_,zhd hr hc⟩
  rw [zbO hk]
  intro y xs h
  rw [←hh]
  exact zbo row he h
structure zaq where
  i:Nat
  row:zaQ
  edges:List (Nat×Nat)
theorem zdF
    {A B z v w lv lw:Nat}
    (hv0:0<v) (hw0:0<w) (hv:lv≤v) (hw:lw≤w)
    (hbal:A*(z*v*w)=B*((z+1)*(v+1)*(w+1))) :
    A*(lv*lw)*z≤B*((lv+1)*(lw+1))*(z+1):=by
  have cross (u t:Nat) (h:u≤t) : u*(t+1)≤(u+1)*t:=by
    rw [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    exact Nat.add_le_add_left h _
  have hx:(v+1)*(w+1)*(lv*lw)≤((lv+1)*(lw+1))*(v*w):=by
    calc
      _=(lv*(v+1))*(lw*(w+1)):=by ring
      _≤((lv+1)*v)*((lw+1)*w):=Nat.mul_le_mul (cross _ _ hv) (cross _ _ hw)
      _=_:=by ring
  apply Nat.le_of_mul_le_mul_right (c:=v*w) _ (Nat.mul_pos hv0 hw0)
  calc
    _=(lv*lw)*(A*(z*v*w)):=by ring
    _=(lv*lw)*(B*((z+1)*(v+1)*(w+1))):=congrArg (fun t => (lv*lw)*t) hbal
    _=(B*(z+1))*((v+1)*(w+1)*(lv*lw)):=by ring
    _≤(B*(z+1))*(((lv+1)*(lw+1))*(v*w)):=Nat.mul_le_mul_left _ hx
    _=_:=by ring
theorem zdQ
    {A B z v w lv lw:Nat}
    (hv0:0<v) (hw0:0<w) (hv:lv≤v) (hw:lw≤w)
    (hbal:A*(z*v*w)=B*((z+1)*(v+1)*(w+1)))
    (hgap:B*((lv+1)*(lw+1))<A*(lv*lw)) :
    z≤B*((lv+1)*(lw+1)) / (A*(lv*lw) - B*((lv+1)*(lw+1))):=by
  have h:=zdF hv0 hw0 hv hw hbal
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hgap)).mpr
  rw [Nat.mul_comm z,Nat.sub_mul,Nat.sub_le_iff_le_add']
  rwa [Nat.mul_add,Nat.mul_one] at h
def zcC (p L U:Nat) : List Nat:=
  (List.range' (Nat.clog p L) (Nat.log p U+1 - Nat.clog p L)).map (fun k => p^k)
theorem zdx {p L U k:Nat} (hp:1<p) (hL:L≤p^k) (hU:p^k≤U) :
    p^k∈zcC p L U:=by
  apply List.mem_map.mpr
  refine ⟨k,List.mem_range'_1.mpr ⟨(Nat.clog_le_iff_le_pow hp).mpr hL,?_⟩,rfl⟩
  have h:=Nat.le_log_of_pow_le hp hU
  omega
def zcv (A B p q r Lp Lq Lr:Nat) : Bool:=
  let coarse:=7*B/(A-B)
  let N:=B*((Lq+1)*(Lr+1))
  let M:=A*(Lq*Lr)
  let high:=if N<M then min coarse (N/(M-N)) else coarse
  (zcC p Lp high).any fun z =>
    let C:=A*z
    let D:=B*(z+1)
    (zcC q (max Lq (z+1)) (3*D/(C-D))).any fun v =>
      let N2:=D*(v+1)
      let E:=C*v-N2
      let w:=N2/E
      decide (v<w∧Lr≤w∧r^(Nat.log r w)=w∧C*(v*w)=N2*(w+1))
theorem zdY
    {A B p q r Lp Lq Lr z v w i j k:Nat}
    (hp:1<p) (hq:1<q) (hr:1< r)
    (hb:0<B) (hzv:z<v) (hvw:v<w)
    (hz:z=p^i) (hv:v=q^j) (hw:w=r^k)
    (hzL:Lp≤z) (hvL:Lq≤v) (hwL:Lr≤w)
    (huz:z≤7*B/(A-B)) (huv:v≤3*(B*(z+1))/(A*z-B*(z+1)))
    (hbal:A*(z*v*w)=B*((z+1)*(v+1)*(w+1))) :
    zcv A B p q r Lp Lq Lr=true:=by
  have hv0:0<v:=by omega
  have hw0:0<w:=by omega
  unfold zcv
  apply List.any_eq_true.mpr
  refine ⟨z,?_,?_⟩
  · have hhi:z≤(if B*((Lq+1)*(Lr+1))<A*(Lq*Lr) then
          min (7*B/(A-B)) (B*((Lq+1)*(Lr+1))/(A*(Lq*Lr)-B*((Lq+1)*(Lr+1))))
          else 7*B/(A-B)):=by
      split
      · exact le_min huz (zdQ hv0 hw0 hvL hwL hbal ‹_›)
      · exact huz
    rw [hz] at hzL hhi ⊢
    exact zdx hp hzL hhi
  apply List.any_eq_true.mpr
  refine ⟨v,?_,?_⟩
  · have hlo:max Lq (z+1)≤v:=max_le hvL hzv
    rw [hv] at hlo huv ⊢
    exact zdx hq hlo huv
  let C:=A*z
  let N2:=(B*(z+1))*(v+1)
  have heq:C*v*w=N2*(w+1):=by
    simpa only [C,N2,Nat.mul_assoc] using hbal
  have hE:(C*v-N2)*w=N2:=by
    rw [Nat.sub_mul,heq,Nat.mul_add,Nat.mul_one]
    omega
  have hEpos:0<C*v-N2:=by
    have hn:0<N2:=Nat.mul_pos (Nat.mul_pos hb (Nat.succ_pos _)) (Nat.succ_pos _)
    by_contra hnE
    have hzero:C*v-N2=0:=by omega
    rw [hzero,Nat.zero_mul] at hE
    omega
  have hsolve:N2/(C*v-N2)=w:=by
    exact (congrArg (fun num:Nat => num / (C*v-N2)) hE.symm).trans
      (Nat.mul_div_cancel_left w hEpos)
  have hwcheck:r^(Nat.log r w)=w:=by rw [hw,Nat.log_pow hr]
  apply decide_eq_true
  change v<N2/(C*v-N2)∧Lr≤N2/(C*v-N2) ∧
    r^(Nat.log r (N2/(C*v-N2)))=N2/(C*v-N2)∧C*(v*(N2/(C*v-N2)))=N2*(N2/(C*v-N2)+1)
  rw [hsolve]
  exact ⟨hvw,hwL,hwcheck,Nat.mul_assoc C v w ▸ heq⟩
def zfY (C D z q r Lq Lr:Nat) : Bool:=
  (zcC q (max Lq (z+1)) (3*D/(C-D))).any fun v =>
      let N2:=D*(v+1)
      let E:=C*v-N2
      let w:=N2/E
      decide (v<w∧Lr≤w∧r^(Nat.log r w)=w∧C*(v*w)=N2*(w+1))
def zaH (A B p q r Lp Lq Lr:Nat) : Bool:=
  let coarse:=7*B/(A-B)
  let N:=B*((Lq+1)*(Lr+1))
  let M:=A*(Lq*Lr)
  let high:=if N<M then min coarse (N/(M-N)) else coarse
  (zcC p Lp high).any fun z =>
    let C:=A*z
    let D:=B*(z+1)
    zfY C D z q r Lq Lr || zfY C D z r q Lr Lq
theorem zoC {α:Type} (ls:List α) (f g:α→Bool) :
    (ls.any f || ls.any g)=ls.any (fun z => f z || g z):=by
  induction ls with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons]
    rw [← ih]
    ac_rfl
theorem zcO (A B p q r Lp Lq Lr:Nat) :
    (zcv A B p q r Lp Lq Lr || zcv A B p r q Lp Lr Lq) =
      zaH A B p q r Lp Lq Lr:=by
  unfold zcv zaH zfY
  rw [Nat.mul_comm Lr Lq,Nat.mul_comm (Lr+1) (Lq+1),zoC]
theorem zc2
    {z v w p q:Nat} (hzv:z<v) (hvw:v<w) (hp:2<p) (hpq:p<q)
    (h2:2∈({z,v,w} : Finset Nat).image Nat.minFac)
    (hP:p∈({z,v,w} : Finset Nat).image Nat.minFac)
    (hQ:q∈({z,v,w} : Finset Nat).image Nat.minFac) :
    ({z,v,w} : Finset Nat).image Nat.minFac={2,p,q}:=by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact h2
    · exact hP
    · exact hQ
  calc
    _≤({z,v,w} : Finset Nat).card:=Finset.card_image_le
    _=3:=by simp [hzv.ne,(hzv.trans hvw).ne,hvw.ne]
    _=({2,p,q} : Finset Nat).card:=by simp [hp.ne,(hp.trans hpq).ne,hpq.ne]
theorem zd1
    {z v w p q s:Nat} (hzv:z<v) (hvw:v<w)
    (hp:2<p) (hpq:p<q) (hqs:q< s)
    (h2:2∈({z,v,w} : Finset Nat).image Nat.minFac)
    (hP:p∈({z,v,w} : Finset Nat).image Nat.minFac)
    (hQ:q∈({z,v,w} : Finset Nat).image Nat.minFac)
    (hS:s∈({z,v,w} : Finset Nat).image Nat.minFac) : False:=by
  have ha:=zc2 hzv hvw hp hpq h2 hP hQ
  rw [ha] at hS
  have h2s:s≠2:=(hp.trans (hpq.trans hqs)).ne'
  simp [h2s,(hpq.trans hqs).ne',hqs.ne'] at hS
theorem zkl {a b c p q:Nat} (hab:a≠b) (hac:a≠c) (hbc:b≠c)
    (ha:a∈({2,p,q} : Finset Nat)) (hb:b∈({2,p,q} : Finset Nat))
    (hc:c∈({2,p,q} : Finset Nat)) :
    (a=2∧b=p∧c=q)∨(a=2∧b=q∧c=p) ∨
    (a=p∧b=2∧c=q)∨(a=p∧b=q∧c=2) ∨
    (a=q∧b=2∧c=p)∨(a=q∧b=p∧c=2):=by
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb hc
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> simp_all
theorem zhh {C D v w:Nat} (hD:0<D) (hv:0<v) (hvw:v≤w)
    (he:C*(v*w)=D*((v+1)*(w+1))) : v≤3*D/(C-D):=by
  have hw:0<w:=hv.trans_le hvw
  have hCD:D<C:=by
    by_contra hn
    have hc:=Nat.mul_le_mul_right (v*w) (Nat.le_of_not_gt hn)
    have hlt:v*w<(v+1)*(w+1):=
      (Nat.mul_le_mul_left _ (Nat.le_succ w)).trans_lt
        (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self v) (Nat.succ_pos w))
    exact (not_lt_of_ge hc) ((Nat.mul_lt_mul_of_pos_left hlt hD).trans_eq he.symm)
  have hcross:v*(w+1)≤(v+1)*w:=by
    rw [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    exact Nat.add_le_add_left hvw _
  have hmul:(C*v*v)*w≤(D*(v+1)*(v+1))*w:=by
    calc
      _=C*(v*w)*v:=by ring
      _=D*((v+1)*(w+1))*v:=by rw [he]
      _=(D*(v+1))*(v*(w+1)):=by ring
      _≤(D*(v+1))*((v+1)*w):=Nat.mul_le_mul_left _ hcross
      _=_:=by ring
  have hs:C*v*v≤D*(v+1)*(v+1):=Nat.le_of_mul_le_mul_right hmul hw
  have ht:(v+1)*(v+1)≤(v+3)*v:=by nlinarith
  have hvb:(C*v)*v≤(D*(v+3))*v:=hs.trans (by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left D ht)
  have hs':=Nat.le_of_mul_le_mul_right hvb hv
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hCD)).mpr
  rw [Nat.mul_comm v,Nat.sub_mul,Nat.sub_le_iff_le_add']
  rw [Nat.mul_add] at hs'
  simpa only [Nat.mul_comm D 3] using hs'
theorem zjp {u v:Nat} (h:Nat.Coprime u v) (hp:IsPrimePow u) :
    u.minFac≠v.minFac:=by
  intro he
  have hd:=Nat.dvd_gcd (Nat.minFac_dvd u) (he.symm ▸ Nat.minFac_dvd v)
  rw [h.gcd_eq_one] at hd
  exact (Nat.minFac_prime hp.ne_one).not_dvd_one hd
theorem zdX
    {x A B z v w p q:Nat} {used:Finset Nat}
    (h:zaa 3 x A B used [z,v,w]) (htwo:2∉used)
    (hp:2<p) (hpq:p<q) (hP:p∈B.primeFactors) (hQ:q∈B.primeFactors) :
    let L:=fun f => za4 f (max x (zas 3 A B f))
    (zaH A B 2 p q (L 2) (L p) (L q) || zaH A B p 2 q (L p) (L 2) (L q) ||
      zaH A B q 2 p (L q) (L 2) (L p))=true:=by
  let L:=fun f => za4 f (max x (zas 3 A B f))
  have hz:z∈[z,v,w]:=by simp
  have hv:v∈[z,v,w]:=by simp
  have hw:w∈[z,v,w]:=by simp
  have hzv:z<v:=(List.pairwise_cons.mp h.sorted).1 v (by simp)
  have hvw:v<w:=(List.pairwise_cons.mp (List.pairwise_cons.mp h.sorted).2).1 w (by simp)
  have hb (j:Nat) (hj:j∈B.primeFactors) : j∈({z,v,w} : Finset Nat).image Nat.minFac:=by
    obtain ⟨y,hy,hy',_⟩:=(mandatory_components_bound h.den_pos h.reduced
      h.prime_power h.coprime_components h.balance).2 j hj
    exact Finset.mem_image.mpr ⟨y,by simpa using hy,hy'⟩
  have ht:2∈({z,v,w} : Finset Nat).image Nat.minFac:=by
    obtain ⟨y,hy,hy',_⟩:=h.even_present.resolve_left htwo
    exact Finset.mem_image.mpr ⟨y,by simpa using hy,hy'⟩
  have hall:=zc2 hzv hvw hp hpq ht (hb p hP) (hb q hQ)
  have hval {y:Nat} (hy:y∈[z,v,w]) : y.minFac∈({2,p,q} : Finset Nat):=by
    rw [← hall]
    exact Finset.mem_image.mpr ⟨y,by simpa using hy,rfl⟩
  have hcop:=List.pairwise_cons.mp h.coprime_components
  have hnzv:=zjp (hcop.1 v (by simp)) (h.prime_power z hz)
  have hnzw:=zjp (hcop.1 w (by simp)) (h.prime_power z hz)
  have hnvw:=zjp ((List.pairwise_cons.mp hcop.2).1 w (by simp)) (h.prime_power v hv)
  obtain ⟨i,_,hi⟩:=eq_minFac_pow_of_isPrimePow (h.prime_power z hz)
  obtain ⟨j,_,hj⟩:=eq_minFac_pow_of_isPrimePow (h.prime_power v hv)
  obtain ⟨k,_,hk⟩:=eq_minFac_pow_of_isPrimePow (h.prime_power w hw)
  have hbal:A*(z*v*w)=B*((z+1)*(v+1)*(w+1)):=by
    simpa [List.prod_cons,Nat.mul_assoc] using h.balance
  have hzU:z≤7*B/(A-B):=by
    simpa [za9,Nat.mul_comm B 7] using (zb1 (r:=2) h)
  have hvU:v≤3*(B*(z+1))/(A*z-B*(z+1)):=by
    apply zhh (Nat.mul_pos h.den_pos (Nat.succ_pos _))
      (by omega:0<v) hvw.le
    simpa [Nat.mul_assoc] using hbal
  have hqf:zcv A B z.minFac v.minFac w.minFac (L z.minFac) (L v.minFac) (L w.minFac)=true:=
    zdY (Nat.minFac_prime (h.prime_power z hz).ne_one).one_lt
      (Nat.minFac_prime (h.prime_power v hv).ne_one).one_lt
      (Nat.minFac_prime (h.prime_power w hw).ne_one).one_lt
      h.den_pos hzv hvw hi hj hk
      (zcr h hz) (zcr h hv) (zcr h hw) hzU hvU hbal
  change (zaH A B 2 p q (L 2) (L p) (L q) || zaH A B p 2 q (L p) (L 2) (L q) ||
      zaH A B q 2 p (L q) (L 2) (L p))=true
  rw [← zcO,← zcO,← zcO]
  rcases zkl hnzv hnzw hnvw (hval hz) (hval hv) (hval hw) with
    ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
  all_goals rw [h1,h2,h3] at hqf; simp [hqf]
theorem zef {x A B p q:Nat} {used:Finset Nat} {xs:List Nat}
    (htwo:2∉used) (hp:2<p) (hpq:p<q) (hP:p∈B.primeFactors)
    (hQ:q∈B.primeFactors)
    (hcheck :
      let L:=fun f => za4 f (max x (zas 3 A B f))
      (zaH A B 2 p q (L 2) (L p) (L q) || zaH A B p 2 q (L p) (L 2) (L q) ||
        zaH A B q 2 p (L q) (L 2) (L p))=false) :
    ¬ zaa 3 x A B used xs:=by
  intro h
  obtain ⟨z,v,w,rfl⟩:=List.length_eq_three.mp h.length_eq
  have hc:=zdX h htwo hp hpq hP hQ
  dsimp only at hcheck hc
  exact Bool.false_ne_true (hcheck.symm.trans hc)
theorem zbL {x A B p q f:Nat} {used:Finset Nat} {xs:List Nat}
    (htwo:2∉used) (hp:2<p) (hpq:p<q) (hqf:q<f)
    (hP:p∈B.primeFactors) (hQ:q∈B.primeFactors) (hF:f∈B.primeFactors) :
    ¬ zaa 3 x A B used xs:=by
  intro h
  obtain ⟨z,v,w,rfl⟩:=List.length_eq_three.mp h.length_eq
  have hzv:z<v:=(List.pairwise_cons.mp h.sorted).1 v (by simp)
  have hvw:v<w:=(List.pairwise_cons.mp (List.pairwise_cons.mp h.sorted).2).1 w (by simp)
  have hb (j:Nat) (hj:j∈B.primeFactors) : j∈({z,v,w} : Finset Nat).image Nat.minFac:=by
    obtain ⟨y,hy,hy',_⟩:=(mandatory_components_bound h.den_pos h.reduced
      h.prime_power h.coprime_components h.balance).2 j hj
    exact Finset.mem_image.mpr ⟨y,by simpa using hy,hy'⟩
  have ht:2∈({z,v,w} : Finset Nat).image Nat.minFac:=by
    obtain ⟨y,hy,hy',_⟩:=h.even_present.resolve_left htwo
    exact Finset.mem_image.mpr ⟨y,by simpa using hy,hy'⟩
  exact zd1 hzv hvw hp hpq hqf ht (hb p hP) (hb q hQ) (hb f hF)
def zda (r x A B:Nat) (used:Finset Nat) (out:List Nat) : Prop:=
  ∀ xs,zaa r x A B used xs→xs.prod∈out
theorem zi4 {r x A B:Nat} {used:Finset Nat} {ys:List Nat}
    {out:Nat→List Nat}
    (hcover:∀ {y xs},zaa (r+1) x A B used (y :: xs)→y∈ys)
    (hchildren:∀ y∈ys,
      let g:=Nat.gcd (A*y) (B*(y+1))
      zda r (y+1) (A*y/g) (B*(y+1)/g) (insert y.minFac used) (out y)) :
    zda (r+1) x A B used (ys.flatMap (fun y => (out y).map (fun n => y*n))):=by
  intro xs hxs
  cases xs with
  | nil =>
    have h:=hxs.length_eq
    simp at h
  | cons y xs =>
    have hy:=hcover hxs
    have hc:=(hchildren y hy) xs (zaV hxs)
    exact List.mem_flatMap.mpr ⟨y,hy,List.mem_map.mpr ⟨xs.prod,hc,rfl⟩⟩
theorem zkM {x a b q:Nat} {used:Finset Nat} {xs:List Nat}
    (htwo:2∉used) (hp:q.Prime) (hq2:q≠2) (hd:q∣b) (hb:b≠0)
    (hcheck:zaL x a b q used=[]) :
    ¬ zaa 3 x a b used xs:=by
  intro h
  have hmem:=zaM h htwo (Nat.mem_primeFactors.mpr ⟨hp,hd,hb⟩) hq2
  rw [hcheck] at hmem
  exact List.not_mem_nil hmem
def zbK (x C D q:Nat) : Bool:=
  let lo:=Nat.clog q x
  let hi:=Nat.log q (zaA C D)+1
  (List.range' lo (hi-lo)).any fun m =>
    let v:=q^m
    let N:=D*(v+1)
    let E:=C*v-N
    decide (0<E∧N % E=0∧E*x≤N)
def zbS (x A B q:Nat) : Bool:=
  let lo:=Nat.clog 2 (max x (max 1024 (2^(padicValNat 2 B+2-padicValNat 2 A))))
  let hi:=Nat.log 2 (zaG A B)+1
  (List.range' lo (hi-lo)).any fun k =>
    let e:=2^k
    let g:=Nat.gcd (A*e) (B*(e+1))
    zbK x (A*e/g) (B*(e+1)/g) q
theorem zcP {x A B q:Nat} {xs:List Nat} {used:Finset Nat}
    (h:zaa 3 x A B used xs)
    (h2:2∉used) (hq:q∈B.primeFactors) (hq2:q≠2) :
    zbS x A B q=true:=by
  have hold:=zaM h h2 hq hq2
  unfold zaL at hold
  obtain ⟨k,hk,hk0⟩:=List.mem_flatMap.mp hold
  dsimp only at hk0
  split at hk0
  · rename_i hmin
    obtain ⟨m,hm,hm0⟩:=List.mem_filterMap.mp hk0
    split at hm0
    · rename_i hgood
      let g:=Nat.gcd (A*2^k) (B*(2^k+1))
      let C:=A*2^k/g
      let D:=B*(2^k+1)/g
      let v:=q^m
      let N:=D*(v+1)
      let E:=C*v-N
      let u:=N/E
      have heq:C*(v*u)=D*((v+1)*(u+1)):=hgood.2.2.1
      have hh:E*u=N:=by
        dsimp only [E,N]
        rw [Nat.sub_mul,Nat.mul_assoc C,heq,
          show D*((v+1)*(u+1))=D*(v+1)*u+D*(v+1) by ring,Nat.add_sub_cancel_left]
      have hD:0<D:=
        Nat.div_gcd_pos_of_pos_right (A*2^k) (Nat.mul_pos h.den_pos (Nat.succ_pos _))
      have hE:0<E:=by
        by_contra hn
        have hbad:E=0:=by omega
        rw [hbad,Nat.zero_mul] at hh
        exact (Nat.ne_of_gt (Nat.mul_pos hD (Nat.succ_pos v))) hh.symm
      have hmod:N%E=0:=
        Nat.dvd_iff_mod_eq_zero.mp ⟨u,hh.symm⟩
      have hxx:E*x≤N:=
        (Nat.mul_le_mul_left E hgood.2.1).trans_eq hh
      have hlk:=(Nat.clog_le_iff_le_pow Nat.prime_two.one_lt).mpr (max_le hmin.2 hmin.1)
      have huk:=List.mem_range.mp hk
      have hqgt:=(Nat.prime_of_mem_primeFactors hq).one_lt
      have hlm:=(Nat.clog_le_iff_le_pow hqgt).mpr hgood.1
      have hum:m<Nat.log q (zaA C D)+1:=List.mem_range.mp hm
      unfold zbS
      dsimp only
      refine List.any_eq_true.mpr ⟨k,List.mem_range'_1.mpr ⟨hlk,by omega⟩,?_⟩
      change zbK x C D q=true
      unfold zbK
      dsimp only
      exact List.any_eq_true.mpr ⟨m,List.mem_range'_1.mpr ⟨hlm,by omega⟩,decide_eq_true ⟨hE,hmod,hxx⟩⟩
    · contradiction
  · simp at hk0
theorem zdn {x A B q:Nat} {xs:List Nat} {used:Finset Nat}
    (h2:2∉used) (p:q.Prime) (hq2:q≠2) (hd:q∣B) (hb:B≠0)
    (check:zbS x A B q=false) :
    ¬ zaa 3 x A B used xs:=by
  intro h
  have hgood:=zcP h h2 (Nat.mem_primeFactors.mpr ⟨p,hd,hb⟩) hq2
  rw [check] at hgood
  contradiction
structure zem where
  x:Nat
  a:Nat
  b:Nat
  q:Nat
  old:List Nat
def zcg (s:zem) : Prop:=
  2∉s.old.toFinset∧2< s.q∧s.q.minFac=s.q∧s.q∣s.b ∧
  s.b≠0∧zbS s.x s.a s.b s.q=false
instance (s:zem) : Decidable (zcg s):=by
  unfold zcg
  infer_instance
theorem zdL (s:zem) (h:zcg s) (xs:List Nat) :
    ¬ zaa 3 s.x s.a s.b s.old.toFinset xs:=by
  obtain ⟨htwo,hq,hmin,hd,hb,hs⟩:=h
  exact zdn htwo (Nat.prime_def_minFac.mpr ⟨Nat.le_of_lt hq,hmin⟩) hq.ne' hd hb hs
structure zan where
  r:Nat
  x:Nat
  a:Nat
  b:Nat
  old:List Nat
  p:Nat
  q:Nat
  va:Nat
  vb:Nat
  vp:Nat
  vq:Nat
def zac (s:zan) : Prop:=
  2∉s.old.toFinset ∧
  if s.p=0 then zaP s.r s.x s.a s.b s.va s.vb
  else (2≤ s.p∧s.p.minFac=s.p)∧(2≤ s.q∧s.q.minFac=s.q) ∧
    zaN s.r s.x s.a s.b s.p s.q s.va s.vb s.vp s.vq
instance (s:zan) : Decidable (zac s):=by
  unfold zac
  infer_instance
theorem zb7 (s:zan) (h:zac s) (xs:List Nat) :
    ¬ zaa s.r s.x s.a s.b s.old.toFinset xs:=by
  obtain ⟨htwo,h0⟩:=h
  split at h0
  · exact zch htwo h0
  · obtain ⟨hp,hq,hw⟩:=h0
    exact zbm htwo (Nat.prime_def_minFac.mpr hp) (Nat.prime_def_minFac.mpr hq) hw
theorem zak {as bs:List zan}
    (ha:as.all (fun s => decide (zac s))=true)
    (hb:bs.all (fun s => decide (zac s))=true) :
    (as++bs).all (fun s => decide (zac s))=true:=by
  simp only [List.all_append,ha,hb,Bool.and_self]
structure zbT where
  x:Nat
  a:Nat
  b:Nat
  old:List Nat
  p:Nat
  q:Nat
  f:Nat
def zbE (b p:Nat) : Prop:=2≤p∧p.minFac=p∧p∣b
instance (b p:Nat) : Decidable (zbE b p):=by
  unfold zbE
  infer_instance
theorem zb9 {b p:Nat} (hb:b≠0) (h:zbE b p) :
    p∈b.primeFactors:=
  Nat.mem_primeFactors.mpr ⟨Nat.prime_def_minFac.mpr ⟨h.1,h.2.1⟩,h.2.2,hb⟩
def za3 (s:zbT) : Prop:=
  2∉s.old∧2< s.p∧s.p< s.q∧s.q< s.f ∧
  zbE s.b s.p∧zbE s.b s.q∧zbE s.b s.f
instance (s:zbT) : Decidable (za3 s):=by
  unfold za3
  infer_instance
theorem zdo (s:zbT)
    (hs:za3 s) : zda 3 s.x s.a s.b s.old.toFinset []:=by
  intro xs h
  obtain ⟨htwo,hp,hq,hf,dp,dq,df⟩:=hs
  have ht:2∉s.old.toFinset:=by simpa using htwo
  exact False.elim (zbL ht hp hq hf
    (zb9 h.den_pos.ne' dp) (zb9 h.den_pos.ne' dq)
    (zb9 h.den_pos.ne' df) h)
structure zbR where
  x:Nat
  a:Nat
  b:Nat
  old:List Nat
  p:Nat
  q:Nat
def zfG (s:zbR) : Bool:=
  let L:=fun f => za4 f (max s.x (zas 3 s.a s.b f))
  zaH s.a s.b 2 s.p s.q (L 2) (L s.p) (L s.q) ||
  zaH s.a s.b s.p 2 s.q (L s.p) (L 2) (L s.q) ||
  zaH s.a s.b s.q 2 s.p (L s.q) (L 2) (L s.p)
def zbd (s:zbR) : Prop:=
  2∉s.old∧2< s.p∧s.p< s.q∧s.p.minFac=s.p∧s.q.minFac=s.q ∧
  s.p∣s.b∧s.q∣s.b∧zfG s=false
instance (s:zbR) : Decidable (zbd s):=by
  unfold zbd
  infer_instance
theorem zdM (s:zbR)
    (hs:zbd s) : zda 3 s.x s.a s.b s.old.toFinset []:=by
  intro xs h
  obtain ⟨htwo,hp,hpq,mp,mq,dp,dq,hcheck⟩:=hs
  have ht:2∉s.old.toFinset:=by simpa using htwo
  exact False.elim (zef ht hp hpq (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_def_minFac.mpr ⟨by omega,mp⟩,dp,h.den_pos.ne'⟩) (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_def_minFac.mpr ⟨by omega,mq⟩,dq,h.den_pos.ne'⟩) hcheck h)
def zb3 (s:CoverageKey) (out:List Nat) : Prop:=zda s.r s.x s.a s.b s.used out
inductive zaR (read:Nat→Option (CoverageKey × List Nat))
    (i:Nat) (s:CoverageKey) (out:List Nat) : Prop
  | leaf:zb3 s out→zaR read i s out
  | split (r:Nat) (edges:List (Nat × Nat)) (hr:s.r=r+1)
      (hheads:∀ {y xs},zaa (r+1) s.x s.a s.b s.used (y::xs)→y∈edges.map Prod.fst)
      (hlink:zdz read i s out edges) : zaR read i s out
theorem zcZ (read:Nat→Option (CoverageKey × List Nat))
    (zbq:∀ i s v,read i=some (s,v)→zaR read i s v)
    (i:Nat) (s:CoverageKey) (v:List Nat) (hi:read i=some (s,v)) :
    zb3 s v:=by
  induction i using Nat.strong_induction_on generalizing s v with
  | h i ih =>
    rcases zbq i s v hi with hc | ⟨r,edges,hr,hheads,hlink⟩
    · exact hc
    · obtain ⟨hlinks,hout⟩:=hlink
      intro xs hs
      cases xs with
      | nil =>
        have hlen:=hs.length_eq
        rw [hr] at hlen
        simp at hlen
      | cons y ys =>
        have hv:zaa (r+1) s.x s.a s.b s.used (y::ys):=by simpa only [hr] using hs
        obtain ⟨e,hem,he⟩:=List.mem_map.mp (hheads hv)
        obtain ⟨hj,c,w,hw,hc⟩:=hlinks e hem
        have hsub:=ih e.2 hj c w hw
        subst c
        change zda (s.r-1) (e.1+1)
          (s.a*e.1/Nat.gcd (s.a*e.1) (s.b*(e.1+1)))
          (s.b*(e.1+1)/Nat.gcd (s.a*e.1) (s.b*(e.1+1)))
          (insert e.1.minFac s.used) w at hsub
        rw [hr,Nat.add_sub_cancel,he] at hsub
        have hzmem:=hsub ys (zaV (r:=r) hv)
        rw [hout]
        refine List.mem_flatMap.mpr ⟨e,hem,?_⟩
        simp only [zkt,hw]
        exact List.mem_map.mpr ⟨ys.prod,hzmem,by simp [he]⟩
def need1 (z:Nat) : Nat:=if z=2 then 32768 else z
theorem zom (xs:List Nat) : ¬ zaa 4 68 41585225 41013248 {3,5,7,11,13,37,61,67} xs:=by
  have hva:=zal Nat.prime_two (by decide:41585225≠0) (by decide:zaE 2 41585225 0)
  have hvb:=zal Nat.prime_two (by decide:41013248≠0) (by decide:zaE 2 41013248 12)
  have f2:(41013248:Nat).factorization 2=12:=(Nat.factorization_def _ Nat.prime_two).trans hvb
  have h17:(17:Nat).Prime:=by decide
  have h19:(19:Nat).Prime:=by decide
  have h31:(31:Nat).Prime:=by decide
  have f17:(41013248:Nat).factorization 17=1:=
    (Nat.factorization_def _ h17).trans (zal h17 (by decide) (by decide))
  have f19:(41013248:Nat).factorization 19=1:=
    (Nat.factorization_def _ h19).trans (zal h19 (by decide) (by decide))
  have f31:(41013248:Nat).factorization 31=1:=
    (Nat.factorization_def _ h31).trans (zal h31 (by decide) (by decide))
  refine zaS {2,17,19,31} need1 (by decide) ?_ ?_ (by decide +kernel)
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl,by decide⟩
    · exact Or.inr ⟨h17,by decide⟩
    · exact Or.inr ⟨h19,by decide⟩
    · exact Or.inr ⟨h31,by decide⟩
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · simp [need1,zas,hva,hvb,f2]
    · simp [need1,zas,f17]
    · simp [need1,zas,f19]
    · simp [need1,zas,f31]
def need2 (z:Nat) : Nat:=if z=2 then 65536 else z
theorem zol (xs:List Nat) : ¬ zaa 5 68 11104379 10792960 {3,7,11,13,19,61,67} xs:=by
  have hva:=zal Nat.prime_two (by decide:11104379≠0) (by decide:zaE 2 11104379 0)
  have hvb:=zal Nat.prime_two (by decide:10792960≠0) (by decide:zaE 2 10792960 12)
  have f2:(10792960:Nat).factorization 2=12:=(Nat.factorization_def _ Nat.prime_two).trans hvb
  have h5:(5:Nat).Prime:=by decide
  have h17:(17:Nat).Prime:=by decide
  have h31:(31:Nat).Prime:=by decide
  have f5:(10792960:Nat).factorization 5=1:=
    (Nat.factorization_def _ h5).trans (zal h5 (by decide) (by decide))
  have f17:(10792960:Nat).factorization 17=1:=
    (Nat.factorization_def _ h17).trans (zal h17 (by decide) (by decide))
  have f31:(10792960:Nat).factorization 31=1:=
    (Nat.factorization_def _ h31).trans (zal h31 (by decide) (by decide))
  refine zaS {2,5,17,31} need2 (by decide) ?_ ?_ (by decide +kernel)
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl,by decide⟩
    · exact Or.inr ⟨h5,by decide⟩
    · exact Or.inr ⟨h17,by decide⟩
    · exact Or.inr ⟨h31,by decide⟩
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · simp [need2,zas,hva,hvb,f2]
    · simp [need2,zas,f5]
    · simp [need2,zas,f17]
    · simp [need2,zas,f31]
def need3 (z:Nat) : Nat:=if z=2 then 65536 else z
theorem zok (xs:List Nat) : ¬ zaa 4 150 47295313 46981120 {3,7,11,13,19,43,61,73} xs:=by
  have hva:=zal Nat.prime_two (by decide:47295313≠0) (by decide:zaE 2 47295313 0)
  have hvb:=zal Nat.prime_two (by decide:46981120≠0) (by decide:zaE 2 46981120 13)
  have f2:(46981120:Nat).factorization 2=13:=(Nat.factorization_def _ Nat.prime_two).trans hvb
  have h5:(5:Nat).Prime:=by decide
  have h31:(31:Nat).Prime:=by decide
  have h37:(37:Nat).Prime:=by decide
  have f5:(46981120:Nat).factorization 5=1:=
    (Nat.factorization_def _ h5).trans (zal h5 (by decide) (by decide))
  have f31:(46981120:Nat).factorization 31=1:=
    (Nat.factorization_def _ h31).trans (zal h31 (by decide) (by decide))
  have f37:(46981120:Nat).factorization 37=1:=
    (Nat.factorization_def _ h37).trans (zal h37 (by decide) (by decide))
  refine zaS {2,5,31,37} need3 (by decide) ?_ ?_ (by decide +kernel)
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl,by decide⟩
    · exact Or.inr ⟨h5,by decide⟩
    · exact Or.inr ⟨h31,by decide⟩
    · exact Or.inr ⟨h37,by decide⟩
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · simp [need3,zas,hva,hvb,f2]
    · simp [need3,zas,f5]
    · simp [need3,zas,f31]
    · simp [need3,zas,f37]
def need4 (z:Nat) : Nat:=if z=2 then 131072 else z
theorem zoj (xs:List Nat) : ¬ zaa 4 126 51947311 51527680 {3,7,11,13,19,43,67,73} xs:=by
  have hva:=zal Nat.prime_two (by decide:51947311≠0) (by decide:zaE 2 51947311 0)
  have hvb:=zal Nat.prime_two (by decide:51527680≠0) (by decide:zaE 2 51527680 14)
  have f2:(51527680:Nat).factorization 2=14:=(Nat.factorization_def _ Nat.prime_two).trans hvb
  have h5:(5:Nat).Prime:=by decide
  have h17:(17:Nat).Prime:=by decide
  have h37:(37:Nat).Prime:=by decide
  have f5:(51527680:Nat).factorization 5=1:=
    (Nat.factorization_def _ h5).trans (zal h5 (by decide) (by decide))
  have f17:(51527680:Nat).factorization 17=1:=
    (Nat.factorization_def _ h17).trans (zal h17 (by decide) (by decide))
  have f37:(51527680:Nat).factorization 37=1:=
    (Nat.factorization_def _ h37).trans (zal h37 (by decide) (by decide))
  refine zaS {2,5,17,37} need4 (by decide) ?_ ?_ (by decide +kernel)
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl,by decide⟩
    · exact Or.inr ⟨h5,by decide⟩
    · exact Or.inr ⟨h17,by decide⟩
    · exact Or.inr ⟨h37,by decide⟩
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · simp [need4,zas,hva,hvb,f2]
    · simp [need4,zas,f5]
    · simp [need4,zas,f17]
    · simp [need4,zas,f37]
theorem zjm (xs:List Nat) : ¬ zaa 4 74 47295313 46981120 ([3,7,11,13,19,43,61,73] : List Nat).toFinset xs:=by
  intro h
  cases xs with
  | nil => simpa using h.length_eq
  | cons y ys =>
    have hh:=zbA (r:=2) h (cut:=150) (by decide)
      (by change ¬ zaa 4 150 47295313 46981120 {3,7,11,13,19,43,61,73} (y::ys); exact zok _)
      (by decide) (by decide +kernel) (by decide +kernel)
    have hnil:(List.range' (zay 74 47295313 46981120)
        (150 - zay 74 47295313 46981120)).filter
        (zbz 4 74 47295313 46981120 [3,7,11,13,19,43,61,73])=[]:=by decide +kernel
    rw [hnil] at hh
    exact List.not_mem_nil hh
theorem zjl (xs:List Nat) : ¬ zaa 4 74 51947311 51527680 ([3,7,11,13,19,43,67,73] : List Nat).toFinset xs:=by
  intro h
  cases xs with
  | nil => simpa using h.length_eq
  | cons y ys =>
    have hh:=zbA (r:=2) h (cut:=126) (by decide)
      (by change ¬ zaa 4 126 51947311 51527680 {3,7,11,13,19,43,67,73} (y::ys); exact zoj _)
      (by decide) (by decide +kernel) (by decide +kernel)
    have hnil:(List.range' (zay 74 51947311 51527680)
        (126 - zay 74 51947311 51527680)).filter
        (zbz 4 74 51947311 51527680 [3,7,11,13,19,43,67,73])=[]:=by decide +kernel
    rw [hnil] at hh
    exact List.not_mem_nil hh
def zdl:zaQ:=
  ⟨2,2162,354449381,354222080,[3,7,11,13,19,31,37,2161],2162,2210,23,47,0,16,1,1,[2179,2209]⟩
theorem zds:zaI zdl:=by decide +kernel
theorem zd7 :
    zda 4 2162 354449381 354222080 ([3,7,11,13,19,31,37,2161] : List Nat).toFinset []:=by
  have hh {y:Nat} {xs:List Nat}
      (h:zaa 4 2162 354449381 354222080
        ([3,7,11,13,19,31,37,2161] : List Nat).toFinset (y::xs)) : y∈[2179,2209]:=by
    exact zbo zdl zds h
  have hc:∀ y∈([2179,2209] : List Nat),
      let g:=Nat.gcd (354449381*y) (354222080*(y+1))
      zda 3 (y+1) (354449381*y/g) (354222080*(y+1)/g)
        (insert y.minFac ([3,7,11,13,19,31,37,2161] : List Nat).toFinset) []:=by
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · dsimp only
      intro xs h
      exact False.elim (zbL (p:=5) (q:=23) (f:=47)
        (by decide +kernel) (by decide) (by decide) (by decide)
        (Nat.mem_primeFactors.mpr ⟨by decide,by decide +kernel,by decide +kernel⟩)
        (Nat.mem_primeFactors.mpr ⟨by decide,by decide +kernel,by decide +kernel⟩)
        (Nat.mem_primeFactors.mpr ⟨by decide,by decide +kernel,by decide +kernel⟩) h)
    · dsimp only
      intro xs h
      exact False.elim (zbL (p:=5) (q:=17) (f:=23)
        (by decide +kernel) (by decide) (by decide) (by decide)
        (Nat.mem_primeFactors.mpr ⟨by decide,by decide +kernel,by decide +kernel⟩)
        (Nat.mem_primeFactors.mpr ⟨by decide,by decide +kernel,by decide +kernel⟩)
        (Nat.mem_primeFactors.mpr ⟨by decide,by decide +kernel,by decide +kernel⟩) h)
  simpa using (zi4 (r:=3) (out:=fun _ => []) hh hc)
theorem zit (xs:List Nat) :
    ¬ zaa 4 908 148767047 148766720 {3,7,11,13,19,31,37,907} xs:=
  zc3 Erdos1052Four.zbq xs
theorem zfJ (xs:List Nat) :
    ¬ zaa 3 110 2426885 2424832 {3,5,7,11,13,31,61,73,109} xs:=
  zkM (q:=37) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
structure za2 where
  key:KeyAndOut
  valid:zb3 key.proofView.1 []
def zhc:za2 where
  key:=⟨4,68,41585225,41013248,[3,5,7,11,13,37,61,67],[]⟩
  valid:=by
    intro xs h
    change zaa 4 68 41585225 41013248 ([3,5,7,11,13,37,61,67] : List Nat).toFinset xs at h
    have hu:([3,5,7,11,13,37,61,67] : List Nat).toFinset=({3,5,7,11,13,37,61,67} : Finset Nat):=by decide +kernel
    rw [hu] at h
    exact False.elim (zom xs h)
def zhb:za2 where
  key:=⟨5,68,11104379,10792960,[3,7,11,13,19,61,67],[]⟩
  valid:=by
    intro xs h
    change zaa 5 68 11104379 10792960 ([3,7,11,13,19,61,67] : List Nat).toFinset xs at h
    have hu:([3,7,11,13,19,61,67] : List Nat).toFinset=({3,7,11,13,19,61,67} : Finset Nat):=by decide +kernel
    rw [hu] at h
    exact False.elim (zol xs h)
def zha:za2 where
  key:=⟨4,74,47295313,46981120,[3,7,11,13,19,43,61,73],[]⟩
  valid:=by
    intro xs h
    change zaa 4 74 47295313 46981120 ([3,7,11,13,19,43,61,73] : List Nat).toFinset xs at h
    exact False.elim (zjm xs h)
def zg9:za2 where
  key:=⟨4,74,51947311,51527680,[3,7,11,13,19,43,67,73],[]⟩
  valid:=by
    intro xs h
    change zaa 4 74 51947311 51527680 ([3,7,11,13,19,43,67,73] : List Nat).toFinset xs at h
    exact False.elim (zjl xs h)
def zg8:za2 where
  key:=⟨4,2162,354449381,354222080,[3,7,11,13,19,31,37,2161],[]⟩
  valid:=zd7
def zg7:za2 where
  key:=⟨4,908,148767047,148766720,[3,7,11,13,19,31,37,907],[]⟩
  valid:=by
    intro xs h
    change zaa 4 908 148767047 148766720 ([3,7,11,13,19,31,37,907] : List Nat).toFinset xs at h
    have hu:([3,7,11,13,19,31,37,907] : List Nat).toFinset=({3,7,11,13,19,31,37,907} : Finset Nat):=by decide +kernel
    rw [hu] at h
    exact False.elim (zit xs h)
def zg6:za2 where
  key:=⟨3,110,2426885,2424832,[3,5,7,11,13,31,61,73,109],[]⟩
  valid:=by
    intro xs h
    change zaa 3 110 2426885 2424832 ([3,5,7,11,13,31,61,73,109] : List Nat).toFinset xs at h
    have hu:([3,5,7,11,13,31,61,73,109] : List Nat).toFinset=({3,5,7,11,13,31,61,73,109} : Finset Nat):=by decide +kernel
    rw [hu] at h
    exact False.elim (zfJ xs h)
inductive za8 where
  | empty:zaQ→za8
  | capacity:zan→za8
  | oddOne:zem→za8
  | oddTwo:zbR→za8
  | oddThree:zbT→za8
  | proved:za2→za8
def zfV:za8→KeyAndOut
  | .empty row => zdc row
  | .capacity s => ⟨s.r,s.x,s.a,s.b,s.old,[]⟩
  | .oddOne s => ⟨3,s.x,s.a,s.b,s.old,[]⟩
  | .oddTwo s => ⟨3,s.x,s.a,s.b,s.old,[]⟩
  | .oddThree s => ⟨3,s.x,s.a,s.b,s.old,[]⟩
  | .proved p => p.key
def ze8:za8→Bool
  | .empty row => decide (zaI row) && decide (row.heads=[])
  | .capacity s => decide (zac s)
  | .oddOne s => decide (zcg s)
  | .oddTwo s => decide (zbd s)
  | .oddThree s => decide (za3 s)
  | .proved _ => true
theorem zd6 (t:za8) (h:ze8 t=true) :
    zb3 (zfV t).proofView.1 []:=by
  cases t with
  | empty row =>
    have h':=Bool.and_eq_true_iff.mp h
    have hc:zaI row:=of_decide_eq_true h'.1
    have he:row.heads=[]:=of_decide_eq_true h'.2
    intro xs hv
    cases xs with
    | nil =>
      have hm:=hv.length_eq
      change 0=row.r+2 at hm
      omega
    | cons y ys =>
      have hh:=zbo row hc hv
      rw [he] at hh
      exact False.elim (List.not_mem_nil hh)
  | capacity row =>
    intro xs hv
    exact False.elim (zb7 row (of_decide_eq_true h) xs hv)
  | oddOne row =>
    intro xs hv
    exact False.elim (zdL row (of_decide_eq_true h) xs hv)
  | oddTwo row => exact zdM row (of_decide_eq_true h)
  | oddThree row => exact zdo row (of_decide_eq_true h)
  | proved p => exact p.valid
inductive zaK where
  | split:zaQ→List (Nat×Nat)→zaK
  | terminal:za8→zaK
def zfP (read:Nat→Option KeyAndOut) (i:Nat) (raw:KeyAndOut) : zaK→Bool
  | .split row es =>
    zea read i es && zcL raw (zdc row) &&
      decide (row.heads=es.map Prod.fst) && decide (zaI row)
  | .terminal td =>
    zcL raw (zfV td) && decide (raw.out=[]) && ze8 td
theorem zg5 {read:Nat→Option KeyAndOut} {i:Nat} {raw:KeyAndOut}
    {tag:zaK} (hr:read i=some raw) (hc:zfP read i raw tag=true) :
    zaR (za1 read) i raw.proofView.1 raw.out:=by
  cases tag with
  | split row es =>
    simp only [zfP,Bool.and_eq_true,and_assoc] at hc
    obtain ⟨hl,hk,hh,he⟩:=hc
    have hb:=zdT hr hl hk (of_decide_eq_true hh) (of_decide_eq_true he)
    have hR:raw.proofView.1.r=row.r+2:=congrArg CoverageKey.r (zbO hk)
    refine .split (row.r+1) es hR ?_ hb.2
    intro y xs hv
    exact hb.1 (by simpa only [hR] using hv)
  | terminal td =>
    simp only [zfP,Bool.and_eq_true,and_assoc] at hc
    obtain ⟨hk,ho,ht⟩:=hc
    have hout:raw.out=[]:=of_decide_eq_true ho
    apply zaR.leaf
    rw [zbO hk,hout]
    exact zd6 td ht
def zaB (read:Nat→Option KeyAndOut) (tags:Nat→Option zaK)
    (i:Nat) (raw:KeyAndOut) : Bool:=
  match tags i with
  | none => false
  | some t => zfP read i raw t
theorem zd4 {read:Nat→Option KeyAndOut} {tags:Nat→Option zaK}
    {i:Nat} {raw:KeyAndOut} (hr:read i=some raw)
    (h:zaB read tags i raw=true) :
    zaR (za1 read) i raw.proofView.1 raw.out:=by
  unfold zaB at h
  split at h
  · contradiction
  · exact zg5 hr h
def vn (fuel c mul acc:Nat) : Nat × Nat:=
  match fuel with
  | 0 => (acc,c)
  | fuel+1 =>
    let b:=c % 256
    let d:=acc+(b%128)*mul
    if b<128 then (d,c/256) else vn fuel (c/256) (128*mul) d
def vs:Nat→Nat→List Nat × Nat
  | 0,c => ([],c)
  | n+1,c =>
    let (a,t):=vn 16 c 1 0
    let (as,u):=vs n t
    (a::as,u)
structure ewK where
  size:Nat
  offset:Nat
  payload:Nat
structure zfT where
  cut:Nat
  p:Nat
  q:Nat
  va:Nat
  vb:Nat
  vp:Nat
  vq:Nat
inductive zcF where
  | split:zfT→List (Nat×Nat)→zcF
  | empty:zfT→zcF
  | capacity:Nat→Nat→Nat→Nat→Nat→Nat→zcF
  | oddOne:Nat→zcF
  | oddTwo:Nat→Nat→zcF
  | oddThree:Nat→Nat→Nat→zcF
  | proved:za2→zcF
def zf7 (raw:KeyAndOut) (p:zfT) (heads:List Nat) : zaQ:=
  ⟨raw.r-2,raw.x,raw.a,raw.b,raw.old,zay raw.x raw.a raw.b,
   p.cut,p.p,p.q,p.va,p.vb,p.vp,p.vq,heads⟩
def zaT (raw:KeyAndOut) : zcF→zaK
  | .split p es => .split (zf7 raw p (es.map Prod.fst)) es
  | .empty p => .terminal (.empty (zf7 raw p []))
  | .capacity p q va vb vp vq => .terminal (.capacity ⟨raw.r,raw.x,raw.a,raw.b,raw.old,p,q,va,vb,vp,vq⟩)
  | .oddOne q => .terminal (.oddOne ⟨raw.x,raw.a,raw.b,q,raw.old⟩)
  | .oddTwo p q => .terminal (.oddTwo ⟨raw.x,raw.a,raw.b,raw.old,p,q⟩)
  | .oddThree p q f => .terminal (.oddThree ⟨raw.x,raw.a,raw.b,raw.old,p,q,f⟩)
  | .proved t => .terminal (.proved t)
structure zau where
  read:Nat→Option KeyAndOut
  proof:∀ i raw,read i=some raw→zb3 raw.proofView.1 raw.out
instance (s:zc7) (y:ℕ) : Decidable (zfR s y):=
  inferInstanceAs (Decidable (_∧_∧_∧_))
instance (p n e:Nat) : Decidable (zaE p n e):=by
  unfold zaE
  infer_instance
instance (r x A B va vb:Nat) : Decidable (zaP r x A B va vb):=by
  unfold zaP
  infer_instance
instance (r x A B p q va vb vp vq:Nat) :
    Decidable (zaX r x A B p q va vb vp vq):=by
  unfold zaX
  infer_instance
instance (r x A B p q va vb vp vq:Nat) :
    Decidable (zaN r x A B p q va vb vp vq):=by
  unfold zaN
  infer_instance
instance (s:zaQ) : Decidable (zbX s):=by
  unfold zbX
  infer_instance
instance (s:zaQ) : Decidable (zaI s):=by
  unfold zaI
  infer_instance
def zae (read:Nat→Option KeyAndOut) (t:zaq) : Bool:=
  match read t.i with
  | none => false
  | some raw =>
    zea read t.i t.edges && zcL raw (zdc t.row) &&
      decide (t.row.heads=t.edges.map Prod.fst)
theorem zcH {read:Nat→Option KeyAndOut}
    {t:zaq} (h:zae read t=true) (he:zaI t.row) :
    ∃ raw:KeyAndOut,read t.i=some raw ∧
      zgY raw.proofView.1 t.edges ∧
      zdz (za1 read) t.i raw.proofView.1 raw.out t.edges:=by
  unfold zae at h
  cases hr:read t.i with
  | none =>
    rw [hr] at h
    contradiction
  | some raw =>
    rw [hr] at h
    simp only [Bool.and_eq_true,and_assoc] at h
    obtain ⟨hc,hk,hh⟩:=h
    exact ⟨raw,rfl,zdT hr hc hk (of_decide_eq_true hh) he⟩
def zcU (a b y p:Nat) : Prop:=
  1<p∧p % 2=1∧Nat.Coprime p (a*y)∧p∣b*(y+1)
instance (a b y p:Nat) : Decidable (zcU a b y p):=by
  unfold zcU
  infer_instance
structure zcT where
  y:Nat
  p:Nat
  q:Nat
  f:Nat
  deriving DecidableEq
def zdk (a b:Nat) (r:zcT) : Prop:=
  zcU a b r.y r.p∧zcU a b r.y r.q∧zcU a b r.y r.f ∧
  Nat.Coprime r.p r.q∧Nat.Coprime r.p r.f∧Nat.Coprime r.q r.f
instance (a b:Nat) (r:zcT) : Decidable (zdk a b r):=by
  unfold zdk
  infer_instance
def readV:Nat→Nat→Nat × Nat
  | 0,c => (0,c)
  | fuel+1,c =>
    let b:=c % 256
    let tail:=c / 256
    if b<128 then (b,tail) else
      let v:=readV fuel tail
      ((b%128)+128*v.1,v.2)
theorem zhj {a b y p:Nat} (h:zcU a b y p) :
    p∣b*(y+1) / Nat.gcd (a*y) (b*(y+1)):=by
  let g:=Nat.gcd (a*y) (b*(y+1))
  let D:=b*(y+1)
  have hc:Nat.Coprime p g:=Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left _ _) h.2.2.1
  have hd:D/g*g=D:=Nat.div_mul_cancel (Nat.gcd_dvd_right (a*y) D)
  exact hc.dvd_of_dvd_mul_right (hd.symm ▸ h.2.2.2)
theorem zdB {a b y p:Nat} (h:zcU a b y p) : 2≠p.minFac:=by
  intro he
  have hd:2∣p:=he.symm ▸ Nat.minFac_dvd p
  have hz:=Nat.dvd_iff_mod_eq_zero.mp hd
  rw [h.2.1] at hz
  contradiction
theorem zdC {a b y p:Nat} (hb:0<b) (h:zcU a b y p) :
    p.minFac∈(b*(y+1) / Nat.gcd (a*y) (b*(y+1))).primeFactors:=by
  have hg:=Nat.div_gcd_pos_of_pos_right (a*y) (Nat.mul_pos hb (Nat.succ_pos y))
  exact Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (Nat.ne_of_gt h.1),
    dvd_trans (Nat.minFac_dvd p) (zhj h),hg.ne'⟩
theorem zdA {u v:Nat} (hu:1<u) (h:Nat.Coprime u v) : u.minFac≠v.minFac:=by
  intro he
  have hd:=Nat.dvd_gcd (Nat.minFac_dvd u) (he.symm ▸ Nat.minFac_dvd v)
  rw [h.gcd_eq_one] at hd
  exact (Nat.minFac_prime (Nat.ne_of_gt hu)).not_dvd_one hd
theorem zcQ {x A B p q f:Nat} {used:Finset Nat} {xs:List Nat}
    (htwo:2∉used) (hp:2≠p) (hq:2≠q) (hf:2≠f)
    (hpq:p≠q) (hpf:p≠f) (hqf:q≠f)
    (hP:p∈B.primeFactors) (hQ:q∈B.primeFactors) (hF:f∈B.primeFactors) :
    ¬ zaa 3 x A B used xs:=by
  intro h
  obtain ⟨z,v,w,rfl⟩:=List.length_eq_three.mp h.length_eq
  have hzv:z<v:=(List.pairwise_cons.mp h.sorted).1 v (by simp)
  have hvw:v<w:=(List.pairwise_cons.mp (List.pairwise_cons.mp h.sorted).2).1 w (by simp)
  have hb (j:Nat) (hj:j∈B.primeFactors) : j∈({z,v,w} : Finset Nat).image Nat.minFac:=by
    obtain ⟨y,hy,hy',_⟩:=(mandatory_components_bound h.den_pos h.reduced
      h.prime_power h.coprime_components h.balance).2 j hj
    exact Finset.mem_image.mpr ⟨y,by simpa using hy,hy'⟩
  have ht:2∈({z,v,w} : Finset Nat).image Nat.minFac:=by
    obtain ⟨y,hy,hy',_⟩:=h.even_present.resolve_left htwo
    exact Finset.mem_image.mpr ⟨y,by simpa using hy,hy'⟩
  have hsub:({2,p,q,f} : Finset Nat) ⊆ ({z,v,w} : Finset Nat).image Nat.minFac:=by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact ht
    · exact hb _ hP
    · exact hb _ hQ
    · exact hb _ hF
  have hcard:=(Finset.card_le_card hsub).trans Finset.card_image_le
  have hs:({2,p,q,f} : Finset Nat).card=4:=by simp [hp,hq,hf,hpq,hpf,hqf]
  have hs' : ({z,v,w} : Finset Nat).card=3:=by simp [hzv.ne,(hzv.trans hvw).ne,hvw.ne]
  omega
def zba:Nat→List Nat→List Nat→Bool
  | _,[],_ => true
  | 0,_ :: _,_ => false
  | _+1,_ :: _,[] => false
  | n+1,x :: xs,y :: ys =>
    if x=y then zba n xs (y::ys)
    else if y<x then zba n (x::xs) ys else false
theorem zeq {k:Nat} {xs ys:List Nat} (h:zba k xs ys=true) :
     ∀ x∈xs,x∈ys:=by
  induction k generalizing xs ys with
  | zero =>
    cases xs with
    | nil => simp
    | cons x xs => simp [zba] at h
  | succ k ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      cases ys with
      | nil => simp [zba] at h
      | cons y ys =>
        by_cases he:x=y
        · subst y
          have ht:zba k xs (x::ys)=true:=by simpa [zba] using h
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          · exact ih ht _ hz
        · by_cases hl:y<x
          · have ht:zba k (x::xs) ys=true:=by simpa [zba,he,hl] using h
            intro z hz
            exact List.mem_cons_of_mem _ (ih ht _ hz)
          · simp [zba,he,hl] at h
def zdV:List Nat:=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83]
theorem zer :
    ∀ d:Fin 89,d.val.Prime→d.val∈zdV:=by decide +kernel
def zaF (p:Nat) : Bool:=
  decide (1<p∧p≤88^2) && zdV.all (fun d => decide (d*d > p∨¬ d∣p))
theorem zkJ {p:Nat} (h:zaF p=true) : p.Prime:=by
  obtain ⟨hl,hd⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨hp0,hpHi⟩:=of_decide_eq_true hl
  by_contra hn
  have hs:=Nat.minFac_sq_le_self (Nat.zero_lt_of_lt hp0) hn
  have hhi:p.minFac≤88:=by
    by_contra hgt
    exact (not_lt_of_ge (hs.trans hpHi))
      (Nat.pow_lt_pow_left (Nat.lt_of_not_ge hgt) (by decide:(2:Nat)≠0))
  have hm:p.minFac∈zdV:=
    zer ⟨p.minFac,Nat.lt_succ_of_le hhi⟩ (Nat.minFac_prime hp0.ne')
  rcases of_decide_eq_true (List.all_eq_true.mp hd _ hm) with hlarge | hdiv
  · exact (not_lt_of_ge hs) (by simpa only [pow_two] using hlarge)
  · exact hdiv (Nat.minFac_dvd p)
def L0:List Nat:=[5,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]
theorem zoa:L0.all zaF=true:=by decide +kernel
def L16:List Nat:=[79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157]
theorem znw:L16.all zaF=true:=by decide +kernel
def L32:List Nat:=[163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241]
theorem znv:L32.all zaF=true:=by decide +kernel
def L48:List Nat:=[251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347]
theorem znu:L48.all zaF=true:=by decide +kernel
def L64:List Nat:=[349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439]
theorem znt:L64.all zaF=true:=by decide +kernel
def L80:List Nat:=[449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557]
theorem zns:L80.all zaF=true:=by decide +kernel
def L96:List Nat:=[563,569,571,577,587,593,599,601,607,613,617,619,631,647,653,661]
theorem znr:L96.all zaF=true:=by decide +kernel
def L112:List Nat:=[677,683,691,701,719,727,739,743,751,757,769,797,809,811,821,827]
theorem zma:L112.all zaF=true:=by decide +kernel
def L128:List Nat:=[829,839,853,857,859,863,877,887,911,919,937,941,967,977,983,991]
theorem zl9:L128.all zaF=true:=by decide +kernel
def L144:List Nat:=[997,1009,1013,1021,1033,1039,1061,1069,1091,1151,1163,1171,1181,1229,1237,1259]
theorem zl8:L144.all zaF=true:=by decide +kernel
def L160:List Nat:=[1277,1279,1283,1289,1297,1301,1307,1321,1361,1367,1373,1381,1399,1423,1429,1439]
theorem zl7:L160.all zaF=true:=by decide +kernel
def L176:List Nat:=[1459,1481,1483,1487,1493,1511,1523,1531,1543,1549,1553,1607,1609,1613,1621,1627]
theorem zl6:L176.all zaF=true:=by decide +kernel
def L192:List Nat:=[1637,1657,1699,1721,1741,1759,1801,1811,1861,1867,1873,1877,1879,1901,1931,1951]
theorem zl5:L192.all zaF=true:=by decide +kernel
def L208:List Nat:=[2003,2011,2029,2089,2111,2131,2137,2141,2179,2221,2243,2267,2273,2281,2297,2311]
theorem zl4:L208.all zaF=true:=by decide +kernel
def L224:List Nat:=[2351,2411,2447,2467,2477,2521,2539,2551,2557,2617,2633,2657,2663,2693,2707,2719]
theorem zl3:L224.all zaF=true:=by decide +kernel
def L240:List Nat:=[2791,2851,2861,2897,2957,3011,3019,3037,3041,3061,3067,3109,3121,3137,3169,3181]
theorem zl2:L240.all zaF=true:=by decide +kernel
def L256:List Nat:=[3187,3191,3251,3319,3323,3331,3391,3407,3491,3499,3527,3529,3581,3607,3671,3697]
theorem zl1:L256.all zaF=true:=by decide +kernel
def L272:List Nat:=[3709,3739,3769,3797,3833,3863,3877,3967,4027,4051,4111,4159,4177,4231,4261,4339]
theorem zl0:L272.all zaF=true:=by decide +kernel
def L288:List Nat:=[4357,4447,4507,4567,4591,4621,4639,4801,4831,4861,4909,4951,4987,5101,5167,5179]
theorem zlZ:L288.all zaF=true:=by decide +kernel
def L304:List Nat:=[5227,5419,5431,5479,5557,5581,5659,5749,5839,5851,6037,6079,6121,6151,6211,6217]
theorem zlY:L304.all zaF=true:=by decide +kernel
def L320:List Nat:=[6229,6271,6277,6301,6361,6379,6421,6427,6547,6691,6709,6841,6961,6967,7219,7297]
theorem zlX:L320.all zaF=true:=by decide +kernel
def L336:List Nat:=[7369,7411,7507,7537,7561,7621,7639,7681,7687]
theorem zlW:L336.all zaF=true:=by decide +kernel
def zji:List Nat:=L0 ++ L16 ++ L32 ++ L48 ++ L64 ++ L80 ++ L96 ++ L112 ++ L128 ++ L144 ++ L160 ++ L176 ++ L192 ++ L208 ++ L224 ++ L240 ++ L256 ++ L272 ++ L288 ++ L304 ++ L320 ++ L336
theorem zaz {as bs:List Nat} (ha:as.all zaF=true)
    (hb:bs.all zaF=true) : (as++bs).all zaF=true:=by
  simp only [List.all_append,ha,hb,Bool.and_self]
theorem zgW:zji.all zaF=true:=
  (zaz (zaz (zaz (zaz (zaz (zaz (zaz (zaz (zaz (zaz (zaz (zaz (zaz (zaz (zaz (zaz (zaz (zaz (zaz (zaz (zaz zoa znw) znv) znu) znt) zns) znr) zma) zl9) zl8) zl7) zl6) zl5) zl4) zl3) zl2) zl1) zl0) zlZ) zlY) zlX) zlW)
theorem zf0 {i p:Nat} (h:zji[i]?=some p) : p.Prime:=
  zkJ (List.all_eq_true.mp zgW p (List.mem_of_getElem? h))
instance (p n e:Nat) : Decidable (zaE p n e):=by
  unfold zaE
  infer_instance
def zfQ (x va vb:Nat) : Nat:=za4 2 (max x (max 1024 (max (2 ^ (vb+2-va)) (2^vb))))
def zbW (x p e:Nat) : Nat:=za4 p (max x (p^e))
theorem zcm {x A B p q va vb vp vq:Nat}
    {used:Finset Nat} {xs:List Nat}
    (htwo:2∉used) (hA:A≠0) (hB:B≠0) (hp:2<p) (hpq:p<q)
    (hpP:p.Prime) (hqP:q.Prime) (hpd:p∣B) (hqd:q∣B)
    (haV:zaE 2 A va) (hbV:zaE 2 B vb) (hpV:zaE p B vp) (hqV:zaE q B vq)
    (hn :
      let l2:=zfQ x va vb
      let lp:=zbW x p vp
      let lq:=zbW x q vq
      (zaH A B 2 p q l2 lp lq || zaH A B p 2 q lp l2 lq ||
       zaH A B q 2 p lq l2 lp)=false) :
    ¬ zaa 3 x A B used xs:=by
  have hva:=zal Nat.prime_two hA haV
  have hvb:=zal Nat.prime_two hB hbV
  have hv2:B.factorization 2=vb:=(Nat.factorization_def B Nat.prime_two).trans hvb
  have hvp:B.factorization p=vp:=(Nat.factorization_def B hpP).trans (zal hpP hB hpV)
  have hvq:B.factorization q=vq:=(Nat.factorization_def B hqP).trans (zal hqP hB hqV)
  have l2:za4 2 (max x (zas 3 A B 2))=zfQ x va vb:=by
    simp [zas,zfQ,hva,hvb,hv2]
  have lp:za4 p (max x (zas 3 A B p))=zbW x p vp:=by
    simp [zas,zbW,hp.ne',hvp]
  have lq:za4 q (max x (zas 3 A B q))=zbW x q vq:=by
    simp [zas,zbW,(hp.trans hpq).ne',hvq]
  apply zef htwo hp hpq (Nat.mem_primeFactors.mpr ⟨hpP,hpd,hB⟩)
    (Nat.mem_primeFactors.mpr ⟨hqP,hqd,hB⟩)
  dsimp only
  rw [l2,lp,lq]
  exact hn
def zkK (A B x p q va vb vp vq:Nat) : Bool:=
  let l2:=zfQ x va vb
  let lp:=zbW x p vp
  let lq:=zbW x q vq
  zaH A B 2 p q l2 lp lq || zaH A B p 2 q lp l2 lq ||
    zaH A B q 2 p lq l2 lp
def zbr (A B x p q va vb vp vq:Nat) : Prop:=
  0<A∧0<B∧2<p∧p<q∧0<vp∧0<vq ∧
  zaE 2 A va∧zaE 2 B vb∧zaE p B vp∧zaE q B vq ∧
  zkK A B x p q va vb vp vq=false
instance (A B x p q va vb vp vq:Nat) :
    Decidable (zbr A B x p q va vb vp vq):=by
  unfold zbr
  infer_instance
theorem zd2 {A B x p q va vb vp vq:Nat}
    {used:Finset Nat} {xs:List Nat}
    (htwo:2∉used) (hp:p.Prime) (hq:q.Prime)
    (h:zbr A B x p q va vb vp vq) :
    ¬ zaa 3 x A B used xs:=by
  change _∧_∧_∧_∧_∧_∧_∧_∧_∧_∧_ at h
  obtain ⟨hA,hB,hp2,hpq,hvp,hvq,ha,hb,hP,hQ,hr⟩:=h
  exact zcm (x:=x) (A:=A) (B:=B) (p:=p) (q:=q)
    (va:=va) (vb:=vb) (vp:=vp) (vq:=vq)
    htwo (Nat.ne_of_gt hA) (Nat.ne_of_gt hB) hp2 hpq hp hq
    (dvd_trans (dvd_pow_self p (Nat.ne_of_gt hvp)) hP.1)
    (dvd_trans (dvd_pow_self q (Nat.ne_of_gt hvq)) hQ.1) ha hb hP hQ hr
def zcB (a b y p q va vb vp vq:Nat) : Bool:=
  let g:=Nat.gcd (a*y) (b*(y+1))
  decide (zbr (a*y/g) (b*(y+1)/g) (y+1) p q va vb vp vq)
theorem zdv {a b y p q va vb vp vq:Nat}
    {used:Finset Nat} {xs:List Nat}
    (htwo:2∉used) (hp:p.Prime) (hq:q.Prime)
    (h:zcB a b y p q va vb vp vq=true) :
    let g:=Nat.gcd (a*y) (b*(y+1))
    ¬ zaa 3 (y+1) (a*y/g) (b*(y+1)/g) used xs:=by
  let g:=Nat.gcd (a*y) (b*(y+1))
  have hr:zbr (a*y/g) (b*(y+1)/g) (y+1) p q va vb vp vq:=of_decide_eq_true h
  exact zd2 htwo hp hq hr
def zby:Array Nat:=zji.toArray
theorem zhf {i p:Nat} (h:zby[i]?=some p) : p.Prime:=
  zf0 (by simpa only [zby,List.getElem?_toArray] using h)
structure zaO where
  y:Nat
  pi:Nat
  qi:Nat
  va:Nat
  vb:Nat
  vp:Nat
  vq:Nat
  deriving DecidableEq
def zdE (previous code:Nat) : zaO × Nat:=
  let (dy,c1):=readV 3 code
  let (pi,c2):=readV 3 c1
  let (qi,c3):=readV 3 c2
  let (va,c4):=readV 3 c3
  let (vb,c5):=readV 3 c4
  let (vp,c6):=readV 3 c5
  let (vq,tail):=readV 3 c6
  (⟨previous+dy,pi,qi,va,vb,vp,vq⟩,tail)
def zco (tab:Array Nat) (a b:Nat) (r:zaO) : Bool:=
  match tab[r.pi]?,tab[r.qi]? with
  | some p,some q => zcB a b r.y p q r.va r.vb r.vp r.vq
  | _,_ => false
def zcw (a b:Nat) (r:zaO) : Bool:=zco zby a b r
def zbp:Nat→Nat→Nat→List zaO
  | 0,_,_ => []
  | n+1,previous,code =>
    let (r,tail):=zdE previous code
    r :: zbp n r.y tail
def zbg (a b:Nat) : Nat→Nat→Nat→Bool
  | 0,_,code => code == 0
  | n+1,previous,code =>
    let (r,tail):=zdE previous code
    zcw a b r && zbg a b n r.y tail
theorem zgT {a b k s c:Nat} (h:zbg a b k s c=true) :
    ∀ r∈zbp k s c,zcw a b r=true:=by
  induction k generalizing s c with
  | zero => simp [zbp]
  | succ k ih =>
    let r:=(zdE s c).1
    let tail:=(zdE s c).2
    change (zcw a b r && zbg a b k r.y tail)=true at h
    obtain ⟨h0,ht⟩:=Bool.and_eq_true_iff.mp h
    intro w hw
    change w∈r :: zbp k r.y tail at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact h0
    · exact ih ht _ hw
theorem zdP {tab:Array Nat} (primeOf:∀ {i p:Nat},tab[i]?=some p→Nat.Prime p) {a b:Nat} {r:zaO} {used:Finset Nat}
    {xs:List Nat} (htwo:2∉used) (h:zco tab a b r=true) :
    let g:=Nat.gcd (a*r.y) (b*(r.y+1))
    ¬ zaa 3 (r.y+1) (a*r.y/g) (b*(r.y+1)/g) used xs:=by
  cases hp:tab[r.pi]? with
  | none => simp [zco,hp] at h
  | some p =>
    cases hq:tab[r.qi]? with
    | none => simp [zco,hp,hq] at h
    | some q =>
      have hc:zcB a b r.y p q r.va r.vb r.vp r.vq=true:=by
        simpa only [zco,hp,hq] using h
      exact zdv htwo (primeOf hp) (primeOf hq) hc
theorem zcM {a b:Nat} {r:zaO} {used:Finset Nat}
    {xs:List Nat} (htwo:2∉used) (h:zcw a b r=true) :
    let g:=Nat.gcd (a*r.y) (b*(r.y+1))
    ¬ zaa 3 (r.y+1) (a*r.y/g) (b*(r.y+1)/g) used xs:=zdP (tab:=zby) @zhf htwo h
def zb0 (a b y:Nat) : Nat:=b*(y+1) / Nat.gcd (a*y) (b*(y+1))
def zc0 (a b y:Nat) (old:List Nat) : Bool:=
  let D:=zb0 a b y
  old.any (fun p => decide (p∣D))
theorem zcG {r x a b y:Nat} {used:Finset Nat}
    {old ys:List Nat} (h:zaa (r+1) x a b used (y::ys))
    (hold:∀ p∈old,p.Prime∧p∈insert y.minFac used) :
    zc0 a b y old=false:=by
  cases hcheck:zc0 a b y old with
  | false => rfl
  | true =>
    have hx:old.any (fun p => decide (p∣zb0 a b y))=true:=hcheck
    obtain ⟨p,hpOld,hpdvd⟩:=List.any_eq_true.mp hx
    obtain ⟨hp,hpUsed⟩:=hold p hpOld
    have hs:=zaV h
    exact (zaY hs hp (of_decide_eq_true hpdvd) hpUsed).elim
theorem zeg {r x a b y:Nat} {used:Finset Nat} {ys:List Nat}
    (h:zaa (r+1) x a b used (y::ys)) : y.minFac.Prime:=
  Nat.minFac_prime (h.prime_power y List.mem_cons_self).ne_one
theorem zdm {r x a b y:Nat} {used:Finset Nat}
    {old ys:List Nat} (h:zaa (r+1) x a b used (y::ys))
    (hold:∀ p∈old,p.Prime∧p∈used) :
    zc0 a b y (y.minFac :: old)=false:=by
  apply zcG h
  intro p hp
  rcases List.mem_cons.mp hp with rfl | ho
  · exact ⟨zeg h,Finset.mem_insert_self _ _⟩
  · exact ⟨(hold _ ho).1,Finset.mem_insert_of_mem (hold _ ho).2⟩
def zdu (x a b cut:Nat) (used:Finset Nat) (old:List Nat) : List Nat:=
  (List.range' x (cut-x)).filter (fun y =>
    decide (IsPrimePow y∧y.minFac∉used∧y.minFac≠2) &&
    !zc0 a b y (y.minFac :: old))
theorem zcl {x a b cut y:Nat} {used:Finset Nat}
    {old ys:List Nat} (h:zaa 4 x a b used (y::ys))
    (hcut0:2≤ cut) (hcut:¬ zaa 4 cut a b used (y::ys)) (htwo:2∉used)
    (hcutEven:cut≤ max 1024 (2 ^ (padicValNat 2 b+(4 - 1) - padicValNat 2 a)))
    (hold:∀ p∈old,p.Prime∧p∈used) :
    y∈zdu x a b cut used old:=by
  have hx:x≤y:=h.lower y List.mem_cons_self
  have he:y<cut:=zaW h hcut0 hcut
  have hm:y.minFac≠2:=by
    intro heq
    have h1024:=zaZ h htwo heq
    have hdy:=zaJ h List.mem_cons_self heq
    exact (Nat.not_le_of_lt he) (hcutEven.trans (max_le h1024 hdy))
  apply List.mem_filter.mpr
  refine ⟨List.mem_range'_1.mpr ⟨hx,by omega⟩,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
  · exact decide_eq_true ⟨h.prime_power y List.mem_cons_self,h.fresh y List.mem_cons_self,hm⟩
  · simp [zdm h hold]
instance (r x A B p q va vb vp vq:Nat) :
    Decidable (zaX r x A B p q va vb vp vq):=by
  unfold zaX
  infer_instance
instance (r x A B p q va vb vp vq:Nat) :
    Decidable (zaN r x A B p q va vb vp vq):=by
  unfold zaN
  infer_instance
theorem zb4 {x a b cut y:Nat} {used:Finset Nat}
    {old ys:List Nat} (h:zaa 4 x a b used (y::ys))
    (hcut0:2≤ cut) (hcut:¬ zaa 4 cut a b used (y::ys)) (htwo:2∉used)
    (hcutEven:cut≤ max 1024 (2 ^ (padicValNat 2 b+(4 - 1) - padicValNat 2 a)))
    (hold:∀ p∈old,p.Prime∧p∈used) :
    y∈(List.range' x (cut-x)).filter (zav a b old):=by
  have hy:=zcl h hcut0 hcut htwo hcutEven hold
  obtain ⟨hr,hf⟩:=List.mem_filter.mp hy
  change (decide (IsPrimePow y∧y.minFac∉used∧y.minFac≠2) &&
    !zc0 a b y (y.minFac :: old))=true at hf
  obtain ⟨hpp,hfresh,hmf⟩:=of_decide_eq_true (Bool.and_eq_true_iff.mp hf).1
  have hymod:y % 2≠0:=by
    have hz:=Nat.two_dvd_ne_zero.mp (fun he => hmf ((Nat.minFac_eq_two_iff y).mpr he))
    omega
  let B:=zb0 a b y
  have hs:=zaV h
  have hdvd (p:Nat) (hp:p.Prime) (hu:p∈insert y.minFac used) : B % p≠0:=
    fun he => zaY hs hp (Nat.dvd_iff_mod_eq_zero.mpr he) hu
  have old0:old.any (fun p => B % p == 0)=false:=by
    cases ht:old.any (fun p => B % p == 0) with
    | false => rfl
    | true =>
      obtain ⟨p,hp,hz⟩:=List.any_eq_true.mp ht
      exact (hdvd p (hold p hp).1 (Finset.mem_insert_of_mem (hold p hp).2) (beq_iff_eq.mp hz)).elim
  have hp0:y.minFac∉old:=fun hp => hfresh (hold _ hp).2
  have hp1:B % y.minFac≠0:=
    hdvd _ (Nat.minFac_prime hpp.ne_one) (Finset.mem_insert_self _ _)
  have hpw:y.minFac^(Nat.log y.minFac y)=y:=
    beq_iff_eq.mp (zbH hpp)
  exact List.mem_filter.mpr ⟨hr,by
    simp [zav,hymod,← show B=b*(y+1) / Nat.gcd (a*y) (b*(y+1)) from rfl,old0,hp0,hp1,hpw]⟩
def zfX (flags k d code:Nat) : Nat × Nat:=
  if flags / k % 2=1 then readV 3 code else (d,code)
def zcd (flags dp dq df start code:Nat) : zcT × Nat:=
  let (dy,c1):=readV 3 code
  let (p,c2):=zfX flags 1 dp c1
  let (q,c3):=zfX flags 2 dq c2
  let (f,tail):=zfX flags 4 df c3
  (⟨start+dy,p,q,f⟩,tail)
def zbj (a b dp dq df:Nat) : Nat→Nat→Nat→Nat→Bool
  | 0,_,flags,code => flags == 0 && code == 0
  | n+1,previous,flags,code =>
    let (row,tail):=zcd (flags%8) dp dq df previous code
    decide (zdk a b row) && zbj a b dp dq df n row.y (flags/8) tail
def za7 (dp dq df:Nat) : Nat→Nat→Nat→Nat→List zcT
  | 0,_,_,_ => []
  | n+1,previous,flags,code =>
    let (row,tail):=zcd (flags%8) dp dq df previous code
    row :: za7 dp dq df n row.y (flags/8) tail
theorem ze5 {a b dp dq df n previous flags code:Nat}
    (h:zbj a b dp dq df n previous flags code=true) :
    ∀ row∈za7 dp dq df n previous flags code,zdk a b row:=by
  induction n generalizing previous flags code with
  | zero => simp [za7]
  | succ n ih =>
    let row:=(zcd (flags%8) dp dq df previous code).1
    let tail:=(zcd (flags%8) dp dq df previous code).2
    change (decide (zdk a b row) &&
      zbj a b dp dq df n row.y (flags/8) tail)=true at h
    obtain ⟨hh,ht⟩:=Bool.and_eq_true_iff.mp h
    intro w hw
    change w∈row :: za7 dp dq df n row.y (flags/8) tail at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact of_decide_eq_true hh
    · exact ih ht _ hw
theorem zcE {a b dp dq df n previous flags code:Nat}
    {used:Finset Nat} {xs:List Nat} {r:zcT}
    (hb:0<b) (htwo:2∉insert r.y.minFac used)
    (hcheck:zbj a b dp dq df n previous flags code=true)
    (hr:r∈za7 dp dq df n previous flags code) :
    let g:=Nat.gcd (a*r.y) (b*(r.y+1))
    ¬ zaa 3 (r.y+1) (a*r.y/g) (b*(r.y+1)/g) (insert r.y.minFac used) xs:=by
  have ⟨hp,hq,hf,hpq,hpf,hqf⟩:=ze5 hcheck r hr
  exact zcQ htwo (zdB hp) (zdB hq) (zdB hf)
    (zdA hp.1 hpq) (zdA hp.1 hpf) (zdA hq.1 hqf)
    (zdC hb hp) (zdC hb hq) (zdC hb hf)
def capP0:List Nat:=[5,11,17,19,23,29,31,37,41,43,47,53,59,61,67,71]
theorem zkh:capP0.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def zog:List Nat:=[73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151]
theorem zjL:zog.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def zof:List Nat:=[157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239]
theorem zjK:zof.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def zoe:List Nat:=[241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337]
theorem zjJ:zoe.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def zod:List Nat:=[347,349,353,359,367,373,379,383,389,397,409,419,421,431,433,439]
theorem zjI:zod.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def zoc:List Nat:=[449,457,461,467,479,487,491,499,503,509,521,523,541,547,557,563]
theorem zjH:zoc.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def zob:List Nat:=[569,571,577,587,593,601,607,613,617,619,631,641,647,653,661,673]
theorem zjG:zob.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def znY:List Nat:=[677,683,691,701,709,719,727,739,743,751,757,761,769,787,797,809]
theorem ziW:znY.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def znX:List Nat:=[811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911]
theorem ziV:znX.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def znW:List Nat:=[919,937,941,967,977,983,991,997,1009,1013,1021,1033,1039,1051,1061,1069]
theorem ziU:znW.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def znV:List Nat:=[1087,1091,1093,1097,1151,1153,1163,1171,1181,1187,1193,1201,1217,1229,1237,1249]
theorem ziT:znV.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def znU:List Nat:=[1259,1277,1279,1283,1289,1291,1297,1301,1307,1319,1321,1327,1361,1367,1373,1381]
theorem ziS:znU.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def znT:List Nat:=[1399,1409,1423,1429,1439,1459,1481,1483,1487,1493,1511,1523,1531,1543,1549,1553]
theorem ziR:znT.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def znS:List Nat:=[1559,1607,1609,1613,1619,1621,1627,1637,1657,1699,1721,1741,1759,1801,1811,1823]
theorem ziQ:znS.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def znR:List Nat:=[1861,1867,1873,1877,1879,1901,1907,1931,1949,1951,1999,2003,2011,2027,2029,2039]
theorem ziP:znR.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def znQ:List Nat:=[2081,2089,2111,2113,2131,2137,2141,2153,2179,2203,2213,2221,2237,2239,2243,2267]
theorem ziO:znQ.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def znP:List Nat:=[2273,2281,2297,2311,2351,2393,2411,2417,2423,2447,2467,2477,2503,2521,2531,2539]
theorem ziN:znP.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def znO:List Nat:=[2551,2557,2593,2617,2621,2633,2657,2663,2693,2707,2711,2719,2741,2749,2753,2789]
theorem ziM:znO.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def znN:List Nat:=[2791,2843,2851,2861,2879,2897,2927,2939,2953,2957,2963,2971,2999,3001,3011,3019]
theorem ziL:znN.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def znM:List Nat:=[3037,3041,3049,3061,3067,3079,3109,3121,3137,3163,3169,3181,3187,3191,3251,3301]
theorem ziK:znM.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def znL:List Nat:=[3319,3323,3331,3391,3407,3491,3499,3527,3529,3581,3607,3671,3697,3709,3739,3769]
theorem ziJ:znL.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def znK:List Nat:=[3797,3833,3863,3877,3911,3917,3947,3967,4027,4051,4091,4111,4159,4177,4211,4231]
theorem ziI:znK.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def znJ:List Nat:=[4241,4253,4261,4339,4357,4373,4421,4447,4457,4463,4481,4493,4507,4567,4591,4621]
theorem ziH:znJ.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def znI:List Nat:=[4639,4673,4801,4817,4831,4861,4871,4877,4909,4951,4967,4973,4987,5003,5081,5087]
theorem ziG:znI.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def znH:List Nat:=[5101,5153,5167,5179,5227,5237,5297,5303,5381,5419,5431,5479,5501,5507,5531,5557]
theorem ziF:znH.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def znG:List Nat:=[5573,5581,5659,5741,5749,5783,5801,5807,5813,5839,5843,5851,6011,6037,6079,6121]
theorem ziE:znG.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def znF:List Nat:=[6143,6151,6173,6211,6217,6229,6271,6277,6287,6301,6311,6353,6361,6379,6421,6427]
theorem ziD:znF.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def znE:List Nat:=[6521,6547,6551,6563,6691,6709,6737,6761,6803,6841,6857,6961,6967,6971,7013,7219]
theorem ziC:znE.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def znD:List Nat:=[7297,7369,7411,7507,7537,7561,7621,7639,7681,7687,7867,7951,8017,8167,8191,8209]
theorem ziB:znD.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def znC:List Nat:=[8287,8317,8329,8461,8521,8527,8539,8581,8629,8647,8689,8941,9007,9049,9067,9091]
theorem ziA:znC.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def znB:List Nat:=[9109,9127,9151,9157,9199,9241,9277,9319,9397,9619,9661,9721,9739,9859,9901,9907]
theorem ziz:znB.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def znA:List Nat:=[9931,10177,10267,10321,10429,10501,10531,10597,10639,10657,10789,10831,10837,10909,11047,11251]
theorem ziy:znA.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def znz:List Nat:=[11287,11311,11497,11527,11587,11779,11839,11887,11959,12049,12211,12241,12391,12421,12517,12577]
theorem zix:znz.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def zny:List Nat:=[12619,12781,12829,12967,13009,13147,13159,13219,13249,13411,13417,13441,13477,13537,13627,13669]
theorem ziw:zny.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
def znx:List Nat:=[13681,13729,13999,14029,14149,14197,14407,14419,14461,14551,14737,14821]
theorem ziv:znx.all (fun p => decide (2≤p∧p.minFac=p))=true:=by decide +kernel
theorem zat {a b:List Nat}
    (ha:a.all (fun p => decide (2≤p∧p.minFac=p))=true)
    (hb:b.all (fun p => decide (2≤p∧p.minFac=p))=true) :
    (a++b).all (fun p => decide (2≤p∧p.minFac=p))=true:=by
  simp only [List.all_append,ha,hb,Bool.and_self]
def zcb:List Nat:=capP0 ++ zog ++ zof ++ zoe ++ zod ++ zoc ++ zob ++ znY ++ znX ++ znW ++ znV ++ znU ++ znT ++ znS ++ znR ++ znQ ++ znP ++ znO ++ znN ++ znM ++ znL ++ znK ++ znJ ++ znI ++ znH ++ znG ++ znF ++ znE ++ znD ++ znC ++ znB ++ znA ++ znz ++ zny ++ znx
theorem ze6:zcb.all (fun p => decide (2≤p∧p.minFac=p))=true:=zat (zat (zat (zat (zat (zat (zat (zat (zat (zat (zat (zat (zat (zat (zat (zat (zat (zat (zat (zat (zat (zat (zat (zat (zat (zat (zat (zat (zat (zat (zat (zat (zat (zat (zkh) zjL) zjK) zjJ) zjI) zjH) zjG) ziW) ziV) ziU) ziT) ziS) ziR) ziQ) ziP) ziO) ziN) ziM) ziL) ziK) ziJ) ziI) ziH) ziG) ziF) ziE) ziD) ziC) ziB) ziA) ziz) ziy) zix) ziw) ziv
def za5:Array Nat:=zcb.toArray
theorem zfM:za5.toList=zcb:=rfl
theorem ziu {i p:Nat} (h:za5[i]?=some p) : p.Prime:=by
  have hm:za5.toList[i]?=some p:=Array.getElem?_toList.trans h
  rw [zfM] at hm
  exact Nat.prime_def_minFac.mpr (of_decide_eq_true (List.all_eq_true.mp ze6 p (List.mem_of_getElem? hm)))
def zkA (a b y p q va vb vp vq:Nat) : Bool:=
  let g:=Nat.gcd (a*y) (b*(y+1))
  decide (zaN 3 (y+1) (a*y/g) (b*(y+1)/g) p q va vb vp vq)
def zc5 (tab:Array Nat) (a b:Nat) (r:zaO) : Bool:=
  match tab[r.pi]?,tab[r.qi]? with
  | some p,some q => zkA a b r.y p q r.va r.vb r.vp r.vq
  | _,_ => false
def zfS (a b:Nat) (r:zaO) : Bool:=zc5 za5 a b r
def zdh (a b:Nat) : Nat→Nat→Nat→Bool
  | 0,_,code => code == 0
  | n+1,previous,code =>
    let (r,tail):=zdE previous code
    zfS a b r && zdh a b n r.y tail
theorem zek {tab:Array Nat} (primeOf:∀ {i p:Nat},tab[i]?=some p→Nat.Prime p) {a b:Nat} {r:zaO} {used:Finset Nat}
    {xs:List Nat} (htwo:2∉used) (h:zc5 tab a b r=true) :
    let g:=Nat.gcd (a*r.y) (b*(r.y+1))
    ¬ zaa 3 (r.y+1) (a*r.y/g) (b*(r.y+1)/g) used xs:=by
  cases hp:tab[r.pi]? with
  | none => simp [zc5,hp] at h
  | some p =>
    cases hq:tab[r.qi]? with
    | none => simp [zc5,hp,hq] at h
    | some q =>
      have hc:zkA a b r.y p q r.va r.vb r.vp r.vq=true:=by
        simpa only [zc5,hp,hq] using h
      let g:=Nat.gcd (a*r.y) (b*(r.y+1))
      have he:zaN 3 (r.y+1) (a*r.y/g) (b*(r.y+1)/g) p q r.va r.vb r.vp r.vq:=
        of_decide_eq_true hc
      exact zbm htwo (primeOf hp) (primeOf hq) he
theorem zfL {a b:Nat} {r:zaO} {used:Finset Nat}
    {xs:List Nat} (htwo:2∉used) (h:zfS a b r=true) :
    let g:=Nat.gcd (a*r.y) (b*(r.y+1))
    ¬ zaa 3 (r.y+1) (a*r.y/g) (b*(r.y+1)/g) used xs:=zek (tab:=za5) @ziu htwo h
theorem zcs {x a b cut y:Nat} {used:Finset Nat}
    {old ys:List Nat} (h:zaa 4 x a b used (y::ys))
    (hcut0:2≤ cut) (hcut:¬ zaa 4 cut a b used (y::ys)) (htwo:2∉used)
    (hcutEven:cut≤ max 1024 (2 ^ (padicValNat 2 b+(4 - 1) - padicValNat 2 a)))
    (hold:∀ p∈old,p.Prime∧p∈used) :
    y∈(List.range' (zay x a b) (cut-zay x a b)).filter (zav a b old):=by
  obtain ⟨_,hf⟩:=List.mem_filter.mp (zb4 h hcut0 hcut htwo hcutEven hold)
  have hlo:zay x a b≤y:=zbe (r:=2) h
  have hhi:y<cut:=zaW h hcut0 hcut
  exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨hlo,by omega⟩,hf⟩
theorem zcN {a b cut va vb:Nat} (ha:a≠0) (hb:b≠0)
    (hva:zaE 2 a va) (hvb:zaE 2 b vb)
    (hcut:cut≤ max 1024 (2^(vb+3-va))) :
    cut≤ max 1024 (2 ^ (padicValNat 2 b+(4-1) - padicValNat 2 a)):=by
  rw [zal Nat.prime_two ha hva,zal Nat.prime_two hb hvb]
  exact hcut
def zbP:Nat→List Nat→List Nat→List Nat
  | 0,xs,ys => xs ++ ys
  | _fuel+1,[],ys => ys
  | _fuel+1,xs,[] => xs
  | fuel+1,a::as,b::bs =>
    if a≤b then a :: zbP fuel as (b::bs)
    else b :: zbP fuel (a::as) bs
theorem zb2 {k y:Nat} {xs ys:List Nat}
    (hy:y∈zbP k xs ys) : y∈xs∨y∈ys:=by
  induction k generalizing xs ys with
  | zero => exact List.mem_append.mp hy
  | succ k ih =>
    cases xs with
    | nil => exact Or.inr hy
    | cons a as =>
      cases ys with
      | nil => exact Or.inl hy
      | cons b bs =>
        by_cases hab:a≤b
        · rw [zbP,if_pos hab] at hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact Or.inl List.mem_cons_self
          · exact (ih hy).imp (List.mem_cons_of_mem _) id
        · rw [zbP,if_neg hab] at hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact Or.inr List.mem_cons_self
          · exact (ih hy).imp id (List.mem_cons_of_mem _)
def zbU (nCo dp dq df fl cCo nFi cFi nCp cCp:Nat) : List Nat:=
  let ab:=zbP (nCo+nFi) ((za7 dp dq df nCo 0 fl cCo).map zcT.y) ((zbp nFi 0 cFi).map zaO.y)
  zbP (nCo+nFi+nCp) ab ((zbp nCp 0 cCp).map zaO.y)
theorem zcR {nCo dp dq df fl cCo nFi cFi nCp cCp y:Nat}
    (hy:y∈zbU nCo dp dq df fl cCo nFi cFi nCp cCp) :
    y∈(za7 dp dq df nCo 0 fl cCo).map zcT.y ∨
    y∈(zbp nFi 0 cFi).map zaO.y∨y∈(zbp nCp 0 cCp).map zaO.y:=by
  rcases zb2 hy with h | h
  · rcases zb2 h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
structure zdH where
  x:Nat
  a:Nat
  b:Nat
  old:List Nat
  cut:Nat
  p:Nat
  q:Nat
  va:Nat
  vb:Nat
  vp:Nat
  vq:Nat
  nCo:Nat
  dp:Nat
  dq:Nat
  df:Nat
  fl:Nat
  codeCo:Nat
  nFi:Nat
  codeFi:Nat
  nCp:Nat
  codeCp:Nat
def zbF (s:zdH) : Prop:=
  2∉s.old.toFinset ∧
  s.old.all (fun p => decide (2≤p∧p.minFac=p))=true ∧
  2≤ s.p∧s.p.minFac=s.p∧2≤ s.q∧s.q.minFac=s.q ∧
  zaN 4 s.cut s.a s.b s.p s.q s.va s.vb s.vp s.vq ∧
  s.cut≤ max 1024 (2^(s.vb+3-s.va)) ∧
  zbj s.a s.b s.dp s.dq s.df s.nCo 0 s.fl s.codeCo=true ∧
  zbg s.a s.b s.nFi 0 s.codeFi=true ∧
  zdh s.a s.b s.nCp 0 s.codeCp=true ∧
  (List.range' (zay s.x s.a s.b) (s.cut-zay s.x s.a s.b)).filter (zav s.a s.b s.old) =
    zbU s.nCo s.dp s.dq s.df s.fl s.codeCo s.nFi s.codeFi s.nCp s.codeCp
instance (s:zdH) : Decidable (zbF s):=by
  unfold zbF
  infer_instance
theorem zdr {C D y z:ℕ} (hCD:D<C) (hD:0<D)
    (hyz:y<z) (heq:C*(y*z)=D*((y+1)*(z+1))) :
    D / (C-D)+1≤y∧y≤2*D/(C-D):=by
  have he:(C-D)*y*z=D*(y+z+1):=by
    calc
      (C-D)*y*z=C*(y*z)-D*(y*z):=by rw [Nat.mul_assoc (C-D),Nat.sub_mul]
      _=D*(y+z+1):=by
        rw [heq,show D*((y+1)*(z+1))=D*(y*z)+D*(y+z+1) by ring,Nat.add_sub_cancel_left]
  have hz:0<z:=by omega
  have high:(C-D)*y*z≤(2*D)*z:=by
    rw [he,show (2*D)*z=D*(2*z) by ring]
    exact Nat.mul_le_mul_left D (by omega)
  have low:D*z<(C-D)*y*z:=by
    rw [he]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hD
  have ht:0<C-D:=by omega
  constructor
  · have hh:D<y*(C-D):=by
      exact Nat.lt_of_mul_lt_mul_right (by simpa only [Nat.mul_comm y (C-D)] using low)
    exact (Nat.div_lt_iff_lt_mul ht).2 hh
  · exact (Nat.le_div_iff_mul_le ht).2
      (by simpa only [Nat.mul_comm y (C-D)] using Nat.le_of_mul_le_mul_right high hz)
def zbx (m:Nat) (rs:List Nat) (lo hi:Nat) : List Nat:=
  ((List.range' (lo/m) (hi/m+1-lo/m)).flatMap (fun k => rs.map (fun d => m*k+d))).filter
    (fun z => decide (lo≤z∧z<hi))
theorem zcY {m lo hi y:Nat} {rs:List Nat}
    (hlo:lo≤y) (hhi:y<hi) (hr:y % m∈rs) :
    y∈zbx m rs lo hi:=by
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ?_,decide_eq_true ⟨hlo,hhi⟩⟩
  refine ⟨y/m,List.mem_range'_1.mpr ⟨Nat.div_le_div_right hlo,?_⟩,?_⟩
  · have hh:y/m≤hi/m:=Nat.div_le_div_right hhi.le
    have hh' : lo/m≤hi/m:=Nat.div_le_div_right (hlo.trans hhi.le)
    omega
  · exact List.mem_map.mpr ⟨y%m,hr,by
      rw [Nat.add_comm]
      exact Nat.mod_add_div y m⟩
def zcy:List Nat:=[1,7,11,13,17,19,23,29]
theorem zjc :
    ∀ z:Fin 30,z.val%2≠0→z.val%3≠0→z.val%5≠0→z.val∈zcy:=
  by decide +kernel
theorem zks {lo hi y:Nat}
    (hlo:lo≤y) (hhi:y<hi) (h2:y%2≠0) (h3:y%3≠0) (h5:y%5≠0) :
    y∈zbx 30 zcy lo hi:=by
  apply zcY hlo hhi
  apply zjc ⟨y%30,Nat.mod_lt _ (by decide)⟩
  · simpa only [Nat.mod_mod_of_dvd y (by decide:2∣30)] using h2
  · simpa only [Nat.mod_mod_of_dvd y (by decide:3∣30)] using h3
  · simpa only [Nat.mod_mod_of_dvd y (by decide:5∣30)] using h5
def zn0 (C D lo hi:Nat) : Bool:=
  (zbx 30 zcy lo hi).any fun y =>
    let z:=D*(y+1)/(C*y-D*(y+1))
    decide (y<z∧z%3≠0∧z%5≠0∧z%2≠0∧C*(y*z)=D*((y+1)*(z+1)))
def zdy (x C D:Nat) : Bool:=
  if D<C then
    let lo:=max x (D/(C-D)+1)
    let hi:=2*D/(C-D)+1
    (List.range ((hi-lo+511)/512)).any (fun t =>
      zn0 C D (lo+t*512) (min hi (lo+(t+1)*512)))
  else false
theorem zed {x C D y z:Nat}
    (hD:0<D) (hx:x≤y) (hyp:0<y)
    (hyz:y<z) (he:C*(y*z)=D*((y+1)*(z+1)))
    (y2:y%2≠0) (y3:y%3≠0) (y5:y%5≠0)
    (z2:z%2≠0) (z3:z%3≠0) (z5:z%5≠0) :
    zdy x C D=true:=by
  have hCD:D<C:=by
    by_contra hn
    have hlt:y*z<(y+1)*(z+1):=
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self z) hyp).trans_le
        (Nat.mul_le_mul_right (z+1) (Nat.le_succ y))
    have hh:=(Nat.mul_le_mul_right (y*z) (Nat.le_of_not_gt hn)).trans_lt
      (Nat.mul_lt_mul_of_pos_left hlt hD)
    exact (Nat.ne_of_lt hh) he
  obtain ⟨hl,hu⟩:=zdr hCD hD hyz he
  let lo:=max x (D/(C-D)+1)
  let hi:=2*D/(C-D)+1
  let t:=(y-lo)/512
  have h0:lo≤y:=max_le hx hl
  have h1:y<hi:=Nat.lt_succ_of_le hu
  have ht:t<(hi-lo+511)/512:=by dsimp only [t]; omega
  have hL:lo+t*512≤y:=by dsimp only [t]; omega
  have hH:y<lo+(t+1)*512:=by dsimp only [t]; omega
  have hmin:y< min hi (lo+(t+1)*512):=lt_min h1 hH
  unfold zdy
  rw [if_pos hCD]
  apply List.any_eq_true.mpr
  refine ⟨t,List.mem_range.mpr ht,?_⟩
  apply List.any_eq_true.mpr
  refine ⟨y,zks hL hmin y2 y3 y5,?_⟩
  apply decide_eq_true
  rw [← zbJ hD he]
  exact ⟨hyz,z3,z5,z2,he⟩
def zbB (x C D q:Nat) : Bool:=
  let lo:=Nat.clog q x
  let hi:=Nat.log q (zaA C D)+1
  (List.range' lo (hi-lo)).any fun m =>
    let v:=q^m
    let N:=D*(v+1)
    let E:=C*v-N
    decide (0<E∧N % E=0∧E*x≤N)
theorem zbw {x C D q v w m:Nat}
    (hq:q.Prime) (hD:0<D) (hv:v=q^m) (hxv:x≤v)
    (hxw:x≤w) (hup:v≤zaA C D)
    (hbal:C*(v*w)=D*((v+1)*(w+1))) :
    zbB x C D q=true:=by
  let N:=D*(v+1)
  let E:=C*v-N
  have heq:E*w=N:=by
    dsimp only [E,N]
    rw [Nat.sub_mul,Nat.mul_assoc C,hbal,
      show D*((v+1)*(w+1))=D*(v+1)*w+D*(v+1) by ring,Nat.add_sub_cancel_left]
  have hE:0<E:=by
    by_contra hn
    have hz:E=0:=by omega
    rw [hz,Nat.zero_mul] at heq
    exact (Nat.ne_of_gt (Nat.mul_pos hD (Nat.succ_pos v))) heq.symm
  have hmod:N%E=0:=Nat.dvd_iff_mod_eq_zero.mp ⟨w,heq.symm⟩
  have hlow:E*x≤N:=(Nat.mul_le_mul_left E hxw).trans_eq heq
  have hlo:=(Nat.clog_le_iff_le_pow hq.one_lt).mpr (hv ▸ hxv)
  have hhi:=Nat.le_log_of_pow_le hq.one_lt (hv ▸ hup)
  unfold zbB
  dsimp only
  refine List.any_eq_true.mpr ⟨m,List.mem_range'_1.mpr ⟨hlo,by omega⟩,?_⟩
  rw [←hv]
  exact decide_eq_true ⟨hE,hmod,hlow⟩
theorem zcK {x C D q y z:Nat}
    (hq:q.Prime) (hD:0<D) (hy0:0<y)
    (hxy:x≤y) (hxz:x≤z) (hyz:y<z)
    (hbal:C*(y*z)=D*((y+1)*(z+1)))
    (hw:∃ v∈([y,z] : List Nat),IsPrimePow v∧v.minFac=q) :
    zbB x C D q=true:=by
  obtain ⟨v,vm,hp,hm⟩:=hw
  obtain ⟨k,_,hv⟩:=eq_minFac_pow_of_isPrimePow hp
  rw [hm] at hv
  obtain ⟨hyl,hzl⟩:=zbv hD hy0 hyz hbal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at vm
  rcases vm with rfl | rfl
  · exact zbw hq hD hv hxy hxz hyl hbal
  · exact zbw hq hD hv hxz hxy hzl (by simpa [Nat.mul_comm] using hbal)
def zcc (x C D:Nat) : Bool:=
  if D<C then
    let lo:=max x (D/(C-D)+1)
    let up:=2*D/(C-D)
    decide (up*(D*(up+1)/((C-D)*lo-D))<D)
  else true
theorem zdK {x C D y z:Nat}
    (hD:0<D) (hcop:Nat.Coprime C D)
    (hx:x≤y) (hy0:0<y) (hyz:y<z)
    (hbal:C*(y*z)=D*((y+1)*(z+1)))
    (hcheck:zcc x C D=true) : False:=by
  have hCD:D<C:=by
    by_contra hn
    have hlt:y*z<(y+1)*(z+1):=
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self z) hy0).trans_le
        (Nat.mul_le_mul_right (z+1) (Nat.le_succ y))
    have hh:=(Nat.mul_le_mul_right (y*z) (Nat.le_of_not_gt hn)).trans_lt
      (Nat.mul_lt_mul_of_pos_left hlt hD)
    exact (Nat.ne_of_lt hh) hbal
  obtain ⟨hl,hu⟩:=zdr hCD hD hyz hbal
  let lo:=max x (D/(C-D)+1)
  let up:=2*D/(C-D)
  have hlo:lo≤y:=max_le hx hl
  have hL:D/(C-D)<lo:=(Nat.lt_succ_self _).trans_le (le_max_right _ _)
  have hDelta:0<C-D:=Nat.sub_pos_of_lt hCD
  have hPos:0<(C-D)*lo-D:=Nat.sub_pos_of_lt
    (by simpa only [Nat.mul_comm lo (C-D)] using (Nat.div_lt_iff_lt_mul hDelta).mp hL)
  have hden (v:Nat) : C*v - D*(v+1)=(C-D)*v-D:=by
    rw [Nat.mul_add,Nat.mul_one,Nat.sub_mul,Nat.sub_sub]
  have hmon:(C-D)*lo-D≤C*y-D*(y+1):=by
    rw [hden]
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hlo) _
  have hsv:z≤D*(up+1)/((C-D)*lo-D):=by
    rw [zbJ hD hbal]
    exact (Nat.div_le_div_right (Nat.mul_le_mul_left D (Nat.succ_le_succ hu))).trans
      (Nat.div_le_div_left hmon hPos)
  have hv:D∣y*z:=
    hcop.symm.dvd_of_dvd_mul_left (by rw [hbal]; exact dvd_mul_right D _)
  have hh:D≤up*(D*(up+1)/((C-D)*lo-D)):=
    (Nat.le_of_dvd (Nat.mul_pos hy0 (hy0.trans hyz)) hv).trans (Nat.mul_le_mul hu hsv)
  unfold zcc at hcheck
  rw [if_pos hCD] at hcheck
  exact (not_lt_of_ge hh) (of_decide_eq_true hcheck)
inductive zbh where
  | up:Nat→zbh
  | manyPrimes:Nat→Nat→Nat→zbh
  | mpw:Nat→zbh
  | wheel:zbh
  | ld:zbh
def zbf (D p:Nat) : Bool:=
  decide (2≤p∧p.minFac=p∧p∣D)
theorem za0 {D p:Nat} (hD:0<D)
    (h:zbf D p=true) : p∈D.primeFactors:=by
  have hh:2≤p∧p.minFac=p∧p∣D:=of_decide_eq_true h
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_def_minFac.mpr ⟨hh.1,hh.2.1⟩,hh.2.2,hD.ne'⟩
def zbu (x C D:Nat) (old:Finset Nat) : zbh→Bool
  | .up p => zbf D p && decide (p∈old)
  | .manyPrimes p q r =>
    zbf D p && zbf D q && zbf D r && decide (p<q∧q< r)
  | .mpw p => zbf D p && !zbB x C D p
  | .wheel => decide (3∈old∧5∈old) && !zdy x C D
  | .ld => zcc x C D
def zce (x A B:Nat) (old:Finset Nat) (plans:Nat→zbh) : Bool:=
  let lo:=Nat.clog 2 (max x (max 1024 (2^(padicValNat 2 B+2-padicValNat 2 A))))
  let hi:=Nat.log 2 (zaG A B)+1
  (List.range' lo (hi-lo)).all fun k =>
    let e:=2^k
    let g:=Nat.gcd (A*e) (B*(e+1))
    zbu x (A*e/g) (B*(e+1)/g) old (plans k)
theorem zcq {x A B:Nat} {xs:List Nat} {used:Finset Nat}
    (h2:2∉used)
    (plans:Nat→zbh) (checks:zce x A B used plans=true) :
    ¬ zaa 3 x A B used xs:=by
  intro h
  obtain ⟨k,y,z,hle,hxe,hBound,hperm,hyz,hfrac⟩:=zbl h h2
  have hk:k≠0:=by
    intro hk0
    simp [hk0] at hle
  have hxeMem:(2^k:Nat)∈xs:=hperm.mem_iff.mpr List.mem_cons_self
  have hyMem:y∈xs:=hperm.mem_iff.mpr (by simp)
  have hzMem:z∈xs:=hperm.mem_iff.mpr (by simp)
  have hPair:((2^k:Nat)::[y,z]).Pairwise Nat.Coprime:=
    (hperm.pairwise_iff Nat.Coprime.symm).mp h.coprime_components
  have hdy:=zaJ h hxeMem (Nat.prime_two.pow_minFac hk)
  have hno2 (u:Nat) (hu:u∈[y,z]) : u%2≠0:=by
    intro hdu
    have hc:=(List.pairwise_cons.mp hPair).1 u hu
    have hd:=Nat.dvd_gcd (dvd_pow_self (2:Nat) hk) (Nat.dvd_iff_mod_eq_zero.mpr hdu)
    rw [hc.gcd_eq_one] at hd
    exact Nat.prime_two.not_dvd_one hd
  have hnoUsed (u p:Nat) (hu:u∈xs) (hp:p.Prime) (hpu:p∈used) : u%p≠0:=by
    intro hd
    have hm:=mF1052 (h.prime_power u hu) hp (Nat.dvd_iff_mod_eq_zero.mpr hd)
    exact h.fresh u hu (hm.symm ▸ hpu)
  let g:=Nat.gcd (A*2^k) (B*(2^k+1))
  obtain ⟨hd,hb⟩:=hfrac g rfl
  have hklo:=(Nat.clog_le_iff_le_pow Nat.prime_two.one_lt).mpr
    (max_le hxe (max_le hle hdy))
  have hkhi:=Nat.le_log_of_pow_le Nat.prime_two.one_lt hBound
  let C:=A*2^k/g
  let D:=B*(2^k+1)/g
  have heq0:A*((2^k:Nat)::[y,z]).prod =
      B*(((2^k:Nat)::[y,z]).map (·+1)).prod:=by
    rw [← hperm.prod_eq,← (hperm.map (·+1)).prod_eq]
    exact h.balance
  obtain ⟨_,hred,heq⟩:=step_balance_reduced h.den_pos heq0
  have hpp (u:Nat) (hu:u∈[y,z]) : IsPrimePow u:=
    h.prime_power u (hperm.mem_iff.mpr (List.mem_cons_of_mem _ hu))
  have hms:=mandatory_components_bound (A:=C) (B:=D) (xs:=[y,z])
    hd hred hpp (List.pairwise_cons.mp hPair).2 (by simpa using heq)
  unfold zce at checks
  dsimp only at checks
  have hexp:zbu x C D used (plans k)=true:=
    List.all_eq_true.mp checks k (List.mem_range'_1.mpr ⟨hklo,by omega⟩)
  generalize plans k=plan at hexp
  cases plan with
  | up p =>
    simp only [zbu,Bool.and_eq_true] at hexp
    obtain ⟨u,hu,hr,_⟩:=hms.2 p (za0 hd hexp.1)
    exact h.fresh u (hperm.mem_iff.mpr (List.mem_cons_of_mem _ hu)) (hr.symm ▸ of_decide_eq_true hexp.2)
  | manyPrimes p q r =>
    simp only [zbu,Bool.and_eq_true,and_assoc] at hexp
    obtain ⟨hhp,hhq,hhr,ho⟩:=hexp
    obtain ⟨hpq,hqr⟩ : p<q∧q< r:=of_decide_eq_true ho
    have hu:({p,q,r} : Finset Nat) ⊆ D.primeFactors:=by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact za0 hd hhp
      · exact za0 hd hhq
      · exact za0 hd hhr
    have hcard:=(Finset.card_le_card hu).trans hms.1
    have h3:({p,q,r} : Finset Nat).card=3:=by simp [hpq.ne,(hpq.trans hqr).ne,hqr.ne]
    rw [h3] at hcard
    simp at hcard
  | mpw p =>
    simp only [zbu,Bool.and_eq_true] at hexp
    have hp:=za0 hd hexp.1
    obtain ⟨u,hu,hr,_⟩:=hms.2 p hp
    have hh:=zcK (Nat.prime_of_mem_primeFactors hp) hd
      (h.prime_power y hyMem).pos (h.lower y hyMem) (h.lower z hzMem) hyz hb
      ⟨u,hu,hpp u hu,hr⟩
    have hbad:=hexp.2
    rw [hh] at hbad
    contradiction
  | wheel =>
    change (decide (3∈used∧5∈used) && !zdy x C D)=true at hexp
    obtain ⟨hx0,hx1⟩:=Bool.and_eq_true_iff.mp hexp
    obtain ⟨h3,h5⟩ : 3∈used∧5∈used:=of_decide_eq_true hx0
    have hh:zdy x C D=true:=
      zed hd (h.lower y hyMem) (h.prime_power y hyMem).pos hyz hb
        (hno2 y (by simp)) (hnoUsed y 3 hyMem (by decide) h3) (hnoUsed y 5 hyMem (by decide) h5)
        (hno2 z (by simp)) (hnoUsed z 3 hzMem (by decide) h3) (hnoUsed z 5 hzMem (by decide) h5)
    rw [hh] at hx1
    contradiction
  | ld => exact zdK hd hred (h.lower y hyMem) (h.prime_power y hyMem).pos hyz hb hexp
def zfN (x A B q k:Nat) : zbh:=
  let e:=2^k
  let g:=Nat.gcd (A*e) (B*(e+1))
  let C:=A*e/g
  let D:=B*(e+1)/g
  if zcc x C D then .ld else .mpw q
structure zdj where
  x:Nat
  a:Nat
  b:Nat
  q:Nat
  old:List Nat
def zcD (s:zdj) : Bool:=
  decide (2∉s.old.toFinset) &&
    zce s.x s.a s.b s.old.toFinset (zfN s.x s.a s.b s.q)
theorem zfH (s:zdj) (h:zcD s=true)
    (xs:List Nat) : ¬ zaa 3 s.x s.a s.b s.old.toFinset xs:=by
  obtain ⟨h0,h1⟩:=Bool.and_eq_true_iff.mp h
  exact zcq (of_decide_eq_true h0) _ h1
structure zbs where
  p:Nat
  e:Nat
def zc9 (B:Nat) (q:zbs) : Prop:=
  2<q.p∧q.p.minFac=q.p∧0<q.e∧zaE q.p B q.e
instance (B:Nat) (q:zbs) : Decidable (zc9 B q):=by
  unfold zc9
  infer_instance
def zbC (p:Nat) : List zbs→Nat
  | [] => 1
  | q::rest =>
    if q.p=p then max (p^q.e) (zbC p rest) else zbC p rest
theorem zfI {rows:List zbs} {r a b p:Nat}
    (hb:b≠0) (hp:2<p)
    (hs:∀ q∈rows,zc9 b q) :
    zbC p rows≤zas r a b p:=by
  induction rows with
  | nil =>
    simp only [zbC,zas,if_neg hp.ne']
    exact Nat.one_le_pow _ _ (by omega)
  | cons q qs ih =>
    have ht:=ih (fun z hz => hs z (List.mem_cons_of_mem q hz))
    unfold zbC
    split
    · rename_i hqp
      have ⟨h0,h1,_,hv⟩:=hs q List.mem_cons_self
      have hpr:q.p.Prime:=Nat.prime_def_minFac.mpr ⟨Nat.le_of_lt h0,h1⟩
      have he:b.factorization q.p=q.e:=
        (Nat.factorization_def _ hpr).trans (zal hpr hb hv)
      rw [hqp] at he
      simp only [max_le_iff]
      refine ⟨?_,ht⟩
      simp [zas,hp.ne',he]
    · exact ht
structure zbG where
  r:Nat
  cut:Nat
  a:Nat
  b:Nat
  old:List Nat
  va:Nat
  vb:Nat
  odds:List zbs
def zbb (s:zbG) : Finset Nat:=
  insert 2 (s.odds.map zbs.p).toFinset
def zbQ (s:zbG) (p:Nat) : Nat:=
  if p=2 then max 1024 (max (2^(s.vb+(s.r-1)-s.va)) (2^s.vb))
  else zbC p s.odds
def ewG (s:zbG) : Prop:=
  2∉s.old.toFinset∧2≤ s.cut∧0< s.a∧0< s.b ∧
  zaE 2 s.a s.va∧zaE 2 s.b s.vb ∧
  s.odds.all (fun q => decide (zc9 s.b q))=true ∧
  s.b*((∏ p∈zbb s,(za4 p (max s.cut (zbQ s p))+1)) *
      (s.cut+1)^(s.r-(zbb s).card)) <
    s.a*((∏ p∈zbb s,za4 p (max s.cut (zbQ s p))) *
      s.cut^(s.r-(zbb s).card))
instance (s:zbG) : Decidable (ewG s):=by
  unfold ewG
  infer_instance
theorem zc1 (s:zbG) (hs:ewG s)
    (xs:List Nat) : ¬ zaa s.r s.cut s.a s.b s.old.toFinset xs:=by
  obtain ⟨htwo,hcut,ha,hb,hva,hvb,hodd,har⟩:=hs
  have hg (q:zbs) (hq:q∈s.odds) : zc9 s.b q:=
    of_decide_eq_true (List.all_eq_true.mp hodd q hq)
  refine zaS (r:=s.r) (cut:=s.cut) (A:=s.a) (B:=s.b)
    (used:=s.old.toFinset) (xs:=xs) (zbb s) (zbQ s) hcut ?_ ?_ har
  · intro p hp
    simp only [zbb,Finset.mem_insert,List.mem_toFinset,List.mem_map] at hp
    rcases hp with rfl | ⟨q,hq,rfl⟩
    · exact Or.inl ⟨rfl,htwo⟩
    · obtain ⟨h0,h1,he,hv⟩:=hg q hq
      exact Or.inr ⟨Nat.prime_def_minFac.mpr ⟨Nat.le_of_lt h0,h1⟩,
        dvd_trans (dvd_pow_self q.p he.ne') hv.1⟩
  · intro p hp
    simp only [zbb,Finset.mem_insert,List.mem_toFinset,List.mem_map] at hp
    rcases hp with rfl | ⟨q,hq,rfl⟩
    · have hA:=zal Nat.prime_two ha.ne' hva
      have hB:=zal Nat.prime_two hb.ne' hvb
      have hBf:s.b.factorization 2=s.vb:=(Nat.factorization_def _ Nat.prime_two).trans hB
      simp [zbQ,zas,hA,hB,hBf]
    · have hq2:=(hg q hq).1
      simp only [zbQ,if_neg hq2.ne']
      exact zfI hb.ne' hq2 hg
structure zdJ where
  x:Nat
  a:Nat
  b:Nat
  old:List Nat
  low:Nat
  plan:Array zbh
def zgZ (s:zdJ) (k:Nat) : zbh:=
  (s.plan[k-s.low]?).getD .wheel
def zcx (s:zdJ) : Bool:=
  decide (2∉s.old.toFinset∧3∈s.old.toFinset∧5∈s.old.toFinset) &&
    zce s.x s.a s.b s.old.toFinset (zgZ s)
theorem zfE (s:zdJ) (h:zcx s=true)
    (xs:List Nat) : ¬ zaa 3 s.x s.a s.b s.old.toFinset xs:=by
  obtain ⟨hl,hr⟩:=Bool.and_eq_true_iff.mp h
  have h0:2∉s.old.toFinset∧3∈s.old.toFinset∧5∈s.old.toFinset:=of_decide_eq_true hl
  exact zcq h0.1 _ hr
def zen (f:Nat→Bool) (lo hi:Nat) : List Nat:=
  (List.range' lo (hi-lo)).filter f
def zap (f:Nat→Bool) (lo hi:Nat) (heads:List Nat) (tile:Nat) : Bool:=
  let low:=lo+tile*128
  let high:=min hi (low+128)
  let got:=zen f low high
  let want:=heads.filter (fun y => decide (low≤y∧y<high))
  zba (got.length+want.length) got want
def zah (f:Nat→Bool) (lo hi:Nat) (heads:List Nat) : Bool:=
  (List.range ((hi-lo+127)/128)).all (zap f lo hi heads)
theorem zes {f:Nat→Bool} {lo hi:Nat} {heads:List Nat}
    (h:zah f lo hi heads=true) {y:Nat}
    (hy:y∈zen f lo hi) : y∈heads:=by
  obtain ⟨hi0,hf⟩:=List.mem_filter.mp hy
  obtain ⟨hlo,hhi⟩:=List.mem_range'_1.mp hi0
  have hh:y<hi:=by omega
  let t:=(y-lo)/128
  have ht:t<(hi-lo+127)/128:=by dsimp only [t]; omega
  have hl:lo+t*128≤y:=by dsimp only [t]; omega
  have hup:y<lo+t*128+128:=by dsimp only [t]; omega
  have hyh:y< min hi (lo+t*128+128):=lt_min hh hup
  have hy' : y∈zen f (lo+t*128) (min hi (lo+t*128+128)):=
    List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨hl,by omega⟩,hf⟩
  have hz:=zeq (List.all_eq_true.mp h t (List.mem_range.mpr ht)) y hy'
  exact List.mem_of_mem_filter hz
inductive zjN where
  | o:Nat→zjN
  | z:Nat→Array zbh→zjN
structure zc8 where
  y:Nat
  tag:zjN
def zcf (a b:Nat) (old:List Nat) (row:zc8) : Bool:=
  let y:=row.y
  let g:=Nat.gcd (a*y) (b*(y+1))
  let C:=a*y/g
  let D:=b*(y+1)/g
  let used:=y.minFac::old
  match row.tag with
  | .o q => zcD ⟨y+1,C,D,q,used⟩
  | .z lo plan => zcx ⟨y+1,C,D,used,lo,plan⟩
theorem zgU {a b:Nat} {old:List Nat} (row:zc8)
    (h:zcf a b old row=true) :
    let y:=row.y
    let g:=Nat.gcd (a*y) (b*(y+1))
    ∀ ws,¬ zaa 3 (y+1) (a*y/g) (b*(y+1)/g) (insert y.minFac old.toFinset) ws:=by
  obtain ⟨y,tag⟩:=row
  let g:=Nat.gcd (a*y) (b*(y+1))
  cases tag with
  | o q =>
    dsimp only
    let t:zdj:=⟨y+1,a*y/g,b*(y+1)/g,q,y.minFac::old⟩
    change zcD t=true at h
    intro ws
    simpa only [t,List.toFinset_cons] using zfH t h ws
  | z lo plan =>
    dsimp only
    let t:zdJ:=⟨y+1,a*y/g,b*(y+1)/g,y.minFac::old,lo,plan⟩
    change zcx t=true at h
    intro ws
    simpa only [t,List.toFinset_cons] using zfE t h ws
structure zaD where
  x:Nat
  a:Nat
  b:Nat
  old:List Nat
  cut:Nat
  va:Nat
  vb:Nat
  odds:List zbs
  nCo:Nat
  dp:Nat
  dq:Nat
  df:Nat
  fl:Nat
  codeCo:Nat
  nFi:Nat
  codeFi:Nat
  nCp:Nat
  codeCp:Nat
  extras:List zc8
def zcn (s:zaD) : zbG:=
  ⟨4,s.cut,s.a,s.b,s.old,s.va,s.vb,s.odds⟩
def zdI (s:zaD) : Prop:=
  ewG (zcn s) ∧
  s.old.all (fun p => decide (2≤p∧p.minFac=p))=true ∧
  s.cut≤ max 1024 (2^(s.vb+3-s.va)) ∧
  zbj s.a s.b s.dp s.dq s.df s.nCo 0 s.fl s.codeCo=true ∧
  zbg s.a s.b s.nFi 0 s.codeFi=true ∧
  zdh s.a s.b s.nCp 0 s.codeCp=true ∧
  s.extras.all (zcf s.a s.b s.old)=true
instance (s:zaD) : Decidable (zdI s):=by
  unfold zdI
  infer_instance
abbrev ewT (f:Nat→Bool) (x n:Nat):=(List.range' x n).all f=true
theorem ewJ {f:Nat→Bool} {s m n:Nat}
    (a:(List.range' s m).all f=true)
    (b:(List.range' (s+m) n).all f=true) :
    (List.range' s (m+n)).all f=true:=by
  simp only [← List.range'_append_1,List.all_append,a,b,Bool.and_self]
instance (s:zc7) (y:ℕ) : Decidable (zfR s y):=
  inferInstanceAs (Decidable (_∧_∧_∧_))
instance (p n e:Nat) : Decidable (zaE p n e):=by
  unfold zaE
  infer_instance
instance (r x A B va vb:Nat) : Decidable (zaP r x A B va vb):=by
  unfold zaP
  infer_instance
instance (r x A B p q va vb vp vq:Nat) :
    Decidable (zaX r x A B p q va vb vp vq):=by
  unfold zaX
  infer_instance
instance (r x A B p q va vb vp vq:Nat) :
    Decidable (zaN r x A B p q va vb vp vq):=by
  unfold zaN
  infer_instance
instance (s:zan) : Decidable (zac s):=by
  unfold zac
  infer_instance
def zkz:List zan:=[⟨4,158,104771909,103546880,[3,7,11,13,19,31,103,157],5,79,0,18,1,1⟩,⟨4,2690,441052469,440729600,[3,7,11,13,19,31,37,2689],5,269,0,16,2,1⟩,⟨4,314,41539795,41156608,[3,5,7,11,13,19,127,313],157,157,0,18,1,1⟩,⟨6,68,297011,278528,[3,7,11,13,31,67],17,17,0,14,1,1⟩]
theorem zn9:zkz.all (fun s => decide (zac s))=true:=by decide +kernel
def zky:List zan:=[⟨4,824,52462135,52314112,[3,5,7,11,13,19,61,823],103,103,0,14,1,1⟩,⟨5,74,159505,151552,[3,5,7,13,19,23,73],37,37,0,12,1,1⟩,⟨4,68,1152735,1114112,[3,5,7,13,19,31,37,67],17,17,0,16,1,1⟩,⟨4,734,46725085,46600192,[3,5,7,11,13,19,61,733],31,367,0,12,1,1⟩]
theorem zn8:zky.all (fun s => decide (zac s))=true:=by decide +kernel
def zkx:List zan:=[⟨9,26,75,56,[3,5,13],7,7,0,3,1,1⟩,⟨4,2918,478449257,478085120,[3,7,11,13,19,31,37,2917],1459,1459,0,16,1,1⟩,⟨4,290,5977387,5939200,[3,7,11,13,17,19,37,43],5,29,0,13,2,1⟩,⟨8,38,1443,1216,[3,7,13,37],19,19,0,6,1,1⟩]
theorem zn7:zkx.all (fun s => decide (zac s))=true:=by decide +kernel
def zkg:List zan:=[⟨4,524,36617845,36487168,[3,5,7,11,13,19,67,523],17,131,0,14,1,1⟩,⟨4,464,7644593,7602176,[3,5,7,11,13,19,79,463],29,29,0,18,1,1⟩,⟨4,278,87372725,86540288,[3,5,7,11,13,31,37,277],139,139,0,15,1,1⟩,⟨4,194,1089139337,1080688640,[3,7,11,13,19,31,67,193],5,97,0,17,1,1⟩]
theorem znq:zkg.all (fun s => decide (zac s))=true:=by decide +kernel
def zkf:List zan:=[⟨4,464,35319955,35160064,[3,5,7,11,13,19,73,463],29,37,0,15,1,1⟩,⟨4,80,27093287,26214400,[3,7,13,19,23,31,37,79],5,5,0,20,2,2⟩,⟨4,164,108775931,107479040,[3,7,11,13,19,31,103,163],5,41,0,19,1,1⟩,⟨4,2804,459750863,459407360,[3,7,11,13,19,31,37,2803],701,701,0,17,1,1⟩]
theorem znp:zkf.all (fun s => decide (zac s))=true:=by decide +kernel
def zke:List zan:=[⟨4,68,22977851,22282240,[3,7,13,19,23,31,37,67],5,17,0,18,1,1⟩,⟨4,530,7407587,7380992,[3,5,7,11,13,19,23,67],17,53,0,13,1,1⟩,⟨4,152,2533025,2490368,[3,5,7,11,13,31,61,151],19,19,0,17,1,1⟩,⟨4,314,6473779,6430720,[3,7,11,13,19,37,43,313],157,157,0,13,1,1⟩]
theorem zno:zke.all (fun s => decide (zac s))=true:=by decide +kernel
def zkd:List zan:=[⟨4,3062,502068281,501678080,[3,7,11,13,19,31,37,3061],1531,1531,0,16,1,1⟩,⟨5,212,220495,217088,[3,5,7,11,13,19,211],53,53,0,12,1,1⟩,⟨4,278,5729191,5693440,[3,7,11,13,19,37,43,277],5,139,0,13,1,1⟩,⟨4,290,480029,475136,[3,5,7,11,13,17,19,151],29,29,0,14,1,1⟩]
theorem znn:zkd.all (fun s => decide (zac s))=true:=by decide +kernel
def zkc:List zan:=[⟨4,2648,434163587,433848320,[3,7,11,13,19,31,37,2647],5,331,0,18,1,1⟩,⟨4,284,2350315,2326528,[3,5,7,11,13,19,151,283],71,71,0,15,1,1⟩,⟨4,3110,509941289,509542400,[3,7,11,13,19,31,37,3109],311,311,0,16,1,1⟩,⟨4,830,10568921,10539008,[3,5,7,11,13,19,61,829],83,83,0,12,1,1⟩]
theorem znm:zkc.all (fun s => decide (zac s))=true:=by decide +kernel
def zkb:List zan:=[⟨4,878,55904365,55742464,[3,5,7,11,13,19,61,877],439,439,0,12,1,1⟩,⟨4,164,1701557,1679360,[3,7,11,13,19,37,73,163],41,41,0,13,1,1⟩,⟨4,488,37150795,36978688,[3,5,7,11,13,19,73,487],61,61,0,14,1,1⟩,⟨9,26,275,208,[3,5,11],13,13,0,4,1,1⟩]
theorem znl:zkb.all (fun s => decide (zac s))=true:=by decide +kernel
def zka:List zan:=[⟨4,158,131034241,129433600,[3,7,11,13,19,31,109,157],5,79,0,16,2,1⟩,⟨4,908,57816715,57647104,[3,5,7,11,13,19,61,907],227,227,0,13,1,1⟩,⟨4,662,217634911,216924160,[3,7,11,13,19,31,43,661],331,331,0,17,1,1⟩,⟨4,488,34097305,33980416,[3,5,7,11,13,19,67,487],17,61,0,15,1,1⟩]
theorem znk:zka.all (fun s => decide (zac s))=true:=by decide +kernel
def zj9:List zan:=[⟨4,2972,487306391,486932480,[3,7,11,13,19,31,37,2971],743,743,0,17,1,1⟩,⟨4,194,1284209069,1271398400,[3,7,11,13,19,31,79,193],5,97,0,19,2,1⟩,⟨4,284,89265275,88408064,[3,5,7,11,13,31,37,283],71,71,0,16,1,1⟩,⟨4,164,136041919,134348800,[3,7,11,13,19,31,109,163],5,41,0,17,2,1⟩]
theorem znj:zj9.all (fun s => decide (zac s))=true:=by decide +kernel
def zj8:List zan:=[⟨4,158,965325647,957808640,[3,7,11,13,19,31,73,157],37,79,0,16,1,1⟩,⟨4,488,8040857,7995392,[3,5,7,11,13,19,79,487],61,61,0,17,1,1⟩,⟨4,164,1002217073,994181120,[3,7,11,13,19,31,73,163],37,41,0,17,1,1⟩,⟨4,860,10951391,10919936,[3,5,7,11,13,19,61,859],31,43,0,13,1,1⟩]
theorem zni:zj8.all (fun s => decide (zac s))=true:=by decide +kernel
def zj7:List zan:=[⟨5,80,12957659,12451840,[3,7,11,13,31,37,79],5,19,0,17,1,1⟩,⟨4,212,7031575,6946816,[3,5,7,11,13,31,43,211],53,53,0,17,1,1⟩,⟨4,284,37558345,37224448,[3,5,7,11,13,19,127,283],71,71,0,19,1,1⟩,⟨4,632,207757381,207093760,[3,7,11,13,19,31,43,631],5,79,0,19,1,1⟩]
theorem znh:zj7.all (fun s => decide (zac s))=true:=by decide +kernel
def zj6:List zan:=[⟨4,920,11716331,11681792,[3,5,7,11,13,19,61,919],23,23,0,14,1,1⟩,⟨4,422,29476315,29384704,[3,5,7,11,13,19,67,421],17,211,0,13,1,1⟩,⟨4,158,2633675,2588672,[3,5,7,11,13,31,61,157],79,79,0,15,1,1⟩,⟨4,548,38298205,38158336,[3,5,7,11,13,19,67,547],17,137,0,14,1,1⟩]
theorem zng:zj6.all (fun s => decide (zac s))=true:=by decide +kernel
def zj5:List zan:=[⟨4,410,6240113,6213632,[3,5,7,11,13,19,73,409],37,41,0,12,1,1⟩,⟨4,314,648223,643072,[3,5,7,11,13,19,109,313],157,157,0,12,1,1⟩,⟨4,194,6431725,6356992,[3,5,7,11,13,31,43,193],97,97,0,16,1,1⟩,⟨5,68,36917,34816,[3,5,7,13,19,29,67],0,0,0,11,0,0⟩]
theorem znf:zj5.all (fun s => decide (zac s))=true:=by decide +kernel
def zj4:List zan:=[⟨4,332,6846073,6799360,[3,7,11,13,19,37,43,331],83,83,0,14,1,1⟩,⟨9,18,221,144,[7,13,17],3,3,0,4,2,2⟩,⟨5,128,671957,655360,[3,7,11,13,19,37,127],5,5,0,17,1,1⟩,⟨4,278,573667,569344,[3,5,7,11,13,19,109,277],139,139,0,12,1,1⟩]
theorem zne:zj4.all (fun s => decide (zac s))=true:=by decide +kernel
def zj3:List zan:=[⟨7,62,8723,7936,[3,7,11,13,61],31,31,0,8,1,1⟩,⟨4,842,53609545,53456896,[3,5,7,11,13,19,29,61],421,421,0,12,1,1⟩,⟨4,2858,468607997,468254720,[3,7,11,13,19,31,37,2857],1429,1429,0,16,1,1⟩,⟨5,68,10989407,10584064,[3,7,11,13,31,37,67],17,19,0,15,1,1⟩]
theorem znd:zj3.all (fun s => decide (zac s))=true:=by decide +kernel
def zj2:List zan:=[⟨4,158,1638923,1617920,[3,7,11,13,19,37,73,157],79,79,0,12,1,1⟩,⟨6,74,20075,18944,[3,5,7,11,13,73],37,37,0,9,1,1⟩,⟨4,2708,444004847,443678720,[3,7,11,13,19,31,37,2707],5,677,0,17,1,1⟩,⟨4,284,46903571,46530560,[3,7,11,13,19,31,61,283],71,71,0,17,1,1⟩]
theorem znc:zj2.all (fun s => decide (zac s))=true:=by decide +kernel
def zj1:List zan:=[⟨4,458,7545527,7503872,[3,5,7,11,13,19,79,457],229,229,0,15,1,1⟩,⟨4,290,47897993,47513600,[3,7,11,13,17,19,31,61],5,29,0,16,2,1⟩,⟨4,284,5853289,5816320,[3,7,11,13,19,37,43,283],5,71,0,14,1,1⟩,⟨4,212,1190717099,1180958720,[3,7,11,13,19,31,67,211],5,53,0,18,1,1⟩]
theorem znb:zj1.all (fun s => decide (zac s))=true:=by decide +kernel
def zj0:List zan:=[⟨4,278,2300485,2277376,[3,5,7,11,13,19,151,277],139,139,0,14,1,1⟩,⟨4,230,1292294861,1281228800,[3,7,11,13,19,31,67,229],5,23,0,17,2,1⟩,⟨4,422,6951131,6914048,[3,5,7,11,13,19,79,421],211,211,0,15,1,1⟩,⟨4,212,34970507,34734080,[3,7,11,13,19,31,61,211],5,53,0,17,1,1⟩]
theorem zna:zj0.all (fun s => decide (zac s))=true:=by decide +kernel
def zjZ:List zan:=[⟨4,398,6554867,6520832,[3,5,7,11,13,19,79,397],199,199,0,15,1,1⟩,⟨4,164,2734325,2686976,[3,5,7,11,13,31,61,163],41,41,0,16,1,1⟩,⟨4,284,586093,581632,[3,5,7,11,13,19,109,283],71,71,0,13,1,1⟩,⟨4,788,50167315,50028544,[3,5,7,11,13,19,61,787],197,197,0,13,1,1⟩]
theorem zm9:zjZ.all (fun s => decide (zac s))=true:=by decide +kernel
def zjY:List zan:=[⟨4,212,1403979863,1389363200,[3,7,11,13,19,31,79,211],53,53,0,20,1,1⟩,⟨4,290,7670927,7602176,[3,5,7,11,13,17,19,127],29,29,0,18,1,1⟩,⟨9,18,1309,864,[7,11,17],3,3,0,5,3,3⟩,⟨4,2792,457782611,457441280,[3,7,11,13,19,31,37,2791],349,349,0,18,1,1⟩]
theorem zm8:zjY.all (fun s => decide (zac s))=true:=by decide +kernel
def zjX:List zan:=[⟨4,758,48254965,48123904,[3,5,7,11,13,19,61,757],379,379,0,12,1,1⟩,⟨4,374,2586755,2576384,[3,5,7,11,13,19,73,373],17,37,0,12,1,1⟩,⟨4,542,37878115,37740544,[3,5,7,11,13,19,67,541],17,271,0,13,1,1⟩,⟨4,74,1246913,1212416,[3,5,7,13,19,29,31,73],37,37,0,15,1,1⟩]
theorem zm7:zjX.all (fun s => decide (zac s))=true:=by decide +kernel
def zjW:List zan:=[⟨5,230,47861,47104,[3,5,7,11,13,19,229],23,23,0,11,1,1⟩,⟨4,2594,425306453,425000960,[3,7,11,13,19,31,37,2593],5,1297,0,16,1,1⟩,⟨4,3020,495179399,494796800,[3,7,11,13,19,31,37,3019],151,151,0,17,1,1⟩,⟨4,278,36762055,36438016,[3,5,7,11,13,19,127,277],139,139,0,18,1,1⟩]
theorem zm6:zjW.all (fun s => decide (zac s))=true:=by decide +kernel
def zjV:List zan:=[⟨4,458,31996855,31891456,[3,5,7,11,13,19,67,457],17,229,0,13,1,1⟩,⟨6,74,323609,303104,[3,7,11,13,31,73],37,37,0,13,1,1⟩,⟨4,278,45909149,45547520,[3,7,11,13,19,31,61,277],139,139,0,16,1,1⟩,⟨9,30,203,160,[3,7,29],5,5,0,5,1,1⟩]
theorem zm5:zjV.all (fun s => decide (zac s))=true:=by decide +kernel
def zi9:List zan:=[⟨4,2810,460734989,460390400,[3,7,11,13,19,31,37,53],281,281,0,16,1,1⟩,⟨8,28,165,128,[3,5,7,11],0,0,0,7,0,0⟩,⟨4,48,49930309,47775744,[5,7,11,13,17,19,23,47],3,3,0,16,6,6⟩,⟨4,164,1084591079,1074790400,[3,7,11,13,19,31,79,163],5,41,0,20,2,1⟩]
theorem zlV:zi9.all (fun s => decide (zac s))=true:=by decide +kernel
def zi8:List zan:=[⟨4,692,44047795,43933696,[3,5,7,11,13,19,61,691],31,173,0,13,1,1⟩,⟨4,398,30285145,30158848,[3,5,7,11,13,19,73,397],37,199,0,12,1,1⟩,⟨4,2768,453846107,453509120,[3,7,11,13,19,31,37,2767],5,173,0,19,1,1⟩,⟨4,458,34862245,34705408,[3,5,7,11,13,19,73,457],229,229,0,12,1,1⟩]
theorem zlU:zi8.all (fun s => decide (zac s))=true:=by decide +kernel
def zi7:List zan:=[⟨4,2732,447941351,447610880,[3,7,11,13,19,31,37,2731],683,683,0,17,1,1⟩,⟨5,68,146395,139264,[3,5,7,13,19,23,67],17,17,0,13,1,1⟩,⟨5,68,15193255,14483456,[3,5,7,11,19,31,67],17,17,0,16,1,1⟩,⟨4,422,32115985,31977472,[3,5,7,11,13,19,73,421],37,211,0,12,1,1⟩]
theorem zlT:zi7.all (fun s => decide (zac s))=true:=by decide +kernel
def zi6:List zan:=[⟨4,332,685501,679936,[3,5,7,11,13,19,109,331],83,83,0,13,1,1⟩,⟨4,212,66554675,65994752,[3,5,7,11,13,31,37,211],19,53,0,16,1,1⟩,⟨4,2798,458766737,458424320,[3,7,11,13,19,31,37,2797],1399,1399,0,16,1,1⟩,⟨4,398,27795955,27713536,[3,5,7,11,13,19,67,397],17,199,0,13,1,1⟩]
theorem zlS:zi6.all (fun s => decide (zac s))=true:=by decide +kernel
def zi5:List zan:=[⟨4,230,1526285,1507328,[3,5,7,11,13,31,43,229],23,23,0,16,1,1⟩,⟨5,62,33611,31744,[3,5,7,13,19,29,61],31,31,0,10,1,1⟩,⟨10,18,119,72,[7,17],0,0,0,3,0,0⟩,⟨4,2378,389877917,389611520,[3,7,11,13,19,31,37,2377],29,41,0,16,1,1⟩]
theorem zlR:zi5.all (fun s => decide (zac s))=true:=by decide +kernel
def za6:List zan:=zkz ++ zky ++ zkx ++ zkg ++ zkf ++ zke ++ zkd ++ zkc ++ zkb ++ zka ++ zj9 ++ zj8 ++ zj7 ++ zj6 ++ zj5 ++ zj4 ++ zj3 ++ zj2 ++ zj1 ++ zj0 ++ zjZ ++ zjY ++ zjX ++ zjW ++ zjV ++ zi9 ++ zi8 ++ zi7 ++ zi6 ++ zi5
theorem zdg:za6.all (fun s => decide (zac s))=true:=zak (zak (zak (zak (zak (zak (zak (zak (zak (zak (zak (zak (zak (zak (zak (zak (zak (zak (zak (zak (zak (zak (zak (zak (zak (zak (zak (zak (zak (zn9) zn8) zn7) znq) znp) zno) znn) znm) znl) znk) znj) zni) znh) zng) znf) zne) znd) znc) znb) zna) zm9) zm8) zm7) zm6) zm5) zlV) zlU) zlT) zlS) zlR
theorem zc6 (s:zan) (hm:s∈za6) (xs:List Nat) :
    ¬ zaa s.r s.x s.a s.b s.old.toFinset xs:=
  zb7 s (of_decide_eq_true (List.all_eq_true.mp zdg s hm)) xs
def zck (z:Nat) : Nat:=if z=2 then 2097152 else z
theorem zg3 (xs:List Nat) : ¬ zaa 4 164 919843067 913571840 {3,7,11,13,19,31,67,163} xs:=by
  have hva:=zal Nat.prime_two (by decide:919843067≠0) (by decide:zaE 2 919843067 0)
  have hvb:=zal Nat.prime_two (by decide:913571840≠0) (by decide:zaE 2 913571840 18)
  have f2:(913571840:Nat).factorization 2=18:=(Nat.factorization_def _ Nat.prime_two).trans hvb
  have h5:(5:Nat).Prime:=by decide
  have h17:(17:Nat).Prime:=by decide
  have h41:(41:Nat).Prime:=by decide
  have f5:(913571840:Nat).factorization 5=1:=
    (Nat.factorization_def _ h5).trans (zal h5 (by decide) (by decide))
  have f17:(913571840:Nat).factorization 17=1:=
    (Nat.factorization_def _ h17).trans (zal h17 (by decide) (by decide))
  have f41:(913571840:Nat).factorization 41=1:=
    (Nat.factorization_def _ h41).trans (zal h41 (by decide) (by decide))
  refine zaS {2,5,17,41} zck (by decide) ?_ ?_ (by decide +kernel)
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl,by decide⟩
    · exact Or.inr ⟨h5,by decide⟩
    · exact Or.inr ⟨h17,by decide⟩
    · exact Or.inr ⟨h41,by decide⟩
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · simp [zck,zas,hva,hvb,f2]
    · simp [zck,zas,f5]
    · simp [zck,zas,f17]
    · simp [zck,zas,f41]
def zcj (z:Nat) : Nat:=if z=2 then 524288 else z
theorem zg2 (xs:List Nat) : ¬ zaa 4 2714 444988973 444661760 {3,7,11,13,19,31,37,2713} xs:=by
  have hva:=zal Nat.prime_two (by decide:444988973≠0) (by decide:zaE 2 444988973 0)
  have hvb:=zal Nat.prime_two (by decide:444661760≠0) (by decide:zaE 2 444661760 16)
  have f2:(444661760:Nat).factorization 2=16:=(Nat.factorization_def _ Nat.prime_two).trans hvb
  have h5:(5:Nat).Prime:=by decide
  have h23:(23:Nat).Prime:=by decide
  have h59:(59:Nat).Prime:=by decide
  have f5:(444661760:Nat).factorization 5=1:=
    (Nat.factorization_def _ h5).trans (zal h5 (by decide) (by decide))
  have f23:(444661760:Nat).factorization 23=1:=
    (Nat.factorization_def _ h23).trans (zal h23 (by decide) (by decide))
  have f59:(444661760:Nat).factorization 59=1:=
    (Nat.factorization_def _ h59).trans (zal h59 (by decide) (by decide))
  refine zaS {2,5,23,59} zcj (by decide) ?_ ?_ (by decide +kernel)
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl,by decide⟩
    · exact Or.inr ⟨h5,by decide⟩
    · exact Or.inr ⟨h23,by decide⟩
    · exact Or.inr ⟨h59,by decide⟩
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · simp [zcj,zas,hva,hvb,f2]
    · simp [zcj,zas,f5]
    · simp [zcj,zas,f23]
    · simp [zcj,zas,f59]
def zci (z:Nat) : Nat:=if z=2 then 1048576 else z
theorem zg1 (xs:List Nat) : ¬ zaa 4 158 885983813 880148480 {3,7,11,13,19,31,67,157} xs:=by
  have hva:=zal Nat.prime_two (by decide:885983813≠0) (by decide:zaE 2 885983813 0)
  have hvb:=zal Nat.prime_two (by decide:880148480≠0) (by decide:zaE 2 880148480 17)
  have f2:(880148480:Nat).factorization 2=17:=(Nat.factorization_def _ Nat.prime_two).trans hvb
  have h5:(5:Nat).Prime:=by decide
  have h17:(17:Nat).Prime:=by decide
  have h79:(79:Nat).Prime:=by decide
  have f5:(880148480:Nat).factorization 5=1:=
    (Nat.factorization_def _ h5).trans (zal h5 (by decide) (by decide))
  have f17:(880148480:Nat).factorization 17=1:=
    (Nat.factorization_def _ h17).trans (zal h17 (by decide) (by decide))
  have f79:(880148480:Nat).factorization 79=1:=
    (Nat.factorization_def _ h79).trans (zal h79 (by decide) (by decide))
  refine zaS {2,5,17,79} zci (by decide) ?_ ?_ (by decide +kernel)
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl,by decide⟩
    · exact Or.inr ⟨h5,by decide⟩
    · exact Or.inr ⟨h17,by decide⟩
    · exact Or.inr ⟨h79,by decide⟩
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · simp [zci,zas,hva,hvb,f2]
    · simp [zci,zas,f5]
    · simp [zci,zas,f17]
    · simp [zci,zas,f79]
example:zme 4 908 148767047 148766720 {3,7,11,13,19,31,37,907}=[]:=by decide +kernel
instance (s:zc7) (y:ℕ) : Decidable (zfR s y):=
  inferInstanceAs (Decidable (_∧_∧_∧_))
instance (p n e:Nat) : Decidable (zaE p n e):=by
  unfold zaE
  infer_instance
instance (r x A B va vb:Nat) : Decidable (zaP r x A B va vb):=by
  unfold zaP
  infer_instance
instance (r x A B p q va vb vp vq:Nat) :
    Decidable (zaX r x A B p q va vb vp vq):=by
  unfold zaX
  infer_instance
instance (r x A B p q va vb vp vq:Nat) :
    Decidable (zaN r x A B p q va vb vp vq):=by
  unfold zaN
  infer_instance
def zdb:Finset Nat:={3,7,11,13,19,37,79,109}
def zdp:List Nat:=[3,7,11,13,19,37,79,109]
theorem zmc:zdp.all (fun p => decide (2≤p∧p.minFac=p))=true:=by
  decide +kernel
theorem zoi (ws:List Nat) : ¬ zaa 4 210 4141891 4096000 zdb ws:=
  zbm (p:=5) (q:=5) (va:=0) (vb:=15) (vp:=3) (vq:=3)
    (by decide) (by decide) (by decide) (by decide +kernel)
theorem zmd {y:Nat} {xs:List Nat}
    (h:zaa 4 110 4141891 4096000 zdb (y::xs)) : y∈[127,157,163,193,199]:=by
  have va:=zal Nat.prime_two (by decide:4141891≠0) (by decide:zaE 2 4141891 0)
  have vb:=zal Nat.prime_two (by decide:4096000≠0) (by decide:zaE 2 4096000 15)
  have he:210≤ max 1024 (2^(padicValNat 2 4096000+(4-1)-padicValNat 2 4141891)):=by
    rw [va,vb]; decide
  have hv:zaa 4 110 4141891 4096000 zdp.toFinset (y::xs):=by
    have hu:zdp.toFinset=zdb:=by decide
    rwa [hu]
  have hc:¬ zaa 4 210 4141891 4096000 zdp.toFinset (y::xs):=by
    have hu:zdp.toFinset=zdb:=by decide
    rw [hu]
    exact zoi _
  have hh:=zbA (r:=2) (cut:=210) (old:=zdp) hv (by decide) hc (by decide) he
    (fun p hp => Nat.prime_def_minFac.mpr (of_decide_eq_true (List.all_eq_true.mp zmc p hp)))
  have ht:(List.range' (zay 110 4141891 4096000) (210-zay 110 4141891 4096000)).filter
      (zbz 4 110 4141891 4096000 zdp)=[127,157,163,193,199]:=by decide +kernel
  rw [ht] at hh
  exact hh
def zdq (y:Nat) : List Nat:=
  if y=157 then [51281920000] else []
theorem zeo {x A B:Nat} {used:Finset Nat} {out:List Nat}
    (htwo:2∉used) (hp:5∣B) (hb:B≠0)
    (hresult:zaL x A B 5 used=out) :
    zda 3 x A B used out:=by
  intro xs h
  have hm:=zaM h htwo
    (Nat.mem_primeFactors.mpr ⟨by decide,hp,hb⟩) (by decide)
  rwa [hresult] at hm
theorem zfU (y:Nat) (hy:y∈[127,157,163,193,199]) :
    let g:=Nat.gcd (4141891*y) (4096000*(y+1))
    zda 3 (y+1) (4141891*y/g) (4096000*(y+1)/g)
      (insert y.minFac zdb) (zdq y):=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl
  all_goals exact zeo (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
theorem zd5:zda 4 110 4141891 4096000 zdb [8051261440000]:=by
  have h:=zi4 (r:=3) (out:=zdq)
    (ys:=[127,157,163,193,199]) (fun h => zmd h) zfU
  have he:([127,157,163,193,199] : List Nat).flatMap
      (fun y => (zdq y).map (fun n => y*n))=[8051261440000]:=by decide +kernel
  simpa only [he] using h
instance (a b y p:Nat) : Decidable (zcU a b y p):=by
  unfold zcU
  infer_instance
instance (a b:Nat) (r:zcT) : Decidable (zdk a b r):=by
  unfold zdk
  infer_instance
instance (p n e:Nat) : Decidable (zaE p n e):=by
  unfold zaE
  infer_instance
instance (A B x p q va vb vp vq:Nat) :
    Decidable (zbr A B x p q va vb vp vq):=by
  unfold zbr
  infer_instance
instance (r x A B p q va vb vp vq:Nat) :
    Decidable (zaX r x A B p q va vb vp vq):=by
  unfold zaX
  infer_instance
instance (r x A B p q va vb vp vq:Nat) :
    Decidable (zaN r x A B p q va vb vp vq):=by
  unfold zaN
  infer_instance
instance (s:zdH) : Decidable (zbF s):=by
  unfold zbF
  infer_instance
def zbY:List Nat:=[1,5,11,13,17,19,23,25,29,31,37,41]
theorem zjb :
    ∀ z:Fin 42,z.val%2≠0→z.val%3≠0→z.val%7≠0→z.val∈zbY:=
  by decide +kernel
theorem zkr {lo hi y:Nat}
    (hlo:lo≤y) (hhi:y<hi) (h2:y%2≠0) (h3:y%3≠0) (h7:y%7≠0) :
    y∈zbx 42 zbY lo hi:=by
  apply zcY hlo hhi
  apply zjb ⟨y%42,Nat.mod_lt _ (by decide)⟩
  · simpa only [Nat.mod_mod_of_dvd y (by decide:2∣42)] using h2
  · simpa only [Nat.mod_mod_of_dvd y (by decide:3∣42)] using h3
  · simpa only [Nat.mod_mod_of_dvd y (by decide:7∣42)] using h7
def zdi:Nat→Nat→List (Nat × Nat)→Bool
  | lo,hi,[] => lo == hi
  | lo,hi,(s,n)::tail => (lo == s) && zdi (s+n) hi tail
theorem zfK {lo hi y:Nat} {spans:List (Nat × Nat)}
    (h:zdi lo hi spans=true) (hlo:lo≤y) (hhi:y<hi) :
    ∃ p∈spans,p.1≤y∧y<p.1+p.2:=by
  induction spans generalizing lo with
  | nil =>
    have he:lo=hi:=beq_iff_eq.mp (show (lo == hi)=true from h)
    omega
  | cons p tail ih =>
    obtain ⟨s,w⟩:=p
    have hh:((lo == s) && zdi (s+w) hi tail)=true:=h
    obtain ⟨he,hr⟩:=Bool.and_eq_true_iff.mp hh
    have hls:lo=s:=beq_iff_eq.mp he
    have hs:s≤y:=hls ▸ hlo
    by_cases hn:y< s+w
    · exact ⟨(s,w),List.mem_cons_self,hs,hn⟩
    · obtain ⟨k,hk,h1,h2⟩:=ih hr (by omega)
      exact ⟨k,List.mem_cons_of_mem _ hk,h1,h2⟩
def zbt:Finset Nat:={3,7,11,13,19,31,37,919}
def zei:List Nat:=[3,7,11,13,19,31,37,919]
theorem zjt :
    zei.all (fun p => decide ((2≤p∧p.minFac=p)∧p∈zbt))=true:=
  by decide +kernel
theorem zjs (p:Nat) (hp:p∈zei) : p.Prime∧p∈zbt:=by
  obtain ⟨hl,hr⟩:=of_decide_eq_true (List.all_eq_true.mp zjt p hp)
  exact ⟨Nat.prime_def_minFac.mpr hl,hr⟩
theorem zju (xs:List Nat) : ¬ zaa 4 100315 150735299 150732800 zbt xs:=
  zbm (p:=5) (q:=23) (va:=0) (vb:=18) (vp:=2) (vq:=1)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem zdU :
    100315≤ max 1024 (2 ^ (padicValNat 2 150732800+(4 - 1) - padicValNat 2 150735299)):=
  zcN (va:=0) (vb:=18) (by decide) (by decide) (by decide) (by decide) (by decide)
structure zag where
  start:Nat
  width:Nat
  nCo:Nat
  dp:Nat
  dq:Nat
  df:Nat
  fl:Nat
  codeCo:Nat
  nFi:Nat
  codeFi:Nat
def zab (row:zag) : Prop:=
  zbj 150735299 150732800 row.dp row.dq row.df row.nCo 0 row.fl row.codeCo=true ∧
  zbg 150735299 150732800 row.nFi 0 row.codeFi=true ∧
  (zbx 42 zbY row.start (row.start+row.width)).filter
      (zav 150735299 150732800 zei) =
    zbU row.nCo row.dp row.dq row.df row.fl row.codeCo row.nFi row.codeFi 0 0
instance (row:zag) : Decidable (zab row):=by
  unfold zab
  infer_instance
theorem zf8 (row:zag) (hrow:zab row) {y:Nat}
    {ys:List Nat}
    (h4:zaa 4 920 150735299 150732800 zbt (y::ys))
    (hwithin:row.start≤y∧y< row.start+row.width) : False:=by
  have htwo:2∉zbt:=by decide
  have hhi:y<100315:=zaW h4 (by decide) (zju _)
  have hp:=h4.prime_power y List.mem_cons_self
  have hm:y.minFac≠2:=by
    intro heq
    have h1024:=zaZ h4 htwo heq
    have hdy:=zaJ h4 List.mem_cons_self heq
    exact (Nat.not_le_of_lt hhi) (zdU.trans (max_le h1024 hdy))
  have no2:y%2≠0:=
    fun h => hm ((Nat.minFac_eq_two_iff y).mpr (Nat.dvd_iff_mod_eq_zero.mpr h))
  have noP (p:Nat) (hprime:p.Prime) (hu:p∈zbt) : y%p≠0:=by
    intro hn
    have he:=mF1052 hp hprime (Nat.dvd_iff_mod_eq_zero.mpr hn)
    exact h4.fresh y List.mem_cons_self (he.symm ▸ hu)
  have hcheckY:=zb4 (cut:=100315) (old:=zei) h4
    (by decide) (zju _) htwo zdU zjs
  have hf:=(List.mem_filter.mp hcheckY).2
  have hy:y∈(zbx 42 zbY row.start (row.start+row.width)).filter
        (zav 150735299 150732800 zei):=
    List.mem_filter.mpr ⟨zkr hwithin.1 hwithin.2 no2
      (noP 3 (by decide) (by decide)) (noP 7 (by decide) (by decide)),hf⟩
  obtain ⟨hco,hfi,hscan⟩:=hrow
  rw [hscan] at hy
  have hc2:2∉insert y.minFac zbt:=by
    simpa [Finset.mem_insert,hm.symm] using htwo
  have hs:=zaV (r:=3) h4
  rcases zcR hy with hleft | hright | hempty
  · obtain ⟨r,hr,hy'⟩:=List.mem_map.mp hleft
    have hno:=zcE (xs:=ys) (used:=zbt) h4.den_pos
      (by rw [hy']; exact hc2) hco hr
    dsimp only at hno
    rw [hy'] at hno
    exact hno hs
  · obtain ⟨r,hr,hy'⟩:=List.mem_map.mp hright
    have hno:=zcM (a:=150735299) (b:=150732800) (xs:=ys)
      (used:=insert r.y.minFac zbt) (by rw [hy']; exact hc2)
      (zgT hfi r hr)
    dsimp only at hno
    rw [hy'] at hno
    exact hno hs
  · simp [zbp] at hempty
theorem zgS {slices:List zag}
    (hchain:zdi 60318 100315 (slices.map (fun p => (p.start,p.width)))=true)
    (hvalid:slices.all (fun p => decide (zab p))=true)
    (xs:List Nat) : ¬ zaa 4 920 150735299 150732800 zbt xs:=by
  intro h4
  cases xs with
  | nil =>
    have hlen:=h4.length_eq
    simp at hlen
  | cons y ys =>
    have hlow:zay 920 150735299 150732800=60318:=by decide +kernel
    have hylo:60318≤y:=hlow ▸ zbe (r:=2) h4
    have hyhi:y<100315:=zaW h4 (by decide) (zju _)
    obtain ⟨piece,hpiece,hlo,hhi⟩:=zfK hchain hylo hyhi
    obtain ⟨row,hr,he⟩:=List.mem_map.mp hpiece
    have hrow:=of_decide_eq_true (List.all_eq_true.mp hvalid row hr)
    subst piece
    exact zf8 row hrow h4 ⟨hlo,hhi⟩
def zi3:List zag:=[⟨60318,256,5,5,23,15083,0x4920,0x76831e651801ebeb2401ebd90603d7ab,0,0x0⟩,⟨60574,256,13,5,23,73,0x4924924920,0x59512711e0ae506111801ed9f063ba730291e09bd0c01ecef06351807b306019d0c03d9ad,0,0x0⟩]
theorem zn6:zi3.all (fun s => decide (zab s))=true:=by decide +kernel
def zi2:List zag:=[⟨60830,256,9,5,23,17,0x4824920,0x1eec106779f5a1202a50601ee85120bf31206b70c2fc91e03dbbb,0,0x0⟩,⟨61086,256,7,5,23,47,0x124920,0x17fb2a01efb92401efa71e2b4e01eef1182fe11e03ddab,0,0x0⟩]
theorem zn5:zi2.all (fun s => decide (zab s))=true:=by decide +kernel
def zi1:List zag:=[⟨61342,256,8,5,23,2789,0x924920,0x1f0bd2a06810c789124111e07df3c2f121d0603dfad,0,0x0⟩,⟨61598,256,12,5,23,15401,0x924924920,0x78e51802990607e554309d0609a30601f18b1e05bd0601f0f91801f0ed0678b52a3d0603e1a3,0,0x0⟩]
theorem zn4:zi1.all (fun s => decide (zab s))=true:=by decide +kernel
def zi0:List zag:=[⟨61854,256,9,5,23,30931,0x4924920,0x3ccf3616830603a318798906113001ad063cbd12293003e3a5,0,0x0⟩,⟨62110,256,7,5,23,1553,0x124920,0x6d1879dd0c3ced4e1d5a07cb0601f2dd1203e5a7,0,0x0⟩]
theorem zn3:zi0.all (fun s => decide (zab s))=true:=by decide +kernel
def ziZ:List zag:=[⟨62366,256,8,5,23,41,0x924920,0x183241d127a9918350601f4a32401f4911801f4854803e7c1,0,0x0⟩,⟨62622,256,9,5,23,31327,0x4924920,0x318f2a71242f1201f59b2a7ac31e6b127ab71801f10603e9bd,1,0x2021500030003ea97⟩]
theorem zn2:ziZ.all (fun s => decide (zab s))=true:=by decide +kernel
def zgR:List zag:=[⟨62878,256,8,5,23,17,0x824824,0x4df181e2f067b97243dc71e0c319b063dc103ec87,0,0x0⟩,⟨63134,256,10,5,23,79,0x24924920,0x590613851816bf06471201f7a9241d1e3b06671e7bbb0c03eddf,0,0x0⟩]
theorem zm4:zgR.all (fun s => decide (zab s))=true:=by decide +kernel
def zgQ:List zag:=[⟨63390,256,10,5,23,31699,0x24924920,0x3e8f1231d70c532401f89b2a7f06351e3dfd183d1e110c03efa5,1,0x1021d00030003efff⟩,⟨63646,256,11,5,23,1447,0x124924920,0x593c0189121f95181d0601a70c01f993480295063e9b0601f8e9067cb31803f1b3,0,0x0⟩]
theorem zm3:zgQ.all (fun s => decide (zab s))=true:=by decide +kernel
def zgP:List zag:=[⟨63902,256,8,5,23,1229,0x924920,0x1facd1e112a01b330652416dd3009ff2401f9d50603f3a3,0,0x0⟩,⟨64158,256,6,5,23,61,0x24920,0x1fbbf3611181fb3180cc72a01faf74203f5ab,0,0x0⟩]
theorem zm2:zgP.all (fun s => decide (zab s))=true:=by decide +kernel
def zgO:List zag:=[⟨64414,256,9,5,23,67,0x4924920,0x3b1e11066b064f1e02ef0c199d4201fc811832b12403f7c5,0,0x0⟩,⟨64670,256,7,5,23,32359,0x124920,0x1e31e7edf0c06ab1e0a91421fd1247ebb1e03f9cd,0,0x0⟩]
theorem zm1:zgO.all (fun s => decide (zab s))=true:=by decide +kernel
def zgN:List zag:=[⟨64926,256,10,5,23,2029,0x24924920,0x19bb0601fecb061fe9422b0c029b24178d2a7efd2a491202e11803fb9f,1,0x1031700030003fcdf⟩,⟨65182,256,10,5,23,16301,0x24924920,0x1ffcf1219c70601ffc32a3b12293c01ff87063fe1123d0c433603fdb3,0,0x0⟩]
theorem zm0:zgN.all (fun s => decide (zab s))=true:=by decide +kernel
def zgM:List zag:=[⟨65438,256,11,5,23,1637,0x124924920,0x280c71e02f51233a31e292403bb0602808b06110c1d1201b51801ffed1203ffc7,0,0x0⟩,⟨65694,256,10,5,23,16427,0x24924920,0x593120281ad1e650c06b71e33b53001831e0180b10c35061d060481ab,0,0x0⟩]
theorem zmZ:zgM.all (fun s => decide (zab s))=true:=by decide +kernel
def zgL:List zag:=[⟨65950,256,6,5,23,1031,0x24920,0x3fd3c04d90640c72453120aa9420483bf,0,0x0⟩,⟨66206,256,5,5,23,33151,0x4920,0x9fd2a02839d1240e50629240485fd,0,0x0⟩]
theorem zmY:zgL.all (fun s => decide (zab s))=true:=by decide +kernel
def zgK:List zag:=[⟨66462,256,8,5,23,67,0x924920,0x284c5360182952a0284951e11126b1833fd060181f73c04879f,0,0x0⟩,⟨66718,256,11,5,23,73,0x124924920,0x285cf186706048b0c1d2a34a10605d71e0285935a0182b3182f063d0c0489a1,0,0x0⟩]
theorem zmX:zgK.all (fun s => decide (zab s))=true:=by decide +kernel
def zgJ:List zag:=[⟨66974,256,6,5,23,47,0x24920,0x1aa11e34bf240286a90c3b540285f924048bcd,0,0x0⟩,⟨67230,256,8,5,23,191,0x924920,0x287cb181d0641ef1204e51e02d11e34d1600286e52a048d9f,0,0x0⟩]
theorem zmW:zgJ.all (fun s => decide (zab s))=true:=by decide +kernel
def zgI:List zag:=[⟨67486,256,9,5,23,17,0x4924920,0x288cf120184a31805a5300a95486d0c291e0287e9060183f32a048fa1,0,0x0⟩,⟨67742,256,11,5,23,33889,0x124924920,0x289cd0605e31e1891122b060289af2a0c87481abf0c01a31234fb0601e5060491c1,0,0x0⟩]
theorem zmV:zgI.all (fun s => decide (zab s))=true:=by decide +kernel
def zgH:List zag:=[⟨67998,256,8,5,23,773,0x924920,0x6d50c03cd4201ad30028a892a430c291214b9120493b7,0,0x0⟩,⟨68254,256,6,5,23,34141,0x24920,0x185e33047480185c52a35b11242db1e0495b9,0,0x0⟩]
theorem zmU:zgH.all (fun s => decide (zab s))=true:=by decide +kernel
def zgG:List zag:=[⟨68510,256,8,5,23,17,0x904124,0x59506028cc118361ae9301e352a019512028bd50497a9,1,0x1071300030004998d⟩,⟨68766,256,8,5,23,8599,0x924920,0x28dc5360c9f1e111235126512028d2a14d71e0499b7,0,0x0⟩]
theorem zmT:zgG.all (fun s => decide (zab s))=true:=by decide +kernel
def zgF:List zag:=[⟨69022,256,11,5,23,8629,0x124924920,0x1b870c049d361d1836850601878b0c10f11843c11235ff24028de90604ad24049ba7,0,0x0⟩,⟨69278,256,7,5,23,937,0x124920,0x18b06028fbb24028fa91e11180187c7181b8d2a049dd9,0,0x0⟩]
theorem zmS:zgF.all (fun s => decide (zab s))=true:=by decide +kernel
def zgE:List zag:=[⟨69534,256,5,5,23,61,0x4920,0x6b1802bd1e36bb0c0290a12404a09d,0,0x0⟩,⟨69790,256,9,5,23,6983,0x4924920,0x111e36d9062b0608e90605a13c0188cb360290fb1e449b1204a1c5,0,0x0⟩]
theorem zmR:zgE.all (fun s => decide (zab s))=true:=by decide +kernel
def zgD:List zag:=[⟨70046,256,11,5,23,83,0x124924920,0x292cd3002992a08c90618f712029b060292912411122f060291f31205bd3004a3a3,0,0x0⟩,⟨70302,256,12,5,23,79,0x924924920,0x110c15991e0189db060293b32a028f1e37830644e31e3d0c15931e22ad183b1204a5a5,0,0x0⟩]
theorem zmQ:zgD.all (fun s => decide (zab s))=true:=by decide +kernel
def zgC:List zag:=[⟨70558,256,6,5,23,35311,0x24920,0x111805832a2f3006f30c0189f90604a7dd,0,0x0⟩,⟨70814,256,11,5,23,89,0x124924920,0x1c10c290c47120295a30c2f0c11240295851e03df0c03bb1e6d0604a9bb,0,0x0⟩]
theorem zmP:zgC.all (fun s => decide (zab s))=true:=by decide +kernel
def zgB:List zag:=[⟨71070,256,9,5,23,7109,0x4924920,0x2b1e110629180296a11837d11206a918018b1845bd3604abb1,0,0x0⟩,⟨71326,256,14,5,23,35671,0x24924924920,0x1106018be30c2b1845ed1829180dfb0615bd1e35060c91121bf33c01df060296dd06018bad0604adad,0,0x0⟩]
theorem zmO:zgB.all (fun s => decide (zab s))=true:=by decide +kernel
def zgA:List zag:=[⟨71582,256,8,5,23,35797,0x924920,0x298c70c2b30352a01a3060c972a111811bf3604afa9,0,0x0⟩,⟨71838,256,10,5,23,127,0x24924920,0x43120299c52a11cb0c029524039924018cc30615cf2a05cf0c238d0604b1c9,0,0x0⟩]
theorem zmN:zgA.all (fun s => decide (zab s))=true:=by decide +kernel
def zgz:List zag:=[⟨72094,256,8,5,23,9013,0x924920,0x18d9d1e470623a52a01e9063d541c971e38ab0604b3a7,0,0x0⟩,⟨72350,256,7,5,23,97,0x124920,0x19e312078b42430c029b910c38cf6623ab0604b5a9,0,0x0⟩]
theorem zmM:zgz.all (fun s => decide (zab s))=true:=by decide +kernel
def zgy:List zag:=[⟨72606,256,12,5,23,36307,0x924924920,0x1cbb24478f060caf36018e8f181cb50629064783304f122f0c0bad067f1e04b7a5,0,0x0⟩,⟨72862,256,10,5,23,9109,0x24924920,0x47ad1853426b180bb30c029cf506018eb9180cf906029ce30c01c51204b9a7,0,0x0⟩]
theorem zmL:zgy.all (fun s => decide (zab s))=true:=by decide +kernel
def zgx:List zag:=[⟨73118,256,10,5,23,36571,0x24924920,0x1d06018fa50c351823e71239a3124930018f87061a813004b33004bbb5,0,0x0⟩,⟨73374,256,7,5,23,36709,0x124920,0x1130029fad4e018fc306029f83121cd912029ef11804bdc9,0,0x0⟩]
theorem zmK:zgx.all (fun s => decide (zab s))=true:=by decide +kernel
def zgw:List zag:=[⟨73630,256,7,5,23,18413,0x124920,0x3b301ceb2403910c01908b484306029fef2a04bfb3,0,0x0⟩,⟨73886,256,7,5,23,3359,0x124920,0x2b3602a1af062f18596012870c1cf12a04c1a9,1,0x1051600030004c28f⟩]
theorem zmJ:zgw.all (fun s => decide (zab s))=true:=by decide +kernel
def zgv:List zag:=[⟨74142,256,12,5,23,1483,0x924924920,0x24a90602a2c536110602a2a71e24a31e6b3029060b93060ccd1e49061aab0c04c3a5,0,0x0⟩,⟨74398,256,10,5,23,29,0x24824920,0x1a31e350c06ab182448e71811123a9b3c0bd11e3d0604c5ad,0,0x0⟩]
theorem zmI:zgv.all (fun s => decide (zab s))=true:=by decide +kernel
def zgu:List zag:=[⟨74654,256,7,5,23,37357,0x124920,0x3abf2a0b9f1e0195121d9b121d2a03d30604c7d9,1,0x2021500030004c987⟩,⟨74910,256,7,5,23,18731,0x124920,0x2a5bf360ed52a111802a5833607a91e3b0604c9ab,0,0x0⟩]
theorem zmH:zgu.all (fun s => decide (zab s))=true:=by decide +kernel
def zgt:List zag:=[⟨75166,256,10,5,23,7517,0x24924920,0x49cd1e018b1e43123ae92401bf1e49bb060287060192f31e02a5d70c04cba1,0,0x0⟩,⟨75422,256,5,5,23,9439,0x4920,0x99d06351807fd0c6b1e04cdf7,0,0x0⟩]
theorem zmG:zgt.all (fun s => decide (zab s))=true:=by decide +kernel
def zgs:List zag:=[⟨75678,256,10,5,23,43,0x24924920,0x291202a8c51e3d1e113c02a889060194834202a7e50c430649f71804cf9f,0,0x0⟩,⟨75934,256,11,5,23,43,0x124924920,0x194dd1202cb060194d71805f9126d2a0eed240194b9064f121d0c09a31e04d1a1,0,0x0⟩]
theorem zmF:zgs.all (fun s => decide (zab s))=true:=by decide +kernel
def zgr:List zag:=[⟨76190,256,8,5,23,433,0x924920,0x88912295a02aa9748110c3d1205dd12350604d3af,0,0x0⟩,⟨76446,256,6,5,23,617,0x24920,0x195db300dcd0602ab9b2402ab892a0ef90c04d5db,1,0x2021a00030004d5ff⟩]
theorem zmE:zgr.all (fun s => decide (zab s))=true:=by decide +kernel
def zgq:List zag:=[⟨76702,256,8,5,23,89,0x924920,0x671201a7121ba318178906111202abe9183bf90c04d7ad,0,0x0⟩,⟨76958,256,7,5,23,71,0x124920,0x4bb13602ada95a4b9f123c97061d06613604d9a3,0,0x0⟩]
theorem zmD:zgq.all (fun s => decide (zab s))=true:=by decide +kernel
def zgp:List zag:=[⟨77214,256,9,5,23,1931,0x4924920,0x4bcf30111807c70c3d180bcf0643303caf0603b71804dbb7,0,0x0⟩,⟨77470,256,15,5,23,149,0x124924924920,0x1d1e111e02e10c01d30602afa51801c5060197cb2a3ccd060197bf0c01831806f106530c02d1120197ad0c04dda7,0,0x0⟩]
theorem zmC:zgp.all (fun s => decide (zab s))=true:=by decide +kernel
def zgo:List zag:=[⟨77726,256,8,5,23,19433,0x924920,0x7f303cf124111e4c855a089b0c3b122b0c04dfa3,0,0x0⟩,⟨77982,256,9,5,23,2437,0x4924920,0x3d8f2402b1b91e0198d50602b1a7121ec312352a3d30268d3004e19f,0,0x0⟩]
theorem zmB:zgo.all (fun s => decide (zab s))=true:=by decide +kernel
def zgn:List zag:=[⟨78238,256,6,5,23,39139,0x24920,0x4cd33035484f3c0198f9180198f30604e3c5,0,0x0⟩,⟨78494,256,7,5,23,43,0x124920,0x67300199cd24111e65060be71e01ad1804e5b5,0,0x0⟩]
theorem zmA:zgn.all (fun s => decide (zab s))=true:=by decide +kernel
def zgm:List zag:=[⟨78750,256,9,5,23,3581,0x4924920,0x2e71217dd2a0fb51202b49b1802b48f18591e3b240199f10604e7bd,0,0x0⟩,⟨79006,256,7,5,23,9883,0x124920,0x4eb1e01c72a0fbb0c2f241d1826cf1804e9d7,0,0x0⟩]
theorem zmz:zgm.all (fun s => decide (zab s))=true:=by decide +kernel
def zgl:List zag:=[⟨79262,256,8,5,23,3049,0x924920,0x18b54110c019b8d0c038d2a02b5ff1802b5f33607df0604eba9,0,0x0⟩,⟨79518,256,11,5,23,59,0x124924920,0x69d0602b7a71802810c02b795181d061106292a01ad1e2b0c02b6d90604edab,0,0x0⟩]
theorem zmy:zgl.all (fun s => decide (zab s))=true:=by decide +kernel
def zgk:List zag:=[⟨79774,256,8,5,23,113,0x924920,0x19c9d5401e31e02b8810629064912019bf92a02b7dd1804efa1,1,0x1061900030004f0ff⟩,⟨80030,256,10,5,23,10009,0x24924920,0x4f0c019cdf0c111202b9af0c04e92402b99706078f4e3ec90c02b8e70604f1c7,0,0x0⟩]
theorem zmx:zgk.all (fun s => decide (zab s))=true:=by decide +kernel
def zgj:List zag:=[⟨80286,256,7,5,23,193,0x124920,0x19d9b1202baad180cc9663506110c1d2a04f39f,0,0x0⟩,⟨80542,256,8,5,23,47,0x924920,0x1cd73002bba50c02bb9f1206ed061d0613d92a05dd4804f5ad,1,0x1041500030004f5d7⟩]
theorem zmw:zgj.all (fun s => decide (zab s))=true:=by decide +kernel
def zgi:List zag:=[⟨80798,256,13,5,23,20201,0x4924924920,0xcd506019ea5181fd30602bcbb0c653011183f9d06019e870602bc8b0603854e18a5183f910604f7a3,0,0x0⟩,⟨81054,256,5,5,23,41,0x4920,0x19ee754472a02bd8f12674204f9c9,0,0x0⟩]
theorem zmv:zgi.all (fun s => decide (zab s))=true:=by decide +kernel
def zgh:List zag:=[⟨81310,256,9,5,23,20333,0x4924920,0xff72a02beb736111803fd121cf5301d180cdb06290c04fbb3,0,0x0⟩,⟨81566,256,7,5,23,17,0x120824,0x1d871203991e2a09fd3c12470c02bef304fde5,0,0x0⟩]
theorem zmu:zgh.all (fun s => decide (zab s))=true:=by decide +kernel
def zgg:List zag:=[⟨81822,256,12,5,23,787,0x924924920,0x491e02c0b30c3b2411062f18508306350601a0831e0aa9120ec51e02bfdf0604ffb7,1,0x1032000030004ffff⟩,⟨82078,256,10,5,23,43,0x24924920,0x1830602c1ab1818db12208f1e409b0650a10c01a0bf1202c0f50c430c0581d1,0,0x0⟩]
theorem zmt:zgg.all (fun s => decide (zab s))=true:=by decide +kernel
def zgf:List zag:=[⟨82334,256,10,5,23,179,0x24924920,0x50d10602c2c10c7f122f1801a19318115a18e1062b24289b0c0583a3,0,0x0⟩,⟨82590,256,10,5,23,29,0x24924920,0x2f3610951e40d10601a1c91806bb2a08dd0601a1b7124f1805ef1205859f,0,0x0⟩]
theorem zms:zgf.all (fun s => decide (zab s))=true:=by decide +kernel
def zge:List zag:=[⟨82846,256,9,5,23,17,0x4924920,0x8e31802c4c3063b0c20b92428c52a02c4932a1d242b0c0587cb,0,0x0⟩,⟨83102,256,7,5,23,3779,0x124920,0x292a05f52402c5910601a2c70602c58b123d420589c1,0,0x0⟩]
theorem zmr:zge.all (fun s => decide (zab s))=true:=by decide +kernel
def zgd:List zag:=[⟨83358,256,11,5,23,269,0x124924920,0xcc706292402c6a11853300d8506078b0602c5f70651bd18039106110c058bbd,0,0x0⟩,⟨83614,256,11,5,23,41809,0x124924920,0x41c30c0e9f1801a72a28f51202c79f2401952402c6fb0c41b12401970c199118058da1,0,0x0⟩]
theorem zmq:zgd.all (fun s => decide (zab s))=true:=by decide +kernel
def zgc:List zag:=[⟨83870,256,5,5,23,17,0x4920,0x2c8cd3601a499061ded4e1d48058fc7,0,0x0⟩,⟨84126,256,8,5,23,239,0x924920,0x110602c9ad4252a31241e71204b90c03a524352405919f,0,0x0⟩]
theorem zmp:zgc.all (fun s => decide (zab s))=true:=by decide +kernel
def zgb:List zag:=[⟨84382,256,6,5,23,17,0x24120,0x472a0681422a3512299f2a0593c5,0,0x0⟩,⟨84638,256,9,5,23,1693,0x4924920,0x670c21934202cb9d06292429b13602caed0605ab1202cae1180595a9,0,0x0⟩]
theorem zmo:zgb.all (fun s => decide (zab s))=true:=by decide +kernel
def zga:List zag:=[⟨84894,256,8,5,23,42457,0x924920,0x19d0614e33c1d1242b512531e0eb72a01c1060597b1,0,0x0⟩,⟨85150,256,11,5,23,2129,0x124924920,0x1ea90c42d90601a6dd1e02cdab1e53a70602cd99366506111801890c1d2a0599a7,0,0x0⟩]
theorem zmn:zga.all (fun s => decide (zab s))=true:=by decide +kernel
def zf9:List zag:=[⟨85406,256,10,5,23,131,0x24924920,0x10dd0c01a79f060ae5187f301d1201a7874e02cde70607cb1242df12059ba3,0,0x0⟩,⟨85662,256,7,5,23,659,0x124920,0x11060f9f0601a70653e97202ceeb0603e72a059da5,0,0x0⟩]
theorem zmm:zf9.all (fun s => decide (zab s))=true:=by decide +kernel
def zfC:List zag:=[⟨85918,256,10,5,23,42967,0x24924920,0x431205a10619f1063d3001a8910601c13c290601a7ff0c2b42059fad,0,0x0⟩,⟨86174,256,13,5,23,139,0x4924924920,0x2d1c718351201971202d1a90c0ed51e54a51219f7062a911243b3062906113001e91e05a1a3,0,0x0⟩]
theorem zlQ:zfC.all (fun s => decide (zab s))=true:=by decide +kernel
def zfB:List zag:=[⟨86430,256,7,5,23,17,0x124920,0x43d71e03b10c01a98f3021e71e292a01a8f10605a3bd,0,0x0⟩,⟨86686,256,7,5,23,8669,0x124920,0x43f50605bd4201890601a9d1541130028f1e05a5a1,0,0x0⟩]
theorem zlP:zfB.all (fun s => decide (zab s))=true:=by decide +kernel
def zfA:List zag:=[⟨86942,256,7,5,23,1087,0x124920,0x470602d4c71e03a3300ad1360dcd24018b3605a7af,0,0x0⟩,⟨87198,256,10,5,23,21803,0x24924920,0x2d5c5060fc30602d5bf1201aadb4202d59518019524111802d4eb1e55970c05a9ab,0,0x0⟩]
theorem zlO:zfA.all (fun s => decide (zab s))=true:=by decide +kernel
def zfz:List zag:=[⟨87454,256,14,5,23,17,0x24924924920,0x1aad060fc90c01891e0dd90601ab970c2ae512473601c70602d681062b1801aaf90602d5ef0655bb1e05abb9,0,0x0⟩,⟨87710,256,5,5,23,1907,0x4920,0x55f15a6d2a1d48291205ada9,0,0x0⟩]
theorem zlN:zfz.all (fun s => decide (zab s))=true:=by decide +kernel
def zfy:List zag:=[⟨87966,256,6,5,23,17,0x24104,0x2d8b93c02d89b181844e74e1202d7d305afa5,0,0x0⟩,⟨88222,256,5,5,23,44119,0x4920,0x56b301903d062b3c02d8e31805b1ad,0,0x0⟩]
theorem zlM:zfy.all (fun s => decide (zab s))=true:=by decide +kernel
def zfx:List zag:=[⟨88478,256,6,5,23,44257,0x24920,0x1d1256cb06610604d72a459d6005b3c1,0,0x0⟩,⟨88734,256,12,5,23,44371,0x924924920,0x56ef3056e90602dba11809b1060dad06019d2a22d90c111205ab1201adb1180fe10605b5a5,0,0x0⟩]
theorem zlL:zfx.all (fun s => decide (zab s))=true:=by decide +kernel
def zfw:List zag:=[⟨88990,256,11,5,23,44497,0x124924920,0x1aea31206ab061d5404ad06110601ae850601951201adff2a01d3182f1805b7a1,0,0x0⟩,⟨89246,256,8,5,23,79,0x924920,0xdb92a0dfd063b4801aec72a45e50c111802dce71805b9b5,0,0x0⟩]
theorem zlK:zfw.all (fun s => decide (zab s))=true:=by decide +kernel
def zfv:List zag:=[⟨89502,256,8,5,23,17,0x924920,0x46891207fb0c2383060f9d2a2b3001aef71e590c05bbb1,0,0x0⟩,⟨89758,256,12,5,23,67,0x924924920,0x57f3061ffb0c46a71e01ad2401afd10602df9f121d3c08e30602def50c61183b1205bdb3,0,0x0⟩]
theorem zlJ:zfv.all (fun s => decide (zab s))=true:=by decide +kernel
def zfu:List zag:=[⟨90014,256,9,5,23,29,0x924824,0x1e4f12292401b08d242b0602e085300659241105bfaf,0,0x0⟩,⟨90270,256,7,5,23,9029,0x124920,0x2c990c01b51e5342611823a706495405c1b1,0,0x0⟩]
theorem zlI:zfu.all (fun s => decide (zab s))=true:=by decide +kernel
def zft:List zag:=[⟨90526,256,8,5,23,823,0x924920,0x2f062ca506651211db3058c10c01c54801b0ed1205c3a1,0,0x0⟩,⟨90782,256,9,5,23,22697,0x4924920,0xfbb2401ad427f1801b1c73c1106351258d91e209f0605c5a3,0,0x0⟩]
theorem zlH:zft.all (fun s => decide (zab s))=true:=by decide +kernel
def zfs:List zag:=[⟨91038,256,9,5,23,45541,0x4924920,0x1d2a490601b29b3c29182b1201c70c05bd1e078f1205c7c9,0,0x0⟩,⟨91294,256,12,5,23,191,0x924924920,0x2e5bd36110620bd1e16a90c01b2c51202e58106430602e4fb0c47b13c038d06650605c9a1,0,0x0⟩]
theorem zlG:zfs.all (fun s => decide (zab s))=true:=by decide +kernel
def zfr:List zag:=[⟨91550,256,7,5,23,107,0x124920,0x1c51e01b39f121bc92a0b99481d123d1e05cbc7,0,0x0⟩,⟨91806,256,7,5,23,29,0x124920,0x2e7c548110c02e79b1223f54247242f1805cda5,0,0x0⟩]
theorem zlF:zfr.all (fun s => decide (zab s))=true:=by decide +kernel
def zfq:List zag:=[⟨92062,256,12,5,23,23021,0x924924920,0xbd10608992a488b1201b497126b0601b491061bdb2a03a306111e03bb2401b3f31805cfb3,0,0x0⟩,⟨92318,256,13,5,23,23087,0x4924924920,0x48a90c02e9c70603f73002f518110c01b4cd06531e350c248d122f1216c71e3d0605d1bb,0,0x0⟩]
theorem zlE:zfq.all (fun s => decide (zab s))=true:=by decide +kernel
def zfp:List zag:=[⟨92574,256,11,5,23,67,0x124924920,0x2eacb0c48c11e249f0c01df0602eaad185936110c01b51802b90620f33005d3b1,0,0x0⟩,⟨92830,256,5,5,23,29,0x4920,0x2eb872a07a10602eaef1e0bab0605d5b9,0,0x0⟩]
theorem zlD:zfp.all (fun s => decide (zab s))=true:=by decide +kernel
def zfo:List zag:=[⟨93086,256,11,5,23,46549,0x124924920,0x129d0c01b69f1801b6992a0feb0c48eb1e01e90c01b68124290c24b10602ebe72405d7a9,1,0x3021600030005d7af⟩,⟨93342,256,8,5,23,23357,0x924920,0x12a3061d182f06671e02ed9b062dd3062b3605d9f3,0,0x0⟩]
theorem zlC:zfo.all (fun s => decide (zab s))=true:=by decide +kernel
def zfn:List zag:=[⟨93598,256,8,5,23,17,0x924120,0x2f1801b7971810d3182b244202ede31e5bb50605dba1,0,0x0⟩,⟨93854,256,12,5,23,5867,0x924924920,0x7ad242df70601831802efa9242b127f1e0ed70c1c9d1802eeed0c1d0c291205ddaf,0,0x0⟩]
theorem zlB:zfn.all (fun s => decide (zab s))=true:=by decide +kernel
def zfm:List zag:=[⟨94110,256,10,5,23,17,0x24924920,0x2e8918078b0602f0b90c49d71210df1202f0a1181d6001b32402efd30605df9f,1,0x2021e00030005dfff⟩,⟨94366,256,9,5,23,59,0x4924920,0x431e02f1b70c1cb51e01b8d1304f06611e2e8f0602f0f52a05e1bf,0,0x0⟩]
theorem zlA:zfm.all (fun s => decide (zab s))=true:=by decide +kernel
def zfl:List zag:=[⟨94622,256,9,5,23,23663,0x4924920,0x292402f2bb1203af1e4a870c02f29d1e01b987367106028d2405e3bb,0,0x0⟩,⟨94878,256,8,5,23,11863,0x924920,0x11183b1202810610f10c179b4e02f3892a533005e5b7,0,0x0⟩]
theorem zlz:zfl.all (fun s => decide (zab s))=true:=by decide +kernel
def zfk:List zag:=[⟨95134,256,8,5,23,73,0x924920,0x5d934202f4ab1e2b1e02f48d1212cd06111e01b9f90c05e7d7,0,0x0⟩,⟨95390,256,11,5,23,47701,0x124924920,0x490c02f5c12402f5af2a110c5da53c1d063b126b1802ef0621f10c05e9a9,0,0x0⟩]
theorem zly:zfk.all (fun s => decide (zab s))=true:=by decide +kernel
def zfj:List zag:=[⟨95646,256,8,5,23,109,0x924920,0x1bf0c4af3422b0c2ee33602f5fd1802f5f106470605ebd5,0,0x0⟩,⟨95902,256,13,5,23,199,0x4924924920,0x2f7cf3c02f7b11209b1240eb71e3d0c10a70c1d1201bbb90c12df0c1112350601bbad0605edad,0,0x0⟩]
theorem zlx:zfj.all (fun s => decide (zab s))=true:=by decide +kernel
def zfi:List zag:=[⟨96158,256,7,5,23,48091,0x124920,0x1d0601bc932a4b9d1e25cd24610c431e05efb5,1,0x1041500030005efc7⟩,⟨96414,256,10,5,23,17,0x4924904,0x12058d2a22a70c05e72410b32402f9831802f8f71806ed0c0601bcb105f1c3,0,0x0⟩]
theorem zlw:zfi.all (fun s => decide (zab s))=true:=by decide +kernel
def zfh:List zag:=[⟨96670,256,7,5,23,1511,0x124920,0x2fa53c01bd85124bcd061106652401891205f3bf,0,0x0⟩,⟨96926,256,10,5,23,2203,0x24924920,0x2fbcd06115a02fb9d2a09bd12018b1201bdbb0622b91202f50602fae72a05f5a3,0,0x0⟩]
theorem zlv:zfh.all (fun s => decide (zab s))=true:=by decide +kernel
def zfg:List zag:=[⟨97182,256,7,5,23,3739,0x124920,0x4c8f062fc92461061d4e5f83483b1205f7bd,0,0x0⟩,⟨97438,256,8,5,23,83,0x924920,0x5fb32401bedd2a2b3002fd8d0c0f9f3002fcef2a03bb1205f9a1,0,0x0⟩]
theorem zlu:zfg.all (fun s => decide (zab s))=true:=by decide +kernel
def zff:List zag:=[⟨97694,256,9,5,23,197,0x4924920,0x5fd130138f1201a7123d1e02fe8b2402fdf90601befb2a1d1205fbaf,0,0x0⟩,⟨97950,256,8,5,23,97,0x924920,0x26ad2417fb2a01b53602ff1e02fef1066b18111205fdb1,0,0x0⟩]
theorem zlt:zff.all (fun s => decide (zab s))=true:=by decide +kernel
def zfe:List zag:=[⟨98206,256,11,5,23,67,0x124924920,0x1c0a324608d124cef2a08ad182f06291207d71e02bd0c491e0ee10605ffad,0,0x0⟩,⟨98462,256,7,5,23,103,0x124920,0x47302b4e294801c0af0c09cf0635060681a3,0,0x0⟩]
theorem zls:zfe.all (fun s => decide (zab s))=true:=by decide +kernel
def zfd:List zag:=[⟨98718,256,13,5,23,29,0x4124924824,0x382c5061205f91202990c2b0601c5062f124d9f3c291e03c106240381d90601c0eb0683ab,0,0x0⟩,⟨98974,256,6,5,23,1597,0x24920,0x4f2a652a26dd1e111e13ad420685c5,0,0x0⟩]
theorem zlr:zfd.all (fun s => decide (zab s))=true:=by decide +kernel
def zfc:List zag:=[⟨99230,256,9,5,23,347,0x4924920,0x711e4dd50c1def060c91186185120fc33c4dc90c0383e7240687a9,0,0x0⟩,⟨99486,256,10,5,23,3109,0x24924920,0x2f4201c2d5060385a7121d2461a31e0384fd06492a028d06018b2406899f,0,0x0⟩]
theorem zlq:zfc.all (fun s => decide (zab s))=true:=by decide +kernel
def zfb:List zag:=[⟨99742,256,10,5,23,29,0x4924904,0x1e01973601c3911e0386930618b10c27811e430611061829068bd1,0,0x0⟩,⟨99998,256,7,5,23,1087,0x124920,0x387c718590630f7122b2403879d544e9742068da3,0,0x0⟩]
theorem zlp:zfb.all (fun s => decide (zab s))=true:=by decide +kernel
def zfa:List zag:=[⟨100254,61,3,5,23,109,0x120,0x2f0601c3f10c068fb7,0,0x0⟩]
theorem zlo:zfa.all (fun s => decide (zab s))=true:=by decide +kernel
def zfD:List zag:=zi3 ++ zi2 ++ zi1 ++ zi0 ++ ziZ ++ zgR ++ zgQ ++ zgP ++ zgO ++ zgN ++ zgM ++ zgL ++ zgK ++ zgJ ++ zgI ++ zgH ++ zgG ++ zgF ++ zgE ++ zgD ++ zgC ++ zgB ++ zgA ++ zgz ++ zgy ++ zgx ++ zgw ++ zgv ++ zgu ++ zgt ++ zgs ++ zgr ++ zgq ++ zgp ++ zgo ++ zgn ++ zgm ++ zgl ++ zgk ++ zgj ++ zgi ++ zgh ++ zgg ++ zgf ++ zge ++ zgd ++ zgc ++ zgb ++ zga ++ zf9 ++ zfC ++ zfB ++ zfA ++ zfz ++ zfy ++ zfx ++ zfw ++ zfv ++ zfu ++ zft ++ zfs ++ zfr ++ zfq ++ zfp ++ zfo ++ zfn ++ zfm ++ zfl ++ zfk ++ zfj ++ zfi ++ zfh ++ zfg ++ zff ++ zfe ++ zfd ++ zfc ++ zfb ++ zfa
theorem zaf {as bs:List zag}
    (ha:as.all (fun s => decide (zab s))=true)
    (hb:bs.all (fun s => decide (zab s))=true) :
    (as++bs).all (fun s => decide (zab s))=true:=by
  simp only [List.all_append,ha,hb,Bool.and_self]
theorem zjU:zfD.all (fun s => decide (zab s))=true:=zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zaf (zn6) zn5) zn4) zn3) zn2) zm4) zm3) zm2) zm1) zm0) zmZ) zmY) zmX) zmW) zmV) zmU) zmT) zmS) zmR) zmQ) zmP) zmO) zmN) zmM) zmL) zmK) zmJ) zmI) zmH) zmG) zmF) zmE) zmD) zmC) zmB) zmA) zmz) zmy) zmx) zmw) zmv) zmu) zmt) zms) zmr) zmq) zmp) zmo) zmn) zmm) zlQ) zlP) zlO) zlN) zlM) zlL) zlK) zlJ) zlI) zlH) zlG) zlF) zlE) zlD) zlC) zlB) zlA) zlz) zly) zlx) zlw) zlv) zlu) zlt) zls) zlr) zlq) zlp) zlo
theorem zkI (xs:List Nat) : ¬ zaa 4 920 150735299 150732800 zbt xs:=
  zgS (slices:=zfD) (by decide +kernel) zjU xs
structure zbV where
  row:KeyAndOut
  proof:zb3 row.proofView.1 row.out
def zcA (s t:KeyAndOut) : Bool:=zcL s t && decide (s.out=t.out)
theorem zbZ {s t:KeyAndOut}
    (h:zcA s t=true) (cover:zb3 t.proofView.1 t.out) :
    zb3 s.proofView.1 s.out:=by
  obtain ⟨hk,ho⟩:=Bool.and_eq_true_iff.mp h
  have hout:s.out=t.out:=of_decide_eq_true ho
  rw [zbO hk,hout]
  exact cover
def asCap (c:zan) (hc:c∈za6) : zbV:=
  ⟨⟨c.r,c.x,c.a,c.b,c.old,[]⟩,
    fun xs h => False.elim (zc6 c hc xs h)⟩
def zoh (c:zan) : KeyAndOut:=
  ⟨c.r,c.x,c.a,c.b,c.old,[]⟩
def zkN:Array (List Nat):=#[[],[3,5,7,11],[3,5,7,11,13],[3,7,11,13],[3,7,11,13,19],[3,5,7,11,13,19],[3,7,11,13,19,31],[3,5,7,13],[3,5,7,13,19],[3,5,7,11,13,31],[3,7,11,13,19,31,37],[3,7,11,13,19,37],[3,5,7,11,13,19,79],[3,7,11,13,31],[3,5,7,11,19],[3,5,7,13,19,23],[5,7,11,13],[3,7,13,19],[3,5,7,11,13,19,61],[3,5,7,11,19,31],[3,5,7,13,19,31],[5,7,11,13,17],[3,7,11,13,19,31,43],[3,5,7,11,13,31,37],[3,5,7,11,13,19,73]]
def znZ (c:Nat) : KeyAndOut × Nat:=
  let (x,c):=vn 16 c 1 0
  let (b,c):=vn 16 c 1 0
  let (d,c):=vn 16 c 1 0
  let (p,c):=vn 16 c 1 0
  let (n,c):=vn 16 c 1 0
  let (tail,c):=vs n c
  let old:=(zkN[p]?).getD [] ++ tail
  let (n,c):=vn 16 c 1 0
  let (out,c):=vs n c
  (⟨12-old.length,x,b+d,b,old,out⟩,c)
def zow (blk:ewK) (i:Nat) : Option KeyAndOut:=
  if i<blk.size then
    some (znZ (blk.payload >>> (8*((blk.offset >>> (9*i)) % 512)))).1
  else none
def zaw (data:Array ewK) (i:Nat) : Option KeyAndOut:=
  (data[i/16]?).bind (fun block => zow block (i%16))
theorem zdt {data:Array ewK} {i:Nat} {raw:KeyAndOut}
    (h:zaw data i=some raw) : i<data.size*16:=by
  by_contra hn
  have hd:data.size ≤ i/16:=by omega
  simp [zaw,Array.getElem?_eq_none hd] at h
theorem zd3 {data:Array ewK}
    {check:Nat→KeyAndOut→Bool} {i:Nat} {raw:KeyAndOut}
    (hall:(List.range (data.size*16)).all (fun j => (zaw data j).elim true (check j))=true)
    (hr:zaw data i=some raw) : check i raw=true:=by
  have h:=List.all_eq_true.mp hall i (List.mem_range.mpr (zdt hr))
  rw [hr] at h
  exact h
def zax (data:Array ewK) (tags:Nat→Option zaK)
    (h:(List.range (data.size*16)).all (fun j =>
      (zaw data j).elim true (zaB (zaw data) tags j))=true) :
    zau where
  read:=zaw data
  proof:=by
    intro i raw hi
    have zbq :
        ∀ j st v,za1 (zaw data) j=some (st,v) →
          zaR (za1 (zaw data)) j st v:=by
      intro j st v hr
      unfold za1 at hr
      cases hraw:zaw data j with
      | none => simp [hraw] at hr
      | some r =>
        rw [hraw] at hr
        have eq:=Option.some.inj hr
        have hc:=zd3 (check:=zaB (zaw data) tags) h hraw
        have proof:=zd4 hraw hc
        change zaR (za1 (zaw data)) j r.proofView.1 r.proofView.2 at proof
        rw [eq] at proof
        exact proof
    apply zcZ (za1 (zaw data)) zbq i
    simp [za1,hi,KeyAndOut.proofView]
namespace UpperShort
def zn1:ewK:=⟨16,0x5e2c14a96459f0dc612a9247a32128681c00,0x3d25021408bf0280803e003d1f1d030806cb0280803e003b25021410d90480803c002f171303150183c0c516e4808030002f25021439e910808030002b251f170411148ae306f080802c002b171303150abbeb01f380802c002b1f020f01e2dd01b080802c002b25021301ae9b6880802c002b2502140193e72c80802c002b1f1d03086a932c80802c002b25020f15b50b80802c00251713031504e2ad79c0802600251f020f06c10880802600251f1d030803ef02808026001f171303154287950f98808020⟩
def zmk:ewK:=⟨16,0x5baa93a8f419dcd45f2a11c742e100541400,(jx 0x43251f1704112abaffbbff0ad0ff8044dc3d020b02abfffdff0aa5ff8744dc1f020f04ffff85ff0290ff8044dcb503020193ffddff01a1ff8744dcf50923c7ff0188ff8044dc25021402adffdfff448044dc1f1d030801ecffebff448044dc3d02094cd5ff448044dc25020f339dff118044d4b503026ba3ff0193ffa03ed4b5030d0180ffdfff4c803ed42502130184ffd1ff34803ed4251f1704110198ff9bff28803ed425020f2be3ff0f873ed41f020f11a5ff08803ed4f5092704803e)⟩
def zmj:ewK:=⟨16,0x5c2ad3e92429e8dc632a9287c331486c1a00,(jx 0x494302091cf4ff9fff13d4ff804adf1f020f05e6ff8fff02a8ff804adff5093dd5ff0194ff804adfb5030d019afff9ff4c804adf1f1d0308028dffc1ff4a804adf3d02095effff4a804adf2502130196ffd7ff34804adf43020b1895ff2a874adf251f17041101a6ff9dff28804adf3d020b0eebff26b14adfb503cb8bff04b14adf2502140999ff02804adf25020f01cbff4080ff4adc3d2b03040eb5ff9bff14cbff8044dcb5030d25fdffffff1498ff8044dc25021325ebffb1ff0de8ff8044)⟩
def zmi:ewK:=⟨16,0x5cab13a90419d8d65f2a1207a32138701c00,(jx 0x4fb5030d33cbfffbff17e0fffac043020b09a7ff8fff0da4fffac0251f17041135d2ffa7ff0cc0fffac03d020b069dfff1ff0c8efffac043020906e8ffb5ff04e050c025021309edffb1ff03e050c0011717a3ff02b0fffac01f020f01a9ff85ff40fac049020b2ae9ff32fac0b503022dddff26fac0f50911c7ff20fac02502144bdfff10fac03d020916d5ff10fac025020f0d9dff04fadf432b030419ceffafff18c9ff804adf3d2b03041396ffd1ff16b3ff874a)⟩
def zmh:ewK:=⟨16,0x61ad9529b469fce4652c1348638150701c00,0x674f020611e087198080806800674902060daed11790808068006743020608fd9b15a08080680067432b0304048fe502d480806800673d2b030403a79b02b680806800672b25030d0687ff02b080806800674f020b02918f01c8808068006743020b01b78301aa80806800673d020b0189fd019b80806800673d020612fb5080806800672b020b210a808068006749020b069505808068004f4902062f859501e7a0808050004f4302060aa68701d4c0808050004f432b03041f9af91ac8808050004f3d2b030417f887189c808050⟩
def zmg:ewK:=⟨16,0x5e2c14696449f0d05b2710c6e2b108581600,0x7f49020b75b95080800180007f6d020506e91080800180006d4f020618a8db1fa080806e006d49020612d69d1cf480806e006d4302060d83df1ac880806e006d67020603cddf039080806e01eaa9a4d08080016d4f020b02e6c301fa80806e006d43020b01f3a701d4c0806e006d3d020b01b9d901c1e0806e006d3d02061ebf6480806e006d1f020f02908f5880806e006d430209018bbd4480806e006d011713db2680806e006d4f020925bd1080806e006d49020b089106a0806e006d3d020903dd0280806e⟩
def zmf:ewK:=⟨16,0x6ab156aa74ca2cfa6f309508c381486c1c00,(jx 0x7f4f0293f9ffddff93ff0390ffa5c97f490293acffb7ffa5ff02f2ffa5c97f430288dfff91ffb7ff02d4ffa5c97f6d020645bcffcbff32a5c97f67020634ebffb7ff28a5c97f4302094bb8ffd9ff22a5c97f4f020b2883ffbbff19a5c97f43020b1befffbfff15a0ff89c97f3d020b15e5ffc1ff13b0ff89c97f01170d80ffdfff13a5c97f3d0297daff97ff0aa5c97f4f0209148affd9ff08a5c97fb5030204a8ffa1ff02b0ff89c97ff50902a8ffd3ff02a5c97ff50b29b5ff01a0ff89c97f3d02090283fff9ff01a580ff)⟩
def zlm:ewK:=⟨16,0x67b116aa64c224f46a2d9307a30118601800,(jx 0x856dcb0c9bff13b101b885010c2d0289b8834f02061bceffe9ff19a5e88349020616bdffbfff1790ff89e88301171386fff7ff16c8ff89e8834302e7acff95ff15a0ff89e8836d0297ecff91ff0390ff89e883b503cbcaff89ff02e9ff89e8836702addaff95ff02c0ff89e883f5090391ff8bff02b0ff89e8833d020902cdffa1ff0198ff89e8833d020632b5ff5089e8837fcb308fff4089e8830118392589e88301e993ff0889e8836dcb4b018998ff)⟩
def zll:ewK:=⟨16,0x6eb3176ac4ea3d0071311548c381486c1a00,(jx 0x916dcb0da5ff148701a4ff00854902adcaffe6ffcfff03c8ffdcff89b885430293e4ff94ffc5ff03a3ffd8ff89b8856d020661d9ff81ff3ddcff89b8856702064ae2ffc5ff31b0ff89b885011714c8ffbdff17baff89b8853d02060896ffe5ff0cacff89b8857fcb07dfff9fff09f0ff89b8854f0206078dffd7ff06a0ff89b885011820a9ff05daffb101b885f50903abff99ff02bcff89b885f50b58ffffba8701b8853d020902dfffcbff019eff89b88549020b01a4ff8bff62b101b88583cb4acdff4f89b8854f020b59dfff32899eff)⟩
def zlk:ewK:=⟨16,0x6fb397aac4ea390071311548c38148701c00,(jx 0x9a6dcb12d7ff18a001c2ffc84f0297d6ff97ffe7ff0480ffc0fff8c84902adeaffbcfff1ff03daff88fff8c8430293feffe1fffbff03b3ffd0fff8c86d020667abffbfff4088fff8c86702064f93fffbff33a0fff8c80117168aff83ff18acfff8c83d020608efffdbff0ce8fff8c87fcb08acffa1ff0aa0fff8c801183897ff05f6ff8701a4ffc8f50903c5ffa7ff02c8fff8c8f50b62c1ff01cdfff8c83d020902f1fff5ff01a4fff8c8010c21ddff01a4fff8c849020b94b5ff668701a4ffc883cb4ff3ff52f8)⟩
def zlj:ewK:=⟨16,0x6e3357cb051a490273321548e391506c1c00,0x1c7430206049eb2bf0493a0808001c80001c73d02060d859f0fd0808001c80001c72b020b019bcd01fa808001c80001c70117019fbf0198808001c80001c72b020918b310808001c80001c14f0206068df3ad04dea0808001c20001c14302060483e5890483a8808001c20001c101171dd1e11ce6808001c20001c13d02060caca90f94808001c20001c17f02050badab0c90808001c20001c1011801afbd0781a08001c20001c143020521bf06b8c08001c20001c12b020904c7ed0384808001c20001c12b020b01928b01f2c08001c20001c1010c3fbf01c2808001c20001c1019702056ab161808001c2⟩
def zli:ewK:=⟨16,0x6e3397aac4fa4504733295c9039160782200,(jx 0xa9f5090194ff8dff5c89e6ff86e5ff83cb1bd1ff1789e6ffcc4f02defcff90ffd7ff0596ffc0ff89d4ffcc430297d3ffcdffabff04b3ff90ff89d4ffcc01161dd9ff2190ff89d4ffcc01172296ffb3ff1fbcff89d4ffcc3d02060eb7ff8bff10c8ff89d4ffcc7fcb0d94ffb1ff0da0ff89d4ffcc011801f7ff87ff07d4ff8701d4ffcc43cb57adff0785ff89d4ffccf5090596ff97ff03a8ff89d4ffccf50b01aeffd1ff0289ff89d4ffcc010c51adff01d4ff89d4ffcc83cb7aa3ff6a89d4ffcc6dcb15f5ff1a8701d4ff86c7ff4f02deb2ffd2ffbbff04f1ffa5c8ff)⟩
def zlh:ewK:=⟨16,0x6cb2d78af502490475321588e391506c1c00,0x28f7f02051396c511808080029000028f011803e5d309ea8080029000028f430205028af109848080029000028f0112308f089e8080029000028f2b020b028de502d48080029000028f010c018cf102908080029000028f0197020501af9f01888080029000028f6d020520d922808002900001e543020605a3b5cd04e2f8808001e60001e5011601facf23f8808001e60001e53d020610c1ed11fc808001e60001e5011707df8106ea808001e60001e57f020502ff8b02f0808001e60001e52b020b01cb97029fc08001e60001e501183fdd01d4e08001e60001e54302051c9f01c3c08001e6⟩
def zlg:ewK:=⟨16,0x6b32576ad4f23d0272329589038158741e00,0x29b0197020501b9eb018e8080029c00029b6d020522ed23c080029c000295011606c7df2bb880800296000295011732e7b529a2808002960002953d020616899d15dc808002960002957f020513e3c711b080800296000295011803fdc10a85e0800296000295430205029ceb099dc080029600029501123c9508b5a08002960002952b020b0297a702dbc0800296000295010c0192eb0296808002960002950197020501b4c5018b808002960002956d020521e322e080029600028f011605fe8d2ac08080029000028f011731a5ef28b08080029000028f3d020615b0a715a080800290⟩
def zlf:ewK:=⟨16,0x6bb2170aa4e2390273329588e39150741c00,0x3d1f1311040317bb8916d4808002a2007f1311030204998f03d0808002a2002b251311040302aaab02eac08002a20049131103026fb9028ca08002a2003d1311030210ed01e0e08002a200019713110302269d1d808002a200431311030203e30ec08002a200029b01160791b12cb08080029c00029b011734a8fb2a948080029c00029b3d020616e29316988080029c00029b7f020514b0c911e08080029c00029b01180495af0aa1c080029c00029b43020502aee509b78080029c00029b0112489b08ccc080029c00029b2b020b02a0e902e38080029c00029b010c0198e5029c8080029c⟩
def zle:ewK:=⟨16,0x6bb2574ac4ea3d04743295c903a158742000,0x2cb01160bdec133f0808002cc0002cb011805d49f0bffc08002cc0002cb43020503beb50b83808002cc0002cb011201a8cb0a86c08002cc0002cb2b020b02ecf9039f808002cc0002cb010c01c8b502cc808002cc0002cb6d02052bbd29c08002cc0002b901160a81cb3188808002ba0002b97f020517b1d313d0808002ba0002b90118058cd50baca08002ba0002b94302050388c70ab6c08002ba0002b901120184b909c0e08002ba0002b92b020b02d0b30388c08002ba0002b9010c01b6c702ba808002ba0002b96d0205289f27a08002ba002b1f1311040307db832da8808002a2⟩
def zld:ewK:=⟨16,0x64aed5aa04a21cf66e3014c8e39158701c00,0x38d4302050583f30d9bc080038e00038d011202ad8d0c86a080038e00038d010c0289f3038e8080038e0002fb01166e8b0390808002fc0002fb011809d112c08002fc0002fb430205069b11808002fc0002fb011202e50fc08002fc0002f501185183019da08002f60002f543020534810190c08002f60002f5011216ff0183e08002f60002f5010c168122808002f60002ef01160f98ad39c0808002f00002ef011806e3b30da6808002f00002ef43020504aa910c9c808002f00002ef011201f0ef0b92808002f00002ef010c01ec9102f0808002f0⟩
def zlc:ewK:=⟨16,0x6730168a74da34fe70311508c38148701c00,0x3c9011203a5c90deee08003ca0003c9010c02c5b703ca808003ca0003b7011814fd25808003b80003b74302050dff22808003b80003b7011207811f808003b80003a5011614af8f41f8808003a60003a5011808ba910f9fe08003a60003a543020505cbdb0e81c08003a60003a5011202dda50ce3a08003a60003a5010c02a1db03a6808003a60003990116139beb40888080039a000399011801cef102fba080039a0003994302050187fb02dcc080039a0003990112418502bde080039a00038d01161288c73e988080038e00038d011807dad90eb0e080038e⟩
def zlb:ewK:=⟨16,0x69b156ea94da30fc72321588e39158741e00,0x48b43020507fcf511b38080048c00048b011204aa8b0feec080048c0003f301161becb94e90808003f40003e701161ad9954ca0808003e80003e701180ac0cb11d1808003e80003e7430205079199109a808003e80003e7010c02e39903e8808003e80003e7011207f31f808003e80003cf011618b2cd48c0808003d00003cf011809e19310e2808003d00003cf43020506c9b10fb4808003d00003cf011203b1cf0e86808003d00003cf010c02cbb103d0808003d00003c9011617e8fb47c8808003ca0003c9011809c9a510c6a08003ca0003c943020506b7b70f9ac08003ca⟩
def zla:ewK:=⟨16,0x693116caa4e2390071319548c381486c1c00,0x4e5011626e3cf5ff8808004e60004e5011205dee512cba08004e60004df01160281af0580808004e00004df011226857c808004e00004c1011623a9e35aa8808004c20004c101120596c111bfe08004c20004a3011620b9c955d0808004a40004a343020508c4dd1299808004a40004a3011204daa310cbc08004a400049d01161feff754d88080049e00049d43020508b2e311ffc080049e00049d011204ce9d10b4a080049e002b1f1703041edcd352e880800492004317020501cfe303c2c0800492003d170205719d039ae080049200048b01161e938151f08080048c⟩
def zk9:ewK:=⟨16,0x693116ca84d230fc70311508c38150701c00,0x6b701120984b718f9808006b8000693011208bc9317edc08006940005f5011207fff516f9a08005f60005ef011207f3ef16e2808005f00005e3011201c5c704bdc08005e40005dd011207cfdd169ca08005de0005c5011201b9c104a6a08005c60005b3011206fbb314f9c08005b40005a1011206d7a114b3e08005a200059501162bb0df67b880800596000595011206bf951485a08005960004f7011628c0c562e0808004f80004f701120682f71391808004f8002b1f020507fe9713c8808004f20004eb01120195af03e0c08004ec0004eb011601a2bf0390808004ec⟩
def zk8:ewK:=⟨16,0x66afd62a44ba24f66e3094c8c38150701c00,0x8bf010a02818b5580808008c00008ad010a01e7d153cc808008ae00089b010a01ce9752988080089c00088f010a0ec706a080800890000889010a10b707ac8080088a0007f1010a0192e54ef4808007f20007e5010a0181e94dfc808007e60007df010a03f502c0808007e0000797010a13c347f0808007980007970112028deb05c98080079800078b010a02c746f88080078c00078b01120aad8b1bbec080078c0006ed011209f0ed1acaa08006ee0006db011201f5df059ac08006dc003d1d020509a8c919bee08006ca0006bd011201e9d90583a08006be⟩
def zk7:ewK:=⟨16,0x6830968a64ca2cfa6f3094c8a371486c1c00,0xae5010a05a0e96bfc80800ae6000aaf010a04d4bb67e080800ab0000aa9010a04cbfd67a480800aaa000a97010a04b2c365f080800a98000a91010a32af099c80800a920009ff010a0490cb648080800a800009e1010a03e69561d4808009e20009d5010a03d59960dc808009d60009bd010a03b3a15eec808009be0009b1010a03a2a55df4808009b2000993010a02f7ef5bc880800994000981010a02deb55a94808009820008e9010a02bcbd58a4808008ea0008e3010a02b3ff57e8808008e40008dd010a178506dc808008de0008c5010a0289c955bc808008c6⟩
def zk6:ewK:=⟨16,0x672fd66a54ba24f86e301488836140681c00,0xcff010a52b70a8080800d80000cf9010a08a78d0181c480800cfa000cdb010a02c12880800cdc000cd5010a07f4997edc80800cd6000cbd010a07d2a17cec80800cbe000cab010a07b8e77bb880800cac000c8d010a1daf03f480800c8e000c87010a0785f378d080800c88000bfb010a06f4f777d880800bfc000bd1010a06b9c574b480800bd2000bbf010a06a08b738080800bc0000bb3010a068f8f728880800bb4000bad010a0686d171cc80800bae000ba7010a05fe93719080800ba8000b95010a05976480800b96000b8f010a05dc9b6fa080800b90⟩
def zk5:ewK:=⟨16,0x6cb2976ac5024504733215c903b160741e00,0xf8d010a0badb101978c80800f8e000ed7010a0ae1830192f080800ed8000ed1010a0ad8c50192b480800ed2000ecb010a0ad0870191f880800ecc002b010a248903f480800eba000ea7010a0a9d93018f9080800ea8000e89010a09f2dd018ce480800e8a000dfd010a09e1e1018bec80800dfe000df7010a09d9a3018bb080800df8000ddf010a6de10cc080800de0000dd9010a09aeed01898480800dda000dcd010a5af50abc80800dce000dbb010a0984b70186d880800dbc000da3010a08e2bf0184e880800da40029010a08c9850183b480800d92000d85010a08b8890182bc80800d86⟩
def zk4:ewK:=⟨16,0x6db317cb15124d087533960963c168781e00,0x11dd010a0f88c101b1ac808011de0011cb010a0eef8701aff8808011cc0011ad010a01a9930fe4808011ae002f010a018de90da4808011a2001183010a0e899f01aaa8808011840010f1010a0defe501a8f4808010f20010df010a0dd6ab01a7c0808010e00010d9010a0dcded01a784808010da0010d3010a0185ab0ce8808010d40010a3010a0d81bf01a2e8808010a4001085010a7ced0cac80801086000fe1010a0ca495019dd480800fe2000fdb010a0c9bd7019d9880800fdc000fcf010a0c8adb019ca080800fd0000fc9010a0c829d019be480800fca000f9f010a0bc6eb0198c080800fa0⟩
def zk3:ewK:=⟨16,0x6db317caf502450473321548c37140641a00,0x13f7010a01d3c91290808013f80013eb010a1286a701c6b8808013ec0013d9010a01afe10f94808013da0013c7010a11d3b301c3d0808013c80013a9010a11a8fd01c1a4808013aa0013a3010a11a0bf01c0e8808013a4001385010a10f68901bebc808013860012d5010a10b29901badc808012d60012cf010a10a9db01baa0808012d00012c9010a10a19d01b9e4808012ca0012c3010a1098df01b9a8808012c40012ab010a0ff6e701b7b8808012ac0012a5010a0feea901b6fc808012a6001287010a0fc3f301b4d0808012880011f5010a01db14808011f60011ef010a0dd501a0808011f0⟩
def zk2:ewK:=⟨16,0x6f33d80b151a510a7633960943c168781e00,0x15f3010a14fbcf01db88808015f40015ed010a14f39101dacc808015ee0015e7010a14ead301da90808015e80015cf010a14c8db01d8a0808015d00015bd010a01ed8313c4808015be0015ab010a1495e701d5b8808015ac00159f010a1484eb01d4c0808015a0001599010a13fcad01d4848080159a001593010a13f3ef01d3c880801594001581010a13dab501d294808015820014fb010a01e4c51388808014fc0014f5010a01c0dd108c808014f60014ef010a13c0fb01d0e0808014f00014d7010a139f8301cef0808014d80014a1010a12d2d501cad4808014a20013fd010a129fe101c7ec808013fe⟩
def zk1:ewK:=⟨16,0x66b056eac502450674329588e38148701c00,0x251d020831088026001f13021506b2b351808020001f010f119704808020001f1d020805b9018080200017130215048bcb3ce080180018a5010a18aca901f2fc808018a60017fb010a01eb9312b8808017fc0017f5010a17e8b901ef9c808017f60017e9010a17d7bd01eea4808017ea0017cb010a17ad8701ebf8808017cc00179b010a16e99701e8988080179c0016e5010a169ce901e3fc808016e60016a9010a15c7fd01dfa4808016aa0016a3010a58e10798808016a4001691010a01d1d91184808016920035010a15848d01dbc4808015fa⟩
def zk0:ewK:=⟨16,0x4d239067a38194b650230f060270f04c1200,0x2b0113028dad3480802c002b25020d0191952680802c002b01140198811680802c0000160ca31480802c002b010f1e8305c0802c002b25020206df02b0802c002b010904ad0280802c002b1d0208098d01b0802c002b010b01cb01a0802c0025011379fb1a80802600251f17031177a91480802600001720a11380802600000a01b50a808026002513021536db058880260025011406b5018080260025010f019f208026⟩
def zkZ:ewK:=⟨16,0x5125d1680399a4bc54251046c2c110601c00,0x431d020810b502908044003d2b020465c926e0803e003d25020201898324e8803e003d0113019e871a80803e003d1f1703110193ad1480803e003d010b29bf13b0803e003d25020d59bf1380803e003d01060ee90a80803e003d010f31a507e0803e000012028103f0803e003d1d02080ecb01f8803e003d011407e90180803e003d010903870180803e003b01140fbf0280803c002f011439af08808030002b1f170311169aa503b880802c⟩
def zkY:ewK:=⟨16,0x5025916813c1b4c858258fc68280f0501400,(jx 0x49f504a6a5ff2ea04adf01097df5ff25804adf25020d6099ff13804adf010f3e91ff09a04a901803fdff04d0ff80ff4adf25cf04ebff0198ff80ff4adf010bb05080ff4adc01132ba9ffa7ff06f4ff8044dc25020d18deffdfff0586ff8044dc0197b7ffc9ff02d4ff8044dcf50477b7ff2a8744dc25cf85fdff28b0ff80ff44dc01096ea7ff228044dc010b31c1ff15a044dc010f37dbff088744dc010502ffff04a044)⟩
def zkX:ewK:=⟨16,0x52a6d22873f9d4d4602991c76290f0501800,(jx 0x7f01050cebff0889c96d010678b5ff32806e006d010b09cdff0390ff80ff6e006d010903ffff01806e006d0105171080ff6e006701065dc9ff2880680067f50411b7ff0580680067010b07c1ff028768c025020d1eefffdbff05f8fffac001de8fffedff0390fffac0f504019bff93ff32fab0c5ff94ff98ff90ff894f010b41c5ff19fac025cf27fdff098750c001091ca7ff08fa008d7f01fadf01a3a3ffdbff02f2ff804a)⟩
def zkW:ewK:=⟨16,0x50a5d1e87401d4d65f2991c762f118641800,0x902cd408020001d011540e303e6801e001d01082704801e00000f018910801a0000051508801a0017011501f08d0f9880180013011524ed02c480140001e5010505f502f08001e60001d301051acf0da08001d40001c1010517d50c908001c20001a3010512df0aa08001a400019d010511e109f080019e00019701066dc7288080019800019701057140800198007f01060cf0fd058080800180007f010b0181d52880800180⟩
def zkV:ewK:=⟨16,0x49220fe7637190b651240e060250e0441000,0x2b010e0fb301d0802c002b010d07b10180802c002b010807df58802c002b010402fd50802c002b01023308802c0025010d41b509c080260025010e07a5688026002517021106b75080260025010203bf4c80267b93d7baf1f0808001000b01ab288026002501082b048026001f011502dfe514a080200000136bcd0d808020001f1702115fef0a8080200000061283058080200000140583408020⟩
def zkU:ewK:=⟨16,0x49a29047837990b450228ec62270f0541800,0x23ccd8a482f5b08080010004019d14801400130110039d1280140000150dfb518012004f01044cf30cc08050004f010201f92080500049010d01a09912c0804a0049010445c50bc8804a0049010208eb0194804a0043010d0190b311808044004301043e970ad080440043010207f901888044003d010436e909d8803e003d010207877c803e003d010d049340803e002f010802f1208030002b1702110194bb0de0802c⟩
def zkT:ewK:=⟨16,0x47214f07033968a2431c8c450200c8481200,0x5a4b18dacb7b69080800100030f01800e003d010306933e803e002b130b0703050004d728802c002b01032f04802c0025010303ab2680260025130b0703050002a11480260025011101a30a8026001f130b0703050022a902c08020001f011113bb01a0802000000d02d1208020001d011105fb32801e00000e059334801a0000081d02801a0000021302801a0017011014bd6c80180017011104b1288018⟩
def zkS:ewK:=⟨16,0x4d23904763517cb050250f866270d8501000,0x70503030005100a00250b0703040003a113802600250d0703040001e309c026001f0b0703040002d3108020001f0d0703040001b9088020001d0d070304003902c01e0000012501801c00000102850d801a0000070b401a00170b070504000f9736801800170d070304002b02801800130b0703040001b70a801400130b0705040002b70980140000116505801400110b070504000ad128c012000010018b04c00e⟩
def zkR:ewK:=⟨16,0x4d23d0a7c38998ba54259087230130701200,(jx 0x110b050300029fff0588ff12ce070503c803b0ff12ce0d0703004def12ce07030300275012ed0b0503cc03f8ff0eed0b03038695ff0298ff0eed0b0303d7700eed0b0703002f600eed070303b6500eed070503ce300eed0703030007200eed050303eb1c0eeb070503006102a0ff0ceb070303004701a0ff0c44d8fffeffadffc1ffd0ffbfffd0ff890b070303ed400ceb05030396080c)⟩
def zkQ:ewK:=⟨16,0x4c235067937998b852240f466290f8581600,0x5f3d2edf4d1f5bbf080800107030200051008001f07030300018b048020001d070303002b01a01e0007050303006d03a01a000b050303004301d01a000d0503030013381a0017130303007502c01800170d0303004b01e0180017070303002101801800130d03030001b504b0140013070303004f02c01400130b0303003101a01400130b0503004101901400130705030025601400110b07030003bd06e01200110d05030002dd05f412⟩
def zkP:ewK:=⟨16,0x3c1c0d0602c14090401c0c050200c0401000,(jx 0x17030200071018bc0302ce2814ce0702002f4812ce0502d73612ed0b02003b540eed0302002f460eed0502fe2a0eed0302eb1c0eed07020005080eeb0702001d300ceb0502bc240ceb0302ed140ceb030296080c00070302fe280a0005030286020a00070502eb1808)⟩
def zkO:ewK:=⟨7,0xd45c27100642400,0x7bfccc8491b8a2e9b08080010000010103000d010006070e000b010005060c0003010004050a000701000304080005010002030629a9c481b0bdb6a390808001030100010204⟩
def zjq:Array ewK:=#[zn1,zmk,zmj,zmi,zmh,zmg,zmf,zlm,zll,zlk,zlj,zli,zlh,zlg,zlf,zle,zld,zlc,zlb,zla,zk9,zk8,zk7,zk6,zk5,zk4,zk3,zk2,zk1,zk0,zkZ,zkY,zkX,zkW,zkV,zkU,zkT,zkS,zkR,zkQ,zkP,zkO]
def zaC:=zaw zjq
def zjT:Nat→Nat→List (Nat×Nat)
  | 0,_ => []
  | n+1,c =>
    let (y,c):=vn 16 c 1 0
    let (i,c):=vn 16 c 1 0
    (y,i) :: zjT n c
def zox (i cut p q v2A v2B vp vq:Nat) (es:List (Nat×Nat)) :
    zaq:=
  let raw:=(zaC i).getD ⟨0,0,0,0,[],[]⟩
  let row:zaQ:=
    ⟨raw.r-2,raw.x,raw.a,raw.b,raw.old,zay raw.x raw.a raw.b,
      cut,p,q,v2A,v2B,vp,vq,es.map Prod.fst⟩
  ⟨i,row,es⟩
def mk (i cut p q v2A v2B vp vq n w:Nat) : zaq:=
  zox i cut p q v2A v2B vp vq (zjT n w)
end UpperShort
namespace EW
def zcV (p:Nat) : Nat→Nat→Nat
  | 0,_ => 0
  | fuel+1,n =>
    if 1<p && 0<n && n % p == 0 then 1+zcV p fuel (n/p) else 0
def zcu (a b:Nat) (reg:Array Nat) (row:zaO) : zaO:=
  match reg[row.pi]?,reg[row.qi]? with
  | some p,some q =>
    let g:=Nat.gcd (a*row.y) (b*(row.y+1))
    let A:=a*row.y/g
    let B:=b*(row.y+1)/g
    ⟨row.y,row.pi,row.qi,zcV 2 80 A,zcV 2 80 B,
      zcV p 80 B,zcV q 80 B⟩
  | _,_ => row
def zfO (previous code:Nat) : zaO × Nat:=
  let (dy,c1):=readV 3 code
  let (p,c2):=readV 3 c1
  let (q,c3):=readV 3 c2
  (⟨previous+dy,p,q,0,0,0,0⟩,c3)
def zb8:Nat→Nat→Nat→List zaO
  | 0,_,_ => []
  | n+1,previous,code =>
    let (r,tail):=zfO previous code
    r :: zb8 n r.y tail
def zcW (ok:zaO→Bool) : Nat→Nat→Nat→Bool
  | 0,_,code => code == 0
  | n+1,previous,code =>
    let (r,tail):=zfO previous code
    ok r && zcW ok n r.y tail
theorem zdS {ok:zaO→Bool} {n pr code:Nat}
    (h:zcW ok n pr code=true) :
    ∀ r∈zb8 n pr code,ok r=true:=by
  induction n generalizing pr code with
  | zero => simp [zb8]
  | succ n ih =>
    let row:=(zfO pr code).1
    let tail:=(zfO pr code).2
    change (ok row && zcW ok n row.y tail)=true at h
    obtain ⟨h0,h1⟩:=Bool.and_eq_true_iff.mp h
    intro r hr
    change r∈row :: zb8 n row.y tail at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h0
    · exact ih h1 _ hr
theorem ze7 (a b:Nat) (reg:Array Nat) (r:zaO) :
    (zcu a b reg r).y=r.y:=by
  unfold zcu
  split <;> rfl
theorem zg4 {a b n pr code:Nat} {used:Finset Nat} {xs:List Nat}
    (htwo:2∉used)
    (h:zcW (fun row => zcw a b (zcu a b zby row)) n pr code=true) :
    ∀ row∈zb8 n pr code,
    ¬ zaa 3 (row.y+1) (a*row.y / Nat.gcd (a*row.y) (b*(row.y+1)))
      (b*(row.y+1) / Nat.gcd (a*row.y) (b*(row.y+1))) used xs:=by
  intro row hr
  have hh:=zcM (xs:=xs) htwo (zdS h row hr)
  simpa only [ze7] using hh
theorem zjO {a b n pr code:Nat} {used:Finset Nat} {xs:List Nat}
    (htwo:2∉used)
    (h:zcW (fun row => zfS a b (zcu a b za5 row)) n pr code=true) :
    ∀ row∈zb8 n pr code,
    ¬ zaa 3 (row.y+1) (a*row.y / Nat.gcd (a*row.y) (b*(row.y+1)))
      (b*(row.y+1) / Nat.gcd (a*row.y) (b*(row.y+1))) used xs:=by
  intro row hr
  have hh:=zfL (xs:=xs) htwo (zdS h row hr)
  simpa only [ze7] using hh
def fRule (d:zaD) (row:zaO):=zcw d.a d.b (zcu d.a d.b zby row)
def cRule (d:zaD) (row:zaO):=zfS d.a d.b (zcu d.a d.b za5 row)
structure ewC (ok:zaO→Bool) where
  len:Nat
  init:Nat
  code:Nat
  okProof:zcW ok len init code=true
def ewC.rows {ok:zaO→Bool} (p:ewC ok) : List zaO:=
  zb8 p.len p.init p.code
theorem zee {d:zaD}
    (tf:List (ewC (fRule d))) (tc:List (ewC (cRule d))) {used:Finset Nat} {xs:List Nat} (htwo:2∉used) :
    ∀ row∈tf.flatMap ewC.rows ++ tc.flatMap ewC.rows,
    ¬ zaa 3 (row.y+1) (d.a*row.y / Nat.gcd (d.a*row.y) (d.b*(row.y+1)))
      (d.b*(row.y+1) / Nat.gcd (d.a*row.y) (d.b*(row.y+1))) used xs:=by
  intro row hr
  rcases List.mem_append.mp hr with hf | hc
  · obtain ⟨p,_,hr⟩:=List.mem_flatMap.mp hf
    exact zg4 htwo p.okProof row hr
  · obtain ⟨p,_,hr⟩:=List.mem_flatMap.mp hc
    exact zjO htwo p.okProof row hr
def zgV (d:zaD):=za7 d.dp d.dq d.df d.nCo 0 d.fl d.codeCo
def zml {d:zaD} (tf:List (ewC (fRule d))) (tc:List (ewC (cRule d))):=tf.flatMap ewC.rows ++ tc.flatMap ewC.rows
def ze4 (d:zaD) (tf:List (ewC (fRule d))):=
  zbP (d.nCo+d.nFi) ((zgV d).map zcT.y) ((tf.flatMap ewC.rows).map zaO.y)
def zai (d:zaD) (tf:List (ewC (fRule d))) (tc:List (ewC (cRule d))):=
  zbP (d.nCo+d.nFi+d.nCp+d.extras.length)
    (zbP (d.nCo+d.nFi+d.nCp) (ze4 d tf) ((tc.flatMap ewC.rows).map zaO.y))
    (d.extras.map zc8.y)
theorem zf1 {d:zaD} {tf:List (ewC (fRule d))}
    {tc:List (ewC (cRule d))} {y:Nat} (h:y∈zai d tf tc) :
    y∈(zgV d).map zcT.y∨y∈(zml tf tc).map zaO.y∨y∈d.extras.map zc8.y:=by
  rcases zb2 h with h | h
  · rcases zb2 h with h | h
    · rcases zb2 h with h | h
      · exact Or.inl h
      · obtain ⟨r,hr,hy⟩:=List.mem_map.mp h
        exact Or.inr (Or.inl (List.mem_map.mpr ⟨r,List.mem_append_left _ hr,hy⟩))
    · obtain ⟨r,hr,hy⟩:=List.mem_map.mp h
      exact Or.inr (Or.inl (List.mem_map.mpr ⟨r,List.mem_append_right _ hr,hy⟩))
  · exact Or.inr (Or.inr h)
theorem zd0 (d:zaD)
    (tf:List (ewC (fRule d))) (tc:List (ewC (cRule d)))
    (cut:ewG (zcn d))
    (prim:d.old.all (fun p => decide (2≤p∧p.minFac=p))=true)
    (window:d.cut≤ max 1024 (2^(d.vb+3-d.va)))
    (defaults:zbj d.a d.b d.dp d.dq d.df d.nCo 0 d.fl d.codeCo=true)
    (extras:d.extras.all (zcf d.a d.b d.old)=true)
    (hscan:zah (zav d.a d.b d.old) (zay d.x d.a d.b)
      d.cut (zai d tf tc)=true)
    (xs:List Nat) :
    ¬ zaa 4 d.x d.a d.b d.old.toFinset xs:=by
  intro h4
  have hc:ewG (zcn d):=cut
  obtain ⟨htwo,hcut0,ha,hb,hva,hvb,_,_⟩:=hc
  change 2∉d.old.toFinset at htwo
  change 2≤d.cut at hcut0
  have hcut:∀ ws,¬ zaa 4 d.cut d.a d.b d.old.toFinset ws:=
    zc1 (zcn d) cut
  have he:d.cut≤ max 1024 (2^(padicValNat 2 d.b+(4-1) - padicValNat 2 d.a)):=
    zcN ha.ne' hb.ne' hva hvb window
  have hold:∀ p∈d.old,p.Prime∧p∈d.old.toFinset:=by
    intro x hx
    exact ⟨Nat.prime_def_minFac.mpr (of_decide_eq_true (List.all_eq_true.mp prim x hx)),List.mem_toFinset.mpr hx⟩
  cases xs with
  | nil =>
    have hlen:=h4.length_eq
    simp at hlen
  | cons y ys =>
    have hy:=zcs (cut:=d.cut) (old:=d.old) h4 hcut0 (hcut _) htwo he hold
    have hc:y<d.cut:=zaW h4 hcut0 (hcut _)
    have hm:y.minFac≠2:=by
      intro heq
      have h1024:=zaZ h4 htwo heq
      have hdy:=zaJ h4 List.mem_cons_self heq
      exact (Nat.not_le_of_lt hc) (he.trans (max_le h1024 hdy))
    have hc2:2∉insert y.minFac d.old.toFinset:=by
      simpa [Finset.mem_insert,hm.symm] using htwo
    have hs:=zaV (r:=3) h4
    rcases zf1 (zes hscan hy) with hdef | htiny | hex
    · obtain ⟨row,hrow,hy'⟩:=List.mem_map.mp hdef
      have hno:=zcE (xs:=ys) (used:=d.old.toFinset) h4.den_pos
        (by rw [hy']; exact hc2) defaults hrow
      dsimp only at hno
      rw [hy'] at hno
      exact hno hs
    · obtain ⟨row,hrow,hy'⟩:=List.mem_map.mp htiny
      have hno:=zee tf tc (xs:=ys)
        (used:=insert row.y.minFac d.old.toFinset) (by rw [hy']; exact hc2) row hrow
      rw [hy'] at hno
      exact hno hs
    · obtain ⟨row,hrow,hy'⟩:=List.mem_map.mp hex
      have hno:=zgU row (List.all_eq_true.mp extras row hrow) ys
      rw [hy'] at hno
      exact hno hs
abbrev zja (d:zaD):=
  ewG (zcn d) ∧
  d.old.all (fun p => decide (2≤p∧p.minFac=p))=true ∧
  d.cut≤ max 1024 (2^(d.vb+3-d.va)) ∧
  zbj d.a d.b d.dp d.dq d.df d.nCo 0 d.fl d.codeCo=true ∧
  d.extras.all (zcf d.a d.b d.old)=true
abbrev ewS (d:zaD)
    (f:List (ewC (fRule d))) (c:List (ewC (cRule d))):=
  zah (zav d.a d.b d.old) (zay d.x d.a d.b) d.cut (zai d f c)=true
theorem zaj (d:zaD)
    (f:List (ewC (fRule d))) (c:List (ewC (cRule d)))
    (h:zja d) (s:ewS d f c) (xs:List Nat) :
    ¬ zaa 4 d.x d.a d.b d.old.toFinset xs:=
  zd0 d f c h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 s xs
def ewR (i cut va vb:Nat) (odds:List zbs)
    (nCo p q d fl codeCo nFi codeFi nCp codeCp:Nat) (extras:List zc8) : zaD:=
  let raw:=(UpperShort.zaC i).getD ⟨0,0,0,0,[],[]⟩
  ⟨raw.x,raw.a,raw.b,raw.old,cut,va,vb,odds,nCo,p,q,d,fl,codeCo,nFi,codeFi,nCp,codeCp,extras⟩
def dcV : Nat → Nat → Nat → Nat × Nat
  | 0, _, x => (0,x)
  | f+1,k,x =>
    let base := 2^k
    let a := x%base
    let t := x/base/2
    if x/base%2=0 then (a,t) else
      let z := dcV f k t
      (a+base*z.1,z.2)
def dcPut : Nat → Nat → Nat → Nat
  | 0,a,w => a+256*w
  | f+1,a,w =>
    if a<128 then a+256*w else a%128+128+256*dcPut f (a/128) w
def dcRe : Nat → Nat → Nat → Bool → Nat → Nat × Nat
  | 0, _, _, _, _ => (0,0)
  | n+1,k,l,first,x =>
    let flag := x%4
    let (a,t) := dcV 10 k (x/4)
    let (q,t) := if flag%2=1 then dcV 10 l t else (0,t)
    let (f,t) := if flag/2=1 then dcV 10 l t else (0,t)
    let z := dcRe n k l false t
    let fc := if flag/2=1 then dcPut 3 f z.2 else z.2
    let qc := if flag%2=1 then dcPut 3 q fc else fc
    (2*flag+8*z.1,dcPut 3 (if first then a else 6*a) qc)
def e2 (i cut va vb : Nat) (odds : List zbs) (nCo p q d k l w nFi codeFi nCp codeCp : Nat)
    (extras : List zc8) : zaD :=
  let v := dcRe nCo k l true w
  ewR i cut va vb odds nCo p q d v.1 v.2 nFi codeFi nCp codeCp extras
structure zam where
  row:zaD
  cover:∀ xs:List Nat,¬ zaa 4 row.x row.a row.b row.old.toFinset xs
def cert (d:zaD)
    (f:List (ewC (fRule d))) (c:List (ewC (cRule d)))
    (h:zja d) (s:ewS d f c) : zam:=
  ⟨d,zaj d f c h s⟩
def ms0:Array zam:=#[
  cert (ewR 36 85 0 15 [] 0 0 0 0 0x0 0x0 0 0 0 0 [⟨79,.z 21 (Array.replicate 34 .ld)⟩]) [] [] (by decide +kernel) (by decide +kernel),
  cert (ewR 15 92 0 15 [] 0 0 0 0 0x0 0x0 0 0 0 0 [⟨67,.o 17⟩,⟨73,.z 18 (Array.replicate 32 .ld)⟩,⟨79,.z 21 (Array.replicate 34 .ld)⟩]) [] [] (by decide +kernel) (by decide +kernel),
  cert (ewR 13 94 0 16 [] 0 0 0 0 0x0 0x0 0 0 0 0 [⟨61,.z 19 #[.up 3,.mpw 17,.up 3,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld]⟩,⟨67,.o 17⟩,⟨73,.z 19 (Array.replicate 33 .ld)⟩]) [] [] (by decide +kernel) (by decide +kernel),
  cert (ewR 35 123 0 13 [] 0 0 0 0 0x0 0x0 0 0 1 0 [⟨79,.z 19 #[.up 3,.mpw 17,.up 3,.up 5,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld]⟩,⟨109,.o 11⟩]) [] [⟨1,0,0xd0d79,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (ewR 82 165 0 18 [] 0 0 0 0 0x0 0x0 0 0 2 0 [⟨127,.z 27 (Array.replicate 42 .ld)⟩,⟨157,.z 21 (Array.replicate 36 .ld)⟩]) [] [⟨2,0,0x8080c03030197,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (ewR 11 108 0 18 [] 0 0 0 0 0x0 0x0 0 0 0 0 [⟨61,.z 21 #[.up 3,.mpw 397,.up 3,.manyPrimes 97 257 673,.ld,.manyPrimes 53 157 1613,.ld,.ld,.ld,.up 5,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld]⟩,⟨67,.o 17⟩,⟨73,.z 21 (Array.replicate 35 .ld)⟩,⟨79,.z 24 (Array.replicate 38 .ld)⟩]) [] [] (by decide +kernel) (by decide +kernel)
]
def ms1:Array zam:=#[
  cert (e2 30 626 0 13 [⟨5,1⟩,⟨17,1⟩,⟨31,1⟩] 5 17 31 5 3 5 0x9e461181063ec 0 0 0 0 []) [] [] (by decide +kernel) (by decide +kernel),
  cert (ewR 56 147 0 20 [] 0 0 0 0 0x0 0x0 0 0 1 0 [⟨127,.z 29 (Array.replicate 44 .ld)⟩]) [] [⟨1,0,0xd0d79,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 310 626 0 17 [⟨5,1⟩,⟨271,1⟩] 3 5 271 137 3 5 0x27369158632c 2 0 1 0 []) [⟨2,0,0x34000c340004df,by decide +kernel⟩] [⟨1,0,0x3c3504f1,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 71 233 0 14 [⟨5,1⟩,⟨31,1⟩] 5 5 31 79 3 7 0x5ce35398562918af4 1 0 0 0 []) [⟨1,0,0x50001c7,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 175 290 0 19 [⟨5,3⟩,⟨17,1⟩] 4 5 17 53 4 5 0x538612b44b8e6cc 1 0 1 0 []) [⟨1,0,0x100028f,by decide +kernel⟩] [⟨1,0,0x50002a1,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 216 621 0 13 [⟨17,1⟩,⟨139,1⟩] 4 17 139 271 4 3 0xfc3275ae2990c28f4 2 0 0 0 []) [⟨2,0,0x1c011e1c0104c1,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel)
]
def ms2:Array zam:=#[
  cert (e2 110 250 0 22 [⟨5,1⟩,⟨37,1⟩] 4 5 37 41 3 7 0x1738d4e6158b2c 1 0 0 0 []) [⟨1,0,0x60001c7,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 307 626 0 17 [⟨5,2⟩,⟨53,1⟩] 4 5 53 271 3 5 0x9cda4561291862f4 2 0 1 0 []) [⟨2,0,0xa000c0a0004df,by decide +kernel⟩] [⟨1,0,0x3c0b04f1,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (ewR 80 208 0 15 [] 0 0 0 0 0x0 0x0 0 0 3 0 [⟨127,.z 24 #[.manyPrimes 97 257 673,.up 3,.manyPrimes 53 157 1613,.ld,.ld,.ld,.up 5,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld]⟩,⟨151,.o 19⟩]) [] [⟨3,0,0x14141e0808061111019d,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 137 294 0 16 [⟨5,1⟩,⟨79,1⟩] 6 5 79 53 3 5 0x1d1829c612b19179738eac 1 0 0 0 []) [⟨1,0,0x100001c7,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (ewR 317 710 0 21 [⟨5,1⟩] 0 0 0 0 0x0 0x0 1 0 5 0 [⟨619,.o 5⟩,⟨625,.o 313⟩]) [⟨1,0,0x390004e5,by decide +kernel⟩] [⟨5,0,0xf0f122323123f3f0c3e3e1e110004f7,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 304 626 0 18 [⟨5,1⟩,⟨131,1⟩] 5 5 131 53 3 5 0x273691584a4622f2862a4 2 0 1 0 []) [⟨2,0,0x1a000c1a0004df,by decide +kernel⟩] [⟨1,0,0x3c1b04f1,by decide +kernel⟩] (by decide +kernel) (by decide +kernel)
]
def ms3:Array zam:=#[
  cert (ewR 107 231 0 24 [⟨5,1⟩] 0 0 0 0 0x0 0x0 0 0 5 0 [⟨151,.o 5⟩,⟨199,.o 5⟩]) [] [⟨5,0,(jx 0x48b0b0b1214920884110085),by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 180 315 0 14 [⟨5,1⟩,⟨53,1⟩] 6 5 53 23 3 8 0x9d483a311c6458c1178f34 0 0 0 0 []) [] [] (by decide +kernel) (by decide +kernel),
  cert (e2 109 302 0 23 [⟨5,1⟩,⟨17,1⟩] 4 5 17 53 4 5 0x538612b44b8e6cc 3 0 0 0 []) [⟨3,0,0x40012010048010001c7,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 34 290 0 14 [⟨5,1⟩,⟨17,1⟩,⟨31,1⟩] 8 5 17 31 3 5 0x74510471738810e24 0 0 0 0 []) [] [] (by decide +kernel) (by decide +kernel),
  cert (e2 62 290 0 16 [⟨5,2⟩,⟨17,1⟩] 5 5 17 97 3 8 0x8e322c620b9c3538e24 3 0 0 0 []) [⟨3,0,0x40012010048010001c7,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 217 439 0 12 [⟨37,1⟩,⟨139,1⟩] 6 37 139 83 3 6 0xe994a4a071d2223176966c 1 0 0 0 []) [⟨1,0,0x1c0602fb,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel)
]
def ms4:Array zam:=#[
  cert (ewR 17 179 0 17 [] 0 0 0 0 0x0 0x0 0 0 2 0 [⟨67,.o 17⟩,⟨73,.o 37⟩,⟨79,.z 23 #[.up 3,.manyPrimes 97 257 673,.up 3,.up 5,.up 3,.ld,.ld,.up 5,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld]⟩,⟨109,.o 11⟩,⟨121,.z 20 #[.mpw 17,.ld,.mpw 397,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld]⟩,⟨127,.z 26 (Array.replicate 42 .ld)⟩,⟨151,.z 22 (Array.replicate 37 .ld)⟩]) [] [⟨2,0,0x808061111019d,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (ewR 73 222 0 17 [⟨5,2⟩] 0 0 0 0 0x0 0x0 0 0 3 0 [⟨109,.o 5⟩,⟨127,.o 5⟩,⟨157,.o 5⟩,⟨199,.o 5⟩]) [] [⟨3,0,0xb0b1214141e080001a3,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 162 336 0 13 [⟨5,1⟩,⟨97,1⟩] 7 5 97 23 3 8 0x299c9d483a311c6458c1178f34 0 0 0 0 []) [] [] (by decide +kernel) (by decide +kernel),
  cert (e2 152 312 0 17 [⟨5,1⟩,⟨41,1⟩] 7 5 41 97 3 8 0xe8c4719163045e0b9c3538e24 1 0 0 0 []) [⟨1,0,0x70001c7,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (ewR 1 200 0 15 [] 0 0 0 0 0x0 0x0 0 0 3 0 [⟨67,.o 17⟩,⟨73,.z 18 #[.up 5,.up 3,.mpw 17,.up 3,.up 5,.up 3,.manyPrimes 97 257 673,.up 3,.up 5,.up 3,.mpw 17,.up 3,.up 5,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld]⟩,⟨121,.o 61⟩,⟨127,.z 24 #[.manyPrimes 97 257 673,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld]⟩]) [] [⟨3,0,0x14141e0808061111019d,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 122 290 0 19 [⟨5,1⟩,⟨17,1⟩] 7 5 17 79 3 8 0x238c8b1882e70d4e30ac2918af4 2 0 1 0 []) [⟨2,0,0x10048010001c7,by decide +kernel⟩] [⟨1,0,0x50002a1,by decide +kernel⟩] (by decide +kernel) (by decide +kernel)
]
def ms5:Array zam:=#[
  cert (e2 228 450 0 13 [⟨37,1⟩,⟨71,1⟩] 6 37 71 83 3 6 0xe994a4a071d2223176966c 2 0 0 0 []) [⟨2,0,0xe063c0e0602fb,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (ewR 125 286 0 21 [⟨5,2⟩] 0 0 0 0 0x0 0x0 1 0 6 0 [⟨157,.o 5⟩,⟨199,.o 5⟩]) [⟨1,0,0x100028f,by decide +kernel⟩] [⟨6,0,(jx 0xf0fd91d30048b0b8b149208c8),by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 227 646 0 14 [⟨17,1⟩,⟨71,1⟩] 7 17 71 131 3 3 0x67ca3f193ac6e2991927ca6d18626c 2 0 0 0 []) [⟨2,0,0xe011e0e0104c1,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 65 245 0 17 [⟨5,2⟩,⟨17,1⟩] 4 5 17 41 3 7 0x1738d4e6158b2c 4 0 0 0 []) [⟨4,0,0x1002a01000601001801007f,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 300 626 0 19 [⟨5,1⟩,⟨61,1⟩] 6 5 61 131 3 3 0x4eb68a562991927ca6d18626c 3 0 1 0 []) [⟨3,0,0xc000c0c006c0c0003f3,by decide +kernel⟩] [⟨1,0,0x3c0d04f1,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 318 753 0 12 [⟨31,1⟩,⟨307,1⟩] 8 31 307 79 3 3 0x5f293465df4863ce2dd396a4a59b5867bc 1 0 0 0 []) [⟨1,0,0x390504eb,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel)
]
def ms6:Array zam:=#[
  cert (e2 260 626 0 20 [⟨5,1⟩,⟨23,1⟩] 6 5 23 61 3 5 0x9cda456129188bce12369f3c 4 0 1 0 []) [⟨4,0,0x3000c03004e0a001e030003f3,by decide +kernel⟩] [⟨1,0,0x3c0404f1,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (ewR 68 251 0 14 [⟨5,1⟩] 0 0 0 0 0x0 0x0 0 0 5 0 [⟨109,.o 5⟩,⟨127,.o 5⟩,⟨199,.o 5⟩]) [] [⟨5,0,(jx 0x48b0b8b14920884110085),by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 88 261 0 13 [⟨5,2⟩,⟨17,1⟩] 5 5 17 79 3 7 0x5ce35398562918af4 2 0 0 0 []) [⟨2,0,0x1004801007f,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 206 482 0 15 [⟨17,1⟩,⟨37,1⟩] 6 17 37 23 3 8 0x1d19cad34ca1494c75977c 3 0 0 0 []) [⟨3,0,0x6013c060106060102f5,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 28 290 0 13 [⟨17,1⟩,⟨19,1⟩] 7 17 19 79 3 8 0x238c8b1882e70d4e30ac2918af4 4 0 0 0 []) [⟨4,0,0x4021202014802013002010197,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 40 382 0 13 [⟨5,1⟩,⟨17,1⟩] 6 5 17 23 3 8 0x60a672756238c8b188f34 3 0 0 0 []) [⟨3,0,0x100540400120100028f,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel)
]
def ms7:Array zam:=#[
  cert (ewR 90 271 0 18 [⟨5,2⟩] 0 0 0 0 0x0 0x0 0 0 5 0 [⟨127,.o 5⟩,⟨151,.o 5⟩,⟨199,.o 5⟩]) [] [⟨5,0,(jx 0x48b0b8b14920884110085),by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 150 1890 0 13 [⟨37,1⟩,⟨41,1⟩] 9 37 41 23 3 5 0x6f19da463b368795644a173186fd66ed18eeac 1 0 0 0 []) [⟨1,0,0x7060ddf,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 259 530 0 15 [⟨23,1⟩,⟨37,1⟩] 8 23 37 17 3 8 0x20da1ea41d19cad34ca1494c7497b4 2 0 1 0 []) [⟨2,0,0x6033c060302fb,by decide +kernel⟩] [⟨1,0,0xb070491,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 258 530 0 16 [⟨17,1⟩,⟨23,1⟩] 7 17 23 199 3 8 0x41b43d483a3395a69942929a74 3 0 1 0 []) [⟨3,0,0x3013c030106030102f5,by decide +kernel⟩] [⟨1,0,0xb020491,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 244 1342 0 12 [⟨31,1⟩,⟨157,1⟩] 8 31 157 601 3 5 0x2cc65353858c607b1911993ad24bf28aba4 1 0 0 0 []) [⟨1,0,0x1f0509ff,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 290 626 0 17 [⟨5,1⟩,⟨229,1⟩] 8 5 229 29 3 3 0x4eb68a562991927ca6d18a2da7d49e7c 3 0 1 0 []) [⟨3,0,0x2c000c2c006c2c0003f3,by decide +kernel⟩] [⟨1,0,0x3c2d04f1,by decide +kernel⟩] (by decide +kernel) (by decide +kernel)
]
def ms8:Array zam:=#[
  cert (e2 428 2673 0 18 [⟨5,1⟩,⟨313,1⟩] 7 5 313 97 3 3 0xb3d259b198b2a5a2bff18f4a1ff393ee4 0 0 0 0 []) [] [] (by decide +kernel) (by decide +kernel),
  cert (e2 323 801 0 14 [⟨31,1⟩,⟨79,1⟩] 9 31 79 331 3 3 0xe3565fb197ca4d1977d218f38b74e5a9286ab4 0 0 0 0 []) [] [] (by decide +kernel) (by decide +kernel),
  cert (e2 72 290 0 15 [⟨5,1⟩,⟨17,1⟩] 7 5 17 79 3 8 0x238c8b1882e70d4e30ac2918af4 3 0 1 0 []) [⟨3,0,0x1004801004801007f,by decide +kernel⟩] [⟨1,0,0x50502a1,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 92 370 0 16 [⟨5,2⟩,⟨37,1⟩] 9 5 37 23 3 8 0xc14ce4ea41d188e322c608bc60d4eae 1 0 0 0 []) [⟨1,0,0x60001c7,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (ewR 136 336 0 18 [⟨79,1⟩] 0 0 0 0 0x0 0x0 2 0 6 0 [⟨313,.o 79⟩]) [⟨2,0,0x10012a100301e5,by decide +kernel⟩] [⟨6,0,(jx 0x12112a1105e70fd91142110b1214119a),by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (ewR 24 290 0 16 [⟨17,1⟩] 0 0 0 0 0x0 0x0 4 0 5 0 [⟨127,.o 17⟩,⟨199,.o 17⟩,⟨271,.o 17⟩]) [⟨4,0,0x3014207010610010602010197,by decide +kernel⟩] [⟨5,0,(jx 0xa1060f0fd91d420b021214029a),by decide +kernel⟩] (by decide +kernel) (by decide +kernel)
]
def ms9:Array zam:=#[
  cert (e2 427 2650 0 16 [⟨5,1⟩,⟨1237,1⟩] 7 5 1237 313 3 7 0xb2c660a916827fc61d29fce61393e3c 0 0 0 0 []) [] [] (by decide +kernel) (by decide +kernel),
  cert (ewR 51 273 0 18 [] 0 0 0 0 0x0 0x0 0 0 4 0 [⟨109,.z 21 #[.up 3,.up 5,.up 3,.manyPrimes 97 257 673,.up 3,.up 5,.up 3,.mpw 17,.up 3,.up 5,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld]⟩,⟨127,.z 27 #[.up 3,.mpw 17,.ld,.up 5,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld]⟩,⟨151,.o 19⟩,⟨157,.z 21 #[.up 3,.mpw 397,.up 3,.manyPrimes 97 257 673,.up 3,.mpw 53,.ld,.ld,.ld,.up 5,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld]⟩,⟨163,.o 41⟩]) [] [⟨4,0,0x2022a0404120b0b12141401c1,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 248 812 0 17 [⟨5,1⟩,⟨157,1⟩] 10 5 157 79 3 3 0x38d597ec65f293465df4863ce2dd396a4a59b5867bc 0 0 0 0 []) [] [] (by decide +kernel) (by decide +kernel),
  cert (ewR 151 348 0 19 [⟨41,1⟩] 0 0 0 0 0x0 0x0 2 0 7 0 []) [⟨2,0,0x7012a070301e5,by decide +kernel⟩] [⟨7,0,0x1212122008180805060f08061d08420b0812140801c1,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 273 626 0 17 [⟨5,1⟩,⟨199,1⟩] 9 5 199 229 3 3 0x13ada2958a64649f29b4628b69f523d19e64 3 0 1 0 []) [⟨3,0,0x28000c28006c280003f3,by decide +kernel⟩] [⟨1,0,0x3c2904f1,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 22 362 0 12 [⟨19,1⟩,⟨31,1⟩] 9 19 31 97 3 8 0xa6727520e8c4719163045e0b9c3538e24 1 0 1 0 []) [⟨1,0,0x50201c7,by decide +kernel⟩] [⟨1,0,0x252502e9,by decide +kernel⟩] (by decide +kernel) (by decide +kernel)
]
def ms10:Array zam:=#[
  cert (e2 426 2664 0 17 [⟨5,1⟩,⟨617,1⟩] 8 5 617 1237 3 7 0x2cb1982a45a09ff1874a7f3984e02b9593b64 0 0 0 0 []) [] [] (by decide +kernel) (by decide +kernel),
  cert (ewR 54 304 0 15 [⟨19,1⟩] 0 0 0 0 0x0 0x0 2 0 6 0 [⟨127,.o 19⟩,⟨151,.o 19⟩,⟨157,.o 19⟩]) [⟨2,0,0x2016c070201a3,by decide +kernel⟩] [⟨6,0,(jx 0xa1060f0fd91d300403120b031214039a),by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (ewR 102 386 0 21 [⟨19,1⟩] 0 0 0 0 0x0 0x0 9 0 2 0 [⟨199,.o 19⟩,⟨361,.o 181⟩,⟨379,.o 19⟩]) [⟨9,0,0x1102121f02180402060e02061c020602012a0302120a0212130201c1,by decide +kernel⟩] [⟨2,0,0x30206040302ef,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 255 769 0 18 [⟨5,1⟩,⟨83,1⟩] 10 5 83 17 3 3 0x5fb197ca4d1977d218f38b74e5a97867ce4eb686624 3 0 1 0 []) [⟨3,0,0x11002a11000c110004df,by decide +kernel⟩] [⟨1,0,0x3c1204f1,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 282 626 0 17 [⟨5,1⟩,⟨211,1⟩] 9 5 211 229 3 3 0x13ada2958a64649f29b4628b69f523d19e64 3 0 1 0 []) [⟨3,0,0x29000c29006c290003f3,by decide +kernel⟩] [⟨1,0,0x3c2a04f1,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 257 962 0 15 [⟨23,1⟩,⟨31,1⟩] 7 23 31 197 3 3 0xf2d66ef396ce6cd286ac61cf6872ac 1 0 0 0 []) [⟨1,0,0x5030797,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel)
]
def ms11:Array zam:=#[
  cert (ewR 98 333 0 22 [] 0 0 0 0 0x0 0x0 0 0 5 0 [⟨151,.o 19⟩,⟨157,.o 79⟩,⟨163,.o 41⟩,⟨193,.o 97⟩,⟨199,.z 27 (Array.replicate 45 .ld)⟩,⟨211,.o 53⟩,⟨229,.o 23⟩,⟨271,.o 17⟩]) [] [⟨5,0,(jx 0x121212202018a1060f0fd91d9e),by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (ewR 174 408 0 18 [⟨5,3⟩] 0 0 0 0 0x0 0x0 3 0 7 0 [⟨379,.o 5⟩,⟨397,.o 5⟩]) [⟨3,0,0x1002a0300120a0001d3,by decide +kernel⟩] [⟨7,0,(jx 0xcf97ac12121220201805840f841d009e),by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (ewR 123 362 0 17 [⟨19,2⟩] 0 0 0 0 0x0 0x0 7 0 5 0 [⟨199,.o 19⟩]) [⟨7,0,0x4021202012a0302120a021213021e0702061002019d,by decide +kernel⟩] [⟨5,0,0x25251e12121220201e0f03061d030295,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (ewR 111 348 0 25 [⟨5,2⟩] 0 0 0 0 0x0 0x0 3 0 7 0 [⟨151,.o 5⟩,⟨157,.o 5⟩,⟨199,.o 5⟩]) [⟨3,0,0x1002a030042070001a3,by decide +kernel⟩] [⟨7,0,(jx 0x12121220201805840f0fd91d420b8b14e6),by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 331 962 0 13 [⟨31,1⟩,⟨37,1⟩] 7 31 37 47 3 3 0xf2d66ef69b34e1cf68e3565fb186f7c 0 0 0 0 []) [] [] (by decide +kernel) (by decide +kernel),
  cert (ewR 127 432 0 12 [⟨79,1⟩] 0 0 0 0 0x0 0x0 2 0 6 0 [⟨313,.o 79⟩]) [⟨2,0,0x10013c100a01d3,by decide +kernel⟩] [⟨6,0,0x2a2a1829111e110424121130110f061d110295,by decide +kernel⟩] (by decide +kernel) (by decide +kernel)
]
def ms12:Array zam:=#[
  cert (ewR 284 666 0 15 [⟨17,1⟩] 0 0 0 0 0x0 0x0 1 0 8 0 [⟨577,.o 17⟩,⟨607,.o 17⟩]) [⟨1,0,0x40103cf,by decide +kernel⟩] [⟨8,0,0x3e3e1e1102123a02421c02063502121b02240d021e2d0203c9,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 262 962 0 12 [⟨17,1⟩,⟨31,1⟩] 11 17 31 37 3 3 0xbca3cb59bbce5b39b34a1ab1873da38d597ec65f286f2c 0 0 0 0 []) [] [] (by decide +kernel) (by decide +kernel),
  cert (e2 252 1206 0 13 [⟨31,1⟩,⟨83,1⟩] 12 31 83 499 3 5 0x12e562653928520f1188e56463191383ace227381bd20e5287f34 1 0 0 0 []) [⟨1,0,0x110507df,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 91 495 0 17 [⟨5,2⟩,⟨17,1⟩] 11 5 17 139 3 8 0x1ea41d19cad34ca1494c7582ed14ce4eac47192b4 3 0 0 0 []) [⟨3,0,0x1005a0400120100028f,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 78 460 0 18 [⟨5,1⟩,⟨37,1⟩] 13 5 37 23 3 8 0xe569a650a4a63a411198299c9d483a311c6458c1178f34 2 0 0 0 []) [⟨2,0,0x6003c060002fb,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 193 669 0 12 [⟨23,1⟩,⟨37,1⟩] 9 23 37 29 3 3 0x166d619f393ada2958a64649f38a2da7d49e7c 2 0 0 0 []) [⟨2,0,0x6030196060303c9,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel)
]
def ms13:Array zam:=#[
  cert (ewR 37 361 0 12 [⟨19,1⟩] 0 0 0 0 0x0 0x0 4 0 7 0 [⟨127,.o 19⟩,⟨151,.o 19⟩,⟨199,.o 19⟩]) [⟨4,0,0x2012a0302420702061002019d,by decide +kernel⟩] [⟨7,0,(jx 0x121212202018a1060f0fd91d420b031214039a),by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (ewR 55 395 0 15 [⟨5,2⟩] 0 0 0 0 0x0 0x0 5 0 7 0 [⟨157,.o 5⟩,⟨199,.o 5⟩]) [⟨5,0,(jx 0x1bb038b0a8b139207c8),by decide +kernel⟩] [⟨7,0,(jx 0xcf97ac12121220201805840f841d009e),by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (ewR 202 522 0 18 [⟨17,1⟩] 0 0 0 0 0x0 0x0 3 0 7 0 [⟨373,.o 17⟩]) [⟨3,0,0x301540e01061c010295,by decide +kernel⟩] [⟨7,0,0xd02180502062d02242a0218290242120212200202b9,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (ewR 143 450 0 13 [⟨41,1⟩] 0 0 0 0 0x0 0x0 3 0 6 0 []) [⟨3,0,0x7036007013c0a0701d3,by decide +kernel⟩] [⟨6,0,0x2a2a1829084212081220081e0f08061d080295,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (ewR 83 514 0 15 [⟨19,1⟩] 0 0 0 0 0x0 0x0 7 0 6 0 [⟨361,.o 181⟩,⟨379,.o 19⟩]) [⟨7,0,0x302241102121f02180402060e02061c02060201028f,by decide +kernel⟩] [⟨6,0,0xd03180503062d03242a030c08030c2903038d,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 194 499 0 13 [⟨5,2⟩,⟨23,1⟩] 11 5 23 29 3 8 0xf5271a650a4a638dc53393a908471916304527e 2 0 0 0 []) [⟨2,0,0x3005a030002ef,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel)
]
def ms14:Array zam:=#[
  cert (e2 277 702 0 17 [⟨5,2⟩,⟨41,1⟩] 13 5 41 229 3 3 0xb74e5a92966d619f393ada2958a64649f29b4628b69f523d19e64 3 0 1 0 []) [⟨3,0,0x7000c07006c070003f3,by decide +kernel⟩] [⟨1,0,0x3c0804f1,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 240 1034 0 17 [⟨5,2⟩,⟨29,1⟩] 9 5 29 379 3 5 0xe528fcc765ca1e358ddc620b31839da1a5586fb4 4 0 0 0 []) [⟨4,0,0x4006c0400180400124c0006c9,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (ewR 93 448 0 19 [⟨5,3⟩] 0 0 0 0 0x0 0x0 6 0 7 0 [⟨199,.o 5⟩,⟨379,.o 5⟩]) [⟨6,0,(jx 0x3004e048b01bb038b0a8b13e6),by decide +kernel⟩] [⟨7,0,(jx 0x2a2a0c08080c292942128b20920f841d009e),by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 132 575 0 13 [⟨5,1⟩,⟨79,1⟩] 13 5 79 29 3 8 0x11230061e50d4641b43d48472b4d32852531d60bb45379324 2 0 0 0 []) [⟨2,0,0x100001ba100002b9,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 38 627 0 12 [⟨5,1⟩,⟨31,1⟩] 13 5 31 17 3 8 0x666d288918030f286a320c6a0e8ce569a650a4a63a4205d77e 5 0 1 0 []) [⟨5,0,(jx 0x5ec050048058d05ec0596b7ff),by decide +kernel⟩] [⟨1,0,0x3c0604f1,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 431 2851 0 18 [⟨5,1⟩,⟨29,1⟩] 16 5 29 1279 3 5 0xed488e4657d181af718af5216d695aca4465c6565388b4a0e71859d22ab1981a31693ff4 0 0 0 0 []) [] [] (by decide +kernel) (by decide +kernel)
]
def ms15:Array zam:=#[
  cert (e2 270 962 0 12 [⟨31,1⟩,⟨199,1⟩] 16 31 199 331 3 3 0x2f28f2d66ef396ce6cd286ac61cf68e3565fb197ca4d1977d218f38b74e5a9286ab4 0 0 0 0 []) [] [] (by decide +kernel) (by decide +kernel),
  cert (ewR 301 813 0 18 [⟨5,4⟩] 0 0 0 0 0x0 0x0 5 0 11 0 [⟨607,.o 5⟩,⟨619,.o 5⟩,⟨625,.o 313⟩]) [⟨5,0,(jx 0x39ac01921b84348b1a00f6),by decide +kernel⟩] [⟨11,0,(jx 0x28281e4646060a8d07844444180f8b238b3f8d3e921100660b000491ff),by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (ewR 2 474 0 17 [] 0 0 0 0 0x0 0x0 0 0 8 0 [⟨163,.o 41⟩,⟨193,.o 97⟩,⟨211,.o 53⟩,⟨229,.z 20 #[.mpw 17,.up 3,.up 5,.up 3,.manyPrimes 97 257 673,.up 3,.up 5,.up 3,.mpw 17,.up 3,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld]⟩,⟨241,.o 11⟩,⟨271,.o 17⟩,⟨277,.o 139⟩,⟨283,.o 71⟩,⟨289,.o 29⟩,⟨313,.o 157⟩,⟨367,.z 23 (Array.replicate 41 .ld)⟩]) [] [⟨8,0,(jx 0xa1062d2d1282122a2a0c08080c292918822a12128a),by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 192 1209 0 13 [⟨17,1⟩,⟨23,1⟩] 10 17 23 227 3 5 0x12e562653928562395918de227381bda3f319f1e87a6c 1 0 0 0 []) [⟨1,0,0x30108bf,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 77 626 0 19 [⟨5,1⟩,⟨17,1⟩] 14 5 17 157 3 8 0x66637224600c3ca1a8c83687a9074672b4d32852531d60bb453393e4 7 0 1 0 []) [⟨7,0,(jx 0x18d019201004e01003c01003c01bd00ee),by decide +kernel⟩] [⟨1,0,0x3c3c04f1,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (ewR 79 509 0 21 [⟨5,2⟩] 0 0 0 0 0x0 0x0 6 0 12 0 [⟨199,.o 5⟩,⟨379,.o 5⟩,⟨439,.o 5⟩]) [⟨6,0,(jx 0x3004e048b01bb038b0a8b13e6),by decide +kernel⟩] [⟨12,0,(jx 0xc0d0d18a1062d2d242a2a0c08080c29291802bb128b20920f841d009e),by decide +kernel⟩] (by decide +kernel) (by decide +kernel)
]
def ms16:Array zam:=#[
  cert (ewR 115 512 0 20 [] 0 0 0 0 0x0 0x0 0 0 7 0 [⟨193,.o 97⟩,⟨211,.o 53⟩,⟨229,.o 23⟩,⟨271,.o 17⟩,⟨277,.o 139⟩,⟨283,.o 71⟩,⟨289,.o 29⟩,⟨313,.o 157⟩,⟨331,.o 83⟩,⟨367,.o 23⟩,⟨439,.z 25 (Array.replicate 43 .ld)⟩]) [] [⟨7,0,0xd0d180505062d2d242a2a0c08080c292918020202f5,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (ewR 321 962 0 13 [⟨31,2⟩] 0 0 0 0 0x0 0x0 6 0 6 0 []) [⟨6,0,0x9051243052a2205123e050c3d051e100504f7,by decide +kernel⟩] [⟨6,0,0x2c2c1e4f4f244c4c1216062428061e460605f5,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (ewR 101 626 0 22 [⟨5,1⟩] 0 0 0 0 0x0 0x0 13 0 6 0 [⟨379,.o 5⟩,⟨439,.o 5⟩,⟨487,.o 5⟩,⟨499,.o 5⟩,⟨571,.o 5⟩,⟨607,.o 5⟩]) [⟨12,0,(jx 0x4842cac298d078d289f018403ac118b1f9f04840e841c009e),by decide +kernel⟩,⟨1,463,0xa0042,by decide +kernel⟩] [⟨6,0,(jx 0x3c3c0c3a3a24cf1e1c84358b1b00f6),by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (ewR 316 962 0 16 [⟨31,1⟩] 0 0 0 0 0x0 0x0 10 0 8 0 [⟨619,.o 31⟩]) [⟨10,0,0x8056c09050c0605064305180e05122205123e050c3d051e100512390504e5,by decide +kernel⟩] [⟨8,0,0x4040c2c2c1e4f4f244c4c0c12060616062428061e460605f5,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 311 905 0 13 [⟨31,1⟩,⟨137,1⟩] 17 31 137 17 3 3 0x1bbce5b39b34a1ab1873da38d597ec65f293465df4863ce2dd396a4a59b5867ce4eb686624 2 0 0 0 []) [⟨2,0,0x1b050c1b0504df,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 148 626 0 14 [⟨5,1⟩,⟨41,1⟩] 19 5 41 17 3 8 0x1f180333694448c018794351906d0f520e8ce569a6931d60bb453393a90746238c8b1927c 2 0 1 0 []) [⟨2,0,0x7005a07000399,by decide +kernel⟩] [⟨1,0,0x3c3c04f1,by decide +kernel⟩] (by decide +kernel) (by decide +kernel)
]
def ms17:Array zam:=#[
  cert (e2 308 902 0 12 [⟨31,1⟩,⟨271,1⟩] 18 31 271 137 3 3 0x6ef396ce6cd286ac61cf68e3565fb197ca4d1977d218f38b74e5a92966d619f393ada2958632c 2 0 0 0 []) [⟨2,0,0x34050c340504df,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 279 962 0 12 [⟨31,1⟩,⟨211,1⟩] 17 31 211 307 3 3 0xbca3cb59bbce5b586ac61cf68e3565fb197ca4d1977d218f38b74e5a92966d619f386734 3 0 0 0 []) [⟨3,0,0x290501de29050c290504df,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 425 2810 0 16 [⟨5,1⟩,⟨23,1⟩,⟨53,1⟩] 23 5 23 53 3 5 0x8e4610440c30844610c104110191811d28c314113b2c 0 0 0 0 []) [] [] (by decide +kernel) (by decide +kernel),
  cert (e2 235 2081 0 12 [⟨29,1⟩,⟨31,1⟩] 12 29 31 431 3 5 0x1fc463f739f946a7a71a9da463b3687956075386fd66ed19748ebec 1 0 0 0 []) [⟨1,0,0x5040f9f,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (ewR 443 3126 0 16 [⟨5,4⟩] 0 0 0 0 0x0 0x0 3 0 12 0 []) [⟨3,0,0xb0001d803001217001691,by decide +kernel⟩] [⟨12,0,0x3b3b3001cc01cc0c00001e1f1f3078783601c501c53c01c301c33037370673730601c001c006414118230015cf,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 60 626 0 15 [⟨5,2⟩,⟨31,1⟩] 19 5 31 17 3 8 0xccda511230061e50d46418d41d19cad34ca1494c74840bb453393a90746238c8b1927c 4 0 2 0 []) [⟨4,0,0x50030050054050030050003b7,by decide +kernel⟩] [⟨2,0,0x3c3c7e060003f3,by decide +kernel⟩] (by decide +kernel) (by decide +kernel)
]
def ms18:Array zam:=#[
  cert (e2 295 842 0 20 [⟨5,1⟩,⟨29,1⟩] 19 5 29 61 3 3 0x6ac61cf68e3565fb197ca4d1977d218f38b74e5a92966d619f393ada2958a64649f29b4628b69f3c 4 0 1 0 []) [⟨4,0,0x3b040604000c04006c040003f3,by decide +kernel⟩] [⟨1,0,0x4c4c06c9,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (ewR 266 758 0 14 [⟨17,1⟩] 0 0 0 0 0x0 0x0 1 0 15 0 [⟨577,.o 17⟩]) [⟨1,0,0x40103cf,by decide +kernel⟩] [⟨12,0,0x2302123f020c3e021e1102123a02421c02063502121b02240d021e2d02242a02182902038d,by decide +kernel⟩,⟨3,691,0x202060a021244442a,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 314 962 0 12 [⟨17,2⟩,⟨31,1⟩] 18 17 31 307 3 3 0x2f28f2d66ef396ce6cd286ac61cf68e3565fb197ca4d1977d218f38b74e5a92966d619f386734 2 0 0 0 []) [⟨2,0,0x5010c050104df,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 221 1240 0 17 [⟨5,1⟩,⟨139,1⟩] 17 5 139 17 3 5 0x4eb492fca4b958994e4a1483c462395918c6303ace22778394a3f31d972878d210ddc7776 4 0 0 0 []) [⟨4,0,0x1c004e1c00301c0001841c0006db,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (ewR 263 772 0 13 [⟨17,2⟩] 0 0 0 0 0x0 0x0 3 0 18 0 [⟨379,.o 17⟩,⟨577,.o 17⟩,⟨607,.o 17⟩]) [⟨3,0,0x501019c04013607010399,by decide +kernel⟩] [⟨12,0,0x3f020c3e021e1102123a02421c020635020c0b02061b02240d021e2d02242a02182902038d,by decide +kernel⟩,⟨6,673,0x4646060a020c0702064444180f0212230212,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (ewR 116 604 0 18 [⟨5,1⟩] 0 0 0 0 0x0 0x0 8 0 12 0 [⟨439,.o 5⟩,⟨487,.o 5⟩,⟨499,.o 5⟩,⟨571,.o 5⟩]) [⟨8,0,(jx 0x4006003004e04840e841cbdbb038b0acc),by decide +kernel⟩] [⟨12,0,(jx 0xcf1e1c1c0635350c0b0b061b1b422d2d242a2a0c088d299f02bb128b20008f),by decide +kernel⟩] (by decide +kernel) (by decide +kernel)
]
def ms19:Array zam:=#[
  cert (e2 441 3126 0 20 [⟨5,2⟩,⟨17,1⟩] 16 5 17 683 3 6 0x13bbcec62feca7ab02ae310bce3316e63516aa317380ed482591857d18af7182dd4816d696b6c 1 0 0 0 []) [⟨1,0,0x10015bd,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (ewR 173 616 0 15 [⟨5,3⟩] 0 0 0 0 0x0 0x0 8 0 13 0 [⟨397,.o 5⟩]) [⟨8,0,(jx 0x4006003004e04840e841cbdbb038b0acc),by decide +kernel⟩] [⟨12,0,(jx 0xcf1e1c1c0635350c0b0b061b1b18008d0d0d1e2d2d242a2a0c08004e128b20008f),by decide +kernel⟩,⟨1,577,0x3a3a24,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 421 2788 0 17 [⟨5,1⟩,⟨593,1⟩] 22 5 593 29 3 6 0xb6b42b594446765c71594e093467a301ce302ce905963314a2d13fe31007f9c0709c13cac4ea8c274acd4b8c60f78c0aa8ca53665 1 0 0 0 []) [⟨1,0,0x650015bd,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 287 962 0 12 [⟨31,1⟩,⟨229,1⟩] 21 31 229 271 3 3 0xbca3cb59bbce5b39b34a1ab1873da38d597ec65f293465df4863ce2dd396a4a59b5867ce4eb68a562991862f4 2 0 0 0 []) [⟨2,0,0x2c050c2c0504df,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (ewR 179 759 0 16 [⟨53,1⟩] 0 0 0 0 0x0 0x0 3 0 14 0 [⟨421,.o 53⟩,⟨607,.o 53⟩,⟨631,.o 53⟩]) [⟨3,0,0xa045a0a01060a0302ef,by decide +kernel⟩] [⟨12,0,0x44442a2323123f3f0c3e0b303a0b240b021e1c0b06350b121b0b240d0b1e2d0b3c290b038d,by decide +kernel⟩,⟨2,733,0x4646060b0a12,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (ewR 161 818 0 15 [⟨97,1⟩] 0 0 0 0 0x0 0x0 2 0 15 0 [⟨607,.o 97⟩,⟨631,.o 97⟩]) [⟨2,0,0x1304422813038d,by decide +kernel⟩] [⟨12,0,0x44142a2314123f140c3e14303a142414021e1c14063514121b1424140d1e2d14242a1403a5,by decide +kernel⟩,⟨3,733,0x28141e461406140a12,by decide +kernel⟩] (by decide +kernel) (by decide +kernel)
]
def ms20:Array zam:=#[
  cert (e2 292 962 0 15 [⟨29,1⟩,⟨31,1⟩] 20 29 31 271 3 3 0x2f28f2d66ef396d61ab1873da38d597ec65f293465df4863ce2dd396a4a59b5867ce4eb68a562991862f4 3 0 0 0 []) [⟨3,0,0x4c0501de05040c050404df,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 305 962 0 12 [⟨31,1⟩,⟨53,1⟩] 16 31 53 271 3 3 0x3cb59bbda6cd3873da38d597ec65f3977de2dd396a4a59b5867ce4eb68a562991862f4 1 0 0 0 []) [⟨1,0,0xa0504df,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 302 962 0 13 [⟨31,1⟩,⟨131,1⟩] 22 31 131 53 3 3 0x2f28f2d66ef396ce6cd286ac61cf68e3565fb197ca4d1977d218f38b74e5a92966d619f393ada2958a64649f2862a4 2 0 0 0 []) [⟨2,0,0x1a050c1a0504df,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 274 1065 0 12 [⟨31,1⟩,⟨41,1⟩] 15 31 41 47 3 5 0x89ce60fcc7e1e358ddda3653839da1a558bec630bbde16d38ac4a2ab582bc67be 1 0 0 0 []) [⟨1,0,0x70507df,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (ewR 112 658 0 14 [] 0 0 0 0 0x0 0x0 0 0 8 0 [⟨271,.o 17⟩,⟨277,.o 139⟩,⟨283,.o 71⟩,⟨313,.o 157⟩,⟨331,.o 83⟩,⟨367,.o 23⟩,⟨397,.o 199⟩,⟨421,.o 211⟩,⟨463,.o 29⟩]) [] [⟨8,0,0x1111123a3a2402021e1c1c063535121b1b240d0d1e2d2d03c9,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 437 3126 0 17 [⟨5,1⟩,⟨61,1⟩] 19 5 61 23 3 6 0x13bbcec62fede055c62179c662dcc6a2d546300ed482591857d18af7182dd4816d6856b2888cec51594e09356a26 1 0 0 0 []) [⟨1,0,0xc0017e9,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel)
]
def ms21:Array zam:=#[
  cert (e2 436 3126 0 16 [⟨5,1⟩,⟨103,1⟩] 19 5 103 61 3 5 0x2771881bfb29413718979c6606dcc6a06cd465de239195f4606bdc62bd485b5a56b291181ed71d594e22d1967ec 1 0 0 0 []) [⟨1,0,0x150015bd,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 236 774 0 12 [⟨29,1⟩,⟨37,1⟩] 18 29 37 157 3 3 0x5fb197ce5df78b74e5a92966d619f393ac6e2991927ce28b69f563cd68ead238f58bda1ab393e4 4 0 0 0 []) [⟨4,0,(jx 0x971e9772975a97ee),by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (ewR 53 702 0 19 [] 0 0 0 0 0x0 0x0 0 0 10 0 [⟨271,.o 17⟩,⟨277,.o 139⟩,⟨283,.o 71⟩,⟨289,.o 29⟩,⟨313,.o 157⟩,⟨331,.o 83⟩,⟨361,.o 181⟩,⟨367,.o 23⟩,⟨379,.o 19⟩,⟨397,.o 199⟩,⟨409,.o 41⟩,⟨421,.o 211⟩,⟨457,.o 229⟩,⟨463,.o 29⟩,⟨487,.o 61⟩,⟨619,.z 23 (Array.replicate 42 .ld)⟩,⟨631,.z 24 (Array.replicate 43 .ld)⟩]) [] [⟨10,0,(jx 0x2323123f3f0c3e3e303a3aad031ecf1e1c1c0635350c0b0b061b1bf6),by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 420 2822 0 17 [⟨5,1⟩,⟨587,1⟩] 27 5 587 29 3 5 0x239195f4606bdc62bd485b5a56b291181ed71d594e22d181f460e71859d22ab1981a316819ff1880ff38384e2795819b5193a560755c631ef184d46069152c5362e 1 0 0 0 []) [⟨1,0,0x640015bd,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 419 2821 0 16 [⟨5,1⟩,⟨1171,1⟩] 28 5 1171 29 3 5 0x8e4657d181af718af5216d695aca44607b5c7565388b4607d1839c616748aac66068c5a067fc6203fce0e1389e56066d464e9581d5718c7bc6135181a454b1492ad336e 1 0 0 0 []) [⟨1,0,0x19b0015bd,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (ewR 45 794 0 16 [⟨37,1⟩] 0 0 0 0 0x0 0x0 8 0 19 0 [⟨619,.o 37⟩,⟨739,.o 37⟩]) [⟨8,0,(jx 0x973607d0280612930cad0624061e1106121f068f),by decide +kernel⟩] [⟨12,0,0x3e3e1e1107123a070607031e07021e1c070635070c0b07061b07240d071e2d07242a0703a5,by decide +kernel⟩,⟨7,661,0x28281e4646060a0a124444180f0f122323123f3f0c,by decide +kernel⟩] (by decide +kernel) (by decide +kernel)
]
def ms22:Array zam:=#[
  cert (e2 424 2888 0 16 [⟨5,2⟩,⟨239,1⟩] 26 5 239 23 3 3 0x2ead18c1dd492e461afd18b7bc65bd48b75a1adb28a467b146b34e49d19f461cf18b3d259b198b2a5a2bff18f4a1ff38724e4f958aeb4619d959b53a35 1 0 0 0 []) [⟨1,0,0x2e0015bd,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 430 3054 0 17 [⟨5,2⟩,⟨127,1⟩] 24 5 127 61 3 5 0x1413718979c6606dcc6a06cd465ce0ed488e4657d181af718af5216d695aca44607b5c7565388b461039c616748aac66068c5a067fc6753fbe 1 0 0 0 []) [⟨1,0,0x190015bd,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (ewR 233 1013 0 13 [⟨29,1⟩] 0 0 0 0 0x0 0x0 13 0 4 0 [⟨607,.o 29⟩,⟨841,.o 421⟩]) [⟨12,0,0x27041e45040609041243042a2204123e040c3d041e1004123904421b04063404121a04048b,by decide +kernel⟩,⟨1,787,0x150424,by decide +kernel⟩] [⟨4,0,0x5757060605542c051e4f0506ed,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (ewR 296 1027 0 14 [⟨31,1⟩] 0 0 0 0 0x0 0x0 23 0 2 0 [⟨607,.o 31⟩,⟨619,.o 31⟩,⟨991,.o 31⟩]) [⟨12,0,0x4305180e05122205123e050c3d051e10051239052405011e1b050634050c0a05061a05048b,by decide +kernel⟩,⟨11,733,(jx 0x5030c2b051e4f05120805124c05e5050615052427051e4505f2050ca306),by decide +kernel⟩] [⟨2,0,0x15060c570607e5,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (ewR 86 972 0 16 [⟨5,2⟩] 0 0 0 0 0x0 0x0 10 0 17 0 [⟨487,.o 5⟩,⟨499,.o 5⟩,⟨607,.o 5⟩,⟨625,.o 313⟩]) [⟨10,0,(jx 0x6007e39ac01921b84348d0a841a003c04842cac2996a5ff),by decide +kernel⟩] [⟨12,0,(jx 0x4c8d128416ac289246840a8b449f0f8b238b3f8d3e92110004f7ff),by decide +kernel⟩,⟨5,841,0x4040c2c2c180200064f4f12090012,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 232 1357 0 18 [⟨5,1⟩,⟨71,1⟩] 24 5 71 17 3 5 0x2cc65353858ca1913ad24bf292e562653928520f1188e5646318c0eb3889de0e528fcc765ca1e348437768d94a0b31839c73be 6 0 0 0 []) [⟨6,0,0xe001e0e0001840e004e0e00300e0001840e0006db,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel)
]
def ms23:Array zam:=#[
  cert (e2 367 3202 0 16 [⟨5,1⟩,⟨691,1⟩] 27 5 691 61 3 5 0x63d181aca27d1a89dde07b181bfb29413718979c6606dcc6a06cd465ce0ed488e4657d181af718af5216d695aca44607b5c7565388b461039c616748aad66be 1 0 0 0 []) [⟨1,0,0x720015bd,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (ewR 283 1161 0 14 [⟨31,1⟩] 0 0 0 0 0x0 0x0 13 0 6 0 [⟨607,.o 31⟩,⟨877,.o 31⟩,⟨991,.o 31⟩]) [⟨12,0,0x4c051215052427051e45050609051243052a2205123e050c3d051e100512390524050104c1,by decide +kernel⟩,⟨1,841,0x2b0542,by decide +kernel⟩] [⟨6,0,0x62621e37061e5d0606060224330636570607e5,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (ewR 27 1089 0 17 [⟨17,1⟩] 0 0 0 0 0x0 0x0 5 0 21 0 [⟨577,.o 17⟩,⟨619,.o 17⟩,⟨859,.o 17⟩,⟨991,.o 17⟩,⟨1087,.o 17⟩]) [⟨5,0,0x60101c01b010634010c0a01061a01048b,by decide +kernel⟩] [⟨12,0,0x16022428021e4602060a02124402180f02122302123f020c3e021e1102123a0206030204df,by decide +kernel⟩,⟨9,823,0x17171233332a15020c57574e04020c2c021e4f02244c020c120206,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (ewR 94 902 0 18 [] 0 0 0 0 0x0 0x0 0 0 11 0 [⟨313,.o 157⟩,⟨331,.o 83⟩,⟨367,.o 23⟩,⟨397,.o 199⟩,⟨421,.o 211⟩,⟨457,.o 229⟩,⟨463,.o 29⟩,⟨487,.o 61⟩,⟨523,.o 131⟩,⟨541,.o 271⟩,⟨547,.o 137⟩,⟨577,.o 17⟩,⟨607,.z 25 #[.up 3,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld]⟩,⟨631,.o 79⟩]) [] [⟨11,0,0x4f4f244c4c1216162428281e4646060a0a1244442a2323123f3f0c3e3e303a3a04e5,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 429 3126 0 16 [⟨5,1⟩,⟨97,1⟩] 25 5 97 61 3 5 0x9dc6206feca504dc625e71981b731a81b35197788e4657d181af718af5216d695aca44607b5c7565388b462059d22ab1981a316819ff19d283fd3f6e 1 0 0 0 []) [⟨1,0,0x130015bd,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (ewR 268 1094 0 18 [⟨5,2⟩] 0 0 0 0 0x0 0x0 8 0 21 0 [⟨499,.o 5⟩,⟨619,.o 5⟩,⟨625,.o 313⟩,⟨757,.o 5⟩,⟨859,.o 5⟩,⟨991,.o 5⟩,⟨1039,.o 5⟩]) [⟨8,0,(jx 0x6007e39ac01921b84348d0a841aac0c96e7ff),by decide +kernel⟩] [⟨12,0,(jx 0x4fac4c8d128416ac28ac0a8b449f0f8b238b3f8d3e92110004f7ff),by decide +kernel⟩,⟨9,877,(jx 0x5d5d93021217171233332a15150c57574e048d2c9f0284),by decide +kernel⟩] (by decide +kernel) (by decide +kernel)
]
def ms24:Array zam:=#[
  cert (e2 183 1156 0 13 [⟨37,1⟩,⟨53,1⟩] 33 37 53 17 3 3 0x662521e9192e5618cb18c1db3923ce5f48734a7eb18fc722f28f2d66ef396ce6cd286ac61cf68e3565fb197ce5df4863ce2dd396a4a59b5867ca3f193ada50a64649f38a2c626e 3 0 0 0 []) [⟨3,0,0xa0601840a064e0a060491,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (ewR 97 1177 0 19 [⟨5,1⟩] 0 0 0 0 0x0 0x0 9 0 25 0 [⟨499,.o 5⟩,⟨625,.o 313⟩,⟨739,.o 5⟩,⟨859,.o 5⟩,⟨961,.o 5⟩,⟨1039,.o 5⟩,⟨1117,.o 5⟩]) [⟨9,0,(jx 0x90078108d058439ac01921b84348d0a841a00f6),by decide +kernel⟩] [⟨12,0,(jx 0x2844fac4c8d128416ac2892469f449f0f8b238b3f8d3e000595ff),by decide +kernel⟩,⟨12,883,(jx 0x62621819190637371e5d5d938b17171233332a158d5757de0048048d2c9f),by decide +kernel⟩,⟨1,1153,0x393912,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (ewR 205 1253 0 16 [⟨17,2⟩] 0 0 0 0 0x0 0x0 7 0 26 0 [⟨577,.o 17⟩,⟨607,.o 17⟩,⟨1087,.o 17⟩]) [⟨7,0,0x8016c09010c06011e0e014e10010c050106390104e5,by decide +kernel⟩] [⟨12,0,0x4020c2c021e4f02244c020c12020616022428021e46021844022a2302123f020c3e020595,by decide +kernel⟩,⟨12,919,0x65651e39391262621819020637371e5d02181702123302120a021815020c570206060248,by decide +kernel⟩,⟨2,1201,0x69691866660c,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 365 3581 0 16 [⟨5,1⟩,⟨661,1⟩] 29 5 661 1459 3 6 0xd9286f7382e128ddf1837758dcd282db18371580e522fb5594bc0698c67c8c33d8c07fac1ac940b18c66db4664ac32e8caca09f46a09dde76317f653d581571885e71997734 0 0 0 0 []) [] [] (by decide +kernel) (by decide +kernel),
  cert (e2 165 1370 0 12 [⟨37,1⟩,⟨97,1⟩] 35 37 97 47 3 5 0x2cc65353858c607b1911993ad24bf292e562653928520f1188e56463191383ace2273900e528fcc67c725ca1e358ddce06b38d94a0b31839da1a558bec630bbd20a7385b4e2b128aac6ab6 2 0 1 0 []) [⟨2,0,0x1306049c130605e3,by decide +kernel⟩] [⟨1,0,0x1c140ad9,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 370 3142 0 18 [⟨5,1⟩,⟨181,1⟩] 33 5 181 23 3 6 0x13bbcec62feca7ab02ae310bce3316e63516aa318076a412c8c2be8c57b8c16ea40b6b42b5944467628aca7049a33d180e718167482cb198a51689ff18e9407f9c0709c13cac4ea8c274acd53a35 1 0 0 0 []) [⟨1,0,0x240015bd,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel)
]
def ms25:Array zam:=#[
  cert (e2 371 3126 0 16 [⟨5,1⟩,⟨727,1⟩] 33 5 727 23 3 6 0x13bbcec62feca7ab02ae310bce3316e63516aa318076a412c8c2be8c57b8c16ea40b6b42b5944467628aca7049a33d180e718167482cb198a51689ff18e9407f9c0709c13cac4ea8c274acd53a35 1 0 0 0 []) [⟨1,0,0x750015bd,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 414 2977 0 17 [⟨5,1⟩,⟨563,1⟩] 36 5 563 23 3 6 0x179c662dcc6a2d546300ed482591857d18af7182dd4816d6856b2888cec51594e093467a301ce302ce905963314a2d13fe31d280ff380e138279589d5184e959a8c20f78c0aa8ca4e8e268a42658c4a9ac45e078d2ef6 3 0 0 0 []) [⟨3,0,0x600003c8600006600011ef,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 67 1370 0 19 [⟨5,2⟩,⟨37,1⟩] 36 5 37 17 3 5 0x2cc65353858c607b18644eb492fca4b958994e4a1483c46239181ad246318c0eb3889ce06f48394a3f31d972878d210ddce06b38d94a0b31839da1a558bec606f38bbd20a7385b4e2b128aac6ab6 6 0 1 0 []) [⟨6,0,0x6001e060001d2060030060001fc06006c060004f7,by decide +kernel⟩] [⟨1,0,0x1c1c0ad9,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (e2 423 3126 0 19 [⟨5,1⟩,⟨149,1⟩] 34 5 149 23 3 6 0x13bbcec62feca7ab02ae310bce3316e63516aa318076a412c8c2be8c57b8c16ea40b6b42b5944467628aca7049a33d180e718167482cb198a51689ff18e9407f9c0709c13cac4ea8c274acd46107bd36b6 1 0 0 0 []) [⟨1,0,0x1d0015bd,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (ewR 265 1475 0 13 [⟨31,1⟩] 0 0 0 0 0x0 0x0 8 0 19 0 [⟨757,.o 31⟩,⟨991,.o 31⟩]) [⟨8,0,0x9057e2b051e4f05244c0512150524270524090512430505dd,by decide +kernel⟩] [⟨12,0,(jx 0x2106d0063c69061866d065061e39061262061e37061e5dde9324330636570607e5ff),by decide +kernel⟩,⟨7,1303,0x6061276760625061813062a7206361206066e0612,by decide +kernel⟩] (by decide +kernel) (by decide +kernel),
  cert (ewR 70 1308 0 18 [⟨5,1⟩] 0 0 0 0 0x0 0x0 9 0 28 0 [⟨607,.o 5⟩,⟨625,.o 313⟩,⟨823,.o 5⟩,⟨1249,.o 5⟩,⟨1279,.o 5⟩]) [⟨9,0,(jx 0x8006c098d06920e004e108b39ac01921b843400049dff),by decide +kernel⟩] [⟨12,0,(jx 0x57004e048d2c924fac4c8d12bb2892469f44bb238b3f8d3e000595ff),by decide +kernel⟩,⟨12,997,(jx 0x66660c65651e39391262621819190637371e5d5d938b178b338b0a9f158d),by decide +kernel⟩,⟨4,1213,0x2121060c0c06020236696918,by decide +kernel⟩] (by decide +kernel) (by decide +kernel)
]
def ms26:Array zam:=#[
  cert (e2 363 3808 0 16 [⟨5,1⟩,⟨59,1⟩] 35 5 59 43 3 3 0xf5a3d9b18f6463d8d48418f1887a7c62918f2ce29b1986e4a1def39724a3bbf19bbde5bb19ba562979b5659786ac639f91873ec61ff59ae4a2cb18e6eda39995872f46213f46a4ef188bfeca7d58abd7e6e 2 0 0 0 []) [⟨2,0,0x1c400039e0b0017fb,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 418 3126 0 18 [⟨5,1⟩,⟨17,2⟩] 38 5 17 23 3 4 0x677787b18bfd943eac9b8c42f5c662ee635173518c37520c7230b7d18b7b8c1af52575a16b67082d54e0c3a30fa31ae32ae9069b198b18b44ffc60f4a3fce344e0cf2b13b51856cac303be326a307a30ab14854d8c4ccd3336 2 0 0 0 []) [⟨2,0,0x1001e0100159f,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 374 3126 0 16 [⟨5,2⟩,⟨149,1⟩] 39 5 149 23 3 6 0x27779d8c5fd94f56055c62179c662dcc6a2d546300ed482591857d18af7182dd4816d6856b2888cec51594e093467a301ce302ce905963314a2d13fe31d280ff380e138279589d5184e959a8c20f794a4e8e268a42658c4a9ac45323e 2 0 0 0 []) [⟨2,0,0x1d0002ee1d0012cf,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 210 1736 0 20 [⟨5,1⟩,⟨17,1⟩] 33 5 17 23 3 5 0x36f79d2859ca67d699ad206f382bda1a128bfde1353880a9196dc6175482e5e573284a5e0b3194d4e1631b93ad24bf292e562653928520f1188e56463483ace22778394a3f31d87abc 10 0 0 0 []) [⟨10,0,(jx 0x1ac01007201000282ff018d0192018684ff019201ec01ec010007dfff),by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 215 3121 0 12 [⟨31,1⟩,⟨139,1⟩] 36 31 139 23 3 6 0x9dc622fede055ce033d6179c662dcc6a2d546702591857d18af7182dd4816d6856b2888cec51594e0934e059d20b2c662945a27fc63a501fed04f2b13aa309d2b351841ef181551949d1c4d1484cb189535889c952fb6 1 0 0 0 []) [⟨1,0,0x1c0514fb,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 415 3103 0 16 [⟨5,2⟩,⟨227,1⟩] 39 5 227 23 3 6 0x1d8c5fd94f56055c62179c662dcc6a2d546300ed482591857d18af7182dd4816d6856b2888cec51594e093467a301ce302ce905963314a2d13fe31d280ff380e138279589d5184e959a8c20f78c0aa8ca4e8e268a42658c4a9ac45323e 3 0 0 0 []) [⟨3,0,0x2b0003c82b00062b0011ef,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel)
]
def ms27:Array zam:=#[
  cert (e2 413 3126 0 16 [⟨5,1⟩,⟨101,1⟩] 40 5 101 23 3 6 0x9dde76317f653d581571885e7198b731a8b5518c03b520964615f462bdc60b75205b5a15aca2233b145653824d280e718167482cb198a51689ff380ff380e138279589d5184e959a8c20f78c0aa8ca4e8e268a42658c4a9ac45e078ce11cd2e6e 1 0 0 0 []) [⟨1,0,0x140011f5,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 375 3126 0 17 [⟨5,1⟩,⟨383,1⟩] 42 5 383 23 3 6 0x27779d9cf56055c62179c662dcc6a2d546300ed482591857d18af7182dd4816d6856b2888cec51594e093467a301ce302ce905963314a2d13fe31d280ff380e138279589d5184e959a8c20f78c0aa8ca4e8e268a42658c4a9ac45e078ce11cd603952b76 4 0 0 0 []) [⟨4,0,0x460002b8460003c8460006460011ef,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 412 3126 0 16 [⟨5,2⟩,⟨17,1⟩] 37 5 17 23 3 5 0x9dc6206feca07d584dc625e71981b731a81b3519c239195f4606bdc62bd485b5a56b384565388b4607d2859d22ab1981a316819ff19d283fda2795819b5193a561807bc613519d192c524ab1819331c878ce473583952b76 4 0 0 0 []) [⟨4,0,0x1001e01000398010012010011f5,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 376 3126 0 18 [⟨5,1⟩,⟨193,1⟩] 44 5 193 17 3 6 0x4eef3b18bfb29eac0ab8c42f38cc5b98d45aa8c5ce03b520964615f462bdc60b75205b5a15aca11d971c5653824d19e8c0738c0b3a41658cc528b44ff8c74a03fce0384e09e562754613a566a5c6307bc6055465274713452132c6254d6701e338473580e5292b24 3 0 0 0 []) [⟨3,0,0x260003c8260006260011ef,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 411 3126 0 17 [⟨5,2⟩,⟨109,1⟩] 43 5 109 17 3 6 0x4eef3b18bfb29eac0ab8c42f38cc5b98d45aa8c5de0964615f462bdc60b75205b5a15aca11d971c5653824d19e8c0738c0b3a41658cc528b44ff8c74a03fce0384e09e562754613a566a5c6307bc6055465274713452132c6254d6701e338473580e5292b24 4 0 0 0 []) [⟨4,0,0x170054170003c8170006170011ef,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 409 3126 0 20 [⟨5,1⟩,⟨67,1⟩] 46 5 67 23 3 6 0x9dde76317f653d581571885e7198b731a8b5518c03b520964615f462bdc60b75205b5a15aca2233b145653824d19e8c0738c0b3a41658cc528b44ff8c74a03fce0384e09e562754613a566a3083de302aa3293a389a290996312a6b11781e338473580e5288ac0769cbd27a5 3 0 0 0 []) [⟨3,0,0xd0003c80d00060d0011ef,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel)
]
def ms28:Array zam:=#[
  cert (e2 408 3126 0 16 [⟨5,1⟩,⟨1069,1⟩] 47 5 1069 23 3 6 0x9dde76317f653d581571885e7198b731a8b5518c03b520964615f462bdc60b75205b5a15aca2233b145653824d19e8c0738c0b3a41658cc528b44ff8c74a03fce0384e09e562754613a566a3083de302aa3293a389a290996312a6b11781e338473580e5288ac0769cbcd030d26fe 3 0 0 0 []) [⟨3,0,(jx 0x8396c8ff838483ceefff),by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 393 2810 0 16 [⟨5,1⟩,⟨17,1⟩,⟨53,1⟩] 55 5 17 53 3 6 0x12c8c20881861021718c104110191810e94618a08a17188410e8c808a182186284286173841148c4a3021023860c8bc610c30f33c 0 0 0 0 []) [] [] (by decide +kernel) (by decide +kernel),
  cert (e2 407 3126 0 17 [⟨5,1⟩,⟨41,1⟩] 43 5 41 23 3 5 0x2771881bfb281f5613718979c6606dcc6a06cd46708e4657d181af718af5216d695aca44611594e22d181f4a16748aac66068c5a067fc674a0ff689e56066d464e958601ef184d467464b1492ac6064cd645e1e3391cd60e5783b4e3028c6061b526e6 2 0 0 0 []) [⟨2,0,0x70003c8070011f5,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel),
  cert (e2 360 4395 0 16 [⟨5,1⟩,⟨619,1⟩] 46 5 619 17 3 4 0x9498c8c4d6147a3322b9291599c4954a0dca6cce5fd244b29126f0611285918b90ddb3fba30ff558fdd8ec1e923edd21f6270715685f165777c660f5610f4d8cec8c7a55216c625ce55d61e3e31b62ba6723630b23117250ef738368946efc60eeeb1b9d2835d8c1dc56355d1d5b3fe 3 0 0 0 []) [⟨3,0,0x6b0001c06b00786b001e87,by decide +kernel⟩] [] (by decide +kernel) (by decide +kernel)
]
def ziX:Array zam:=ms0 ++ ms1 ++ ms2 ++ ms3 ++ ms4 ++ ms5 ++ ms6 ++ ms7 ++ ms8 ++ ms9 ++ ms10 ++ ms11 ++ ms12 ++ ms13 ++ ms14 ++ ms15 ++ ms16 ++ ms17 ++ ms18 ++ ms19 ++ ms20 ++ ms21 ++ ms22 ++ ms23 ++ ms24 ++ ms25 ++ ms26 ++ ms27 ++ ms28
end EW

theorem ew4 {f:Nat→Bool} {s:Nat} (n:Nat)
    (a:ewT f s n) (b:ewT f (s+n) n)
    (c:ewT f (s+n+n) n) (d:ewT f (s+n+n+n) n) :
    ewT f s (n+n+(n+n)):=by
  have t:=ewJ a b
  have u:=ewJ c d
  exact ewJ t (by simpa only [Nat.add_assoc] using u)

def packedGaps:Nat→Nat→Nat→List Nat
  | 0,_,_ => []
  | n+1,x,w => x :: packedGaps n (x+6*(w%32)) (w>>>5)
namespace EW.Q172
def row:=e2 417 3321 0 16 [⟨5,1⟩] 3 5 23 29 4 6 0xec5e9aaa529a65 32 0 14 0 [⟨2749,.o 5⟩]
def fi:List (ewC (fRule row)):=[⟨12,0,(jx 0x48d198b138b3b92019eff846a004e2e841d8d659f64bd9bff92018b87ff),by decide +kernel⟩,⟨12,2551,(jx 0x409f22ac718d018d708b33840c841584219f3d003601a4ffac01a1ff84),by decide +kernel⟩,⟨8,2791,(jx 0xb8b0c921e86a2ff01aeff9f179f368473bdacff84),by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[⟨12,0,0x1830183061a001e4a4a0c21210601d601d62401d201d21e7e7e123d3d3c3b3b3001cc01cc5a78003601c50016e5,by decide +kernel⟩,⟨2,3307,0x601d801d806,by decide +kernel⟩]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 327899 327680 [3,7,11,13,19,31,37,2293]) 2294 3321 heads
theorem t0:ewT tile 0 3:=by decide +kernel
theorem t1:ewT tile 3 3:=by decide +kernel
theorem t2:ewT tile 6 3:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ t0 (ewJ t1 t2))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q172
namespace EW.Q173
def row:=e2 416 3318 0 19 [⟨5,1⟩] 3 5 23 29 4 6 0xec5e9aaa529a65 27 0 13 0 ([⟨2293,.o 5⟩])
def fi:List (ewC (fRule row)):=[⟨12,0,(jx 0x1a4ffac01a1ff8b19ac3b92019eff846a004e2e841d8d659f64bd9bff92018b87ff),by decide +kernel⟩,⟨12,2593,(jx 0x3bb368473bdacff84409f22ac718d018d708b338b219f3d0036),by decide +kernel⟩,⟨3,2851,0xc001e1e0001a201ae0006,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[⟨12,0,0x1830183244a4a0c21210601d601d62401d201d21e7e7e0609090c3d3d3c3b3b3001cc01cc5a78003601c50016e5,by decide +kernel⟩,⟨1,3307,0x1d801d806,by decide +kernel⟩]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 2623189 2621440 [3,7,11,13,19,31,37,2287]) 2288 3318 heads
theorem t0:ewT tile 0 3:=by decide +kernel
theorem t1:ewT tile 3 3:=by decide +kernel
theorem t2:ewT tile 6 3:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ t0 (ewJ t1 t2))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q173
namespace EW.Q174
def row:=e2 379 3126 0 16 [⟨5,1⟩,⟨17,1⟩,⟨47,1⟩] 51 5 17 47 3 5 0x1c10850601906811739010411030c2045c6304104406460474a30c504517188411d19011430430c51c317384101a526ae 1 0 0 0 []
def fi:List (ewC (fRule row)):=[⟨1,0,0x10011a1,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 261941537 261816320 [3,7,11,13,19,31,37,1597]) 2091 3126 heads
theorem t0:ewT tile 0 3:=by decide +kernel
theorem t1:ewT tile 3 3:=by decide +kernel
theorem t2:ewT tile 6 3:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ t0 (ewJ t1 t2))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q174
namespace EW.Q175
def row:=e2 406 3126 0 17 [⟨5,1⟩,⟨521,1⟩] 49 5 521 23 3 6 0x13bbcec62feca7ab02ae310bce3316e63516aa318076a412c8c2be8c57b8c16ea40b6b42b5944467628aca7049a33d180e718167482cb198a51689ff18e9407f9c0709c13cac4ea8c274acd46107bc6055465274713452132c6254d622f03c6708e6b01ca511580ed3979a0618c4368ca526ae 3 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨3,0,0x5b0003c85b00065b0011ef,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 341655743 341442560 [3,7,11,13,19,31,37,2083]) 2084 3126 heads
theorem t0:ewT tile 0 3:=by decide +kernel
theorem t1:ewT tile 3 3:=by decide +kernel
theorem t2:ewT tile 6 3:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ t0 (ewJ t1 t2))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q175
namespace EW.Q176
def row:=ewR 146 1682 0 16 [⟨41,1⟩] 1 17 41 47 0x0 0xcbd 15 0 23 0 ([⟨631,.o 41⟩,⟨1303,.o 41⟩])
def fi:List (ewC (fRule row)):=[⟨12,0,0x705542b071e4f07244c071215072427071e45070609071243072a2207123e070c3d070595,by decide +kernel⟩,⟨3,991,0xb0701d207013609072a,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[⟨12,0,0x1208066e6e1e08023669081866080c65081e39081262081e37081e5d082a330836570807e5,by decide +kernel⟩,⟨11,1327,0x50518018401841e070706018001804e27270c47473c04041276760625251813132a727236,by decide +kernel⟩]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 2691293 2686976 [3,5,7,11,13,19,79,163]) 623 1682 heads
theorem t0:ewT tile 0 3:=by decide +kernel
theorem t1:ewT tile 3 3:=by decide +kernel
theorem t2:ewT tile 6 3:=by decide +kernel
set_option maxRecDepth 4096 in
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ t0 (ewJ t1 t2))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q176
namespace EW.Q177
def row:=e2 405 3126 0 16 [⟨5,1⟩,⟨79,1⟩] 44 5 79 23 3 6 0x277188bfb29eac0ab8c42f38cc5b98d45aa8ce04b230afa315ee305ba902dad0ad651119d8a2b29c1268cf4a059d20b2c662945a27fc63a501fed04f2b13aa309d2b351841ef181551949d1c4d1484cb18953588bc0f19c239ac072bc0769cbcd030c621b4661125232e 2 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨2,0,0x100003c8100011f5,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 25902701 25886720 [3,7,11,13,19,31,37,2053]) 2054 3126 heads
theorem t0:ewT tile 0 3:=by decide +kernel
theorem t1:ewT tile 3 3:=by decide +kernel
theorem t2:ewT tile 6 3:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ t0 (ewJ t1 t2))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q177
namespace EW.Q178
def row:=e2 380 3126 0 16 [⟨5,1⟩,⟨811,1⟩] 51 5 811 23 3 6 0x13bbcec62feca7ab02ae310bce3316e63516aa318076a412c8c2be8c57b8c16ea40b6b42b5944467628aca7049a33d180e718167482cb198a51689ff18e9407f9c0709c13cac4ea8c274acd46107bc6055465274713452132c6254d622f03c6708e6b01ca511580ed3979a0618c4368ca46211256033d2236 3 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨3,0,0x7d0003c87d00067d0011ef,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 265878041 265748480 [3,7,11,13,19,31,37,1621]) 2052 3126 heads
theorem t0:ewT tile 0 3:=by decide +kernel
theorem t1:ewT tile 3 3:=by decide +kernel
theorem t2:ewT tile 6 3:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ t0 (ewJ t1 t2))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q178
namespace EW.Q179
def row:=e2 404 3126 0 16 [⟨5,1⟩,⟨1009,1⟩] 51 5 1009 23 3 6 0x13bbcec62feca7ab02ae310bce3316e63516aa318076a412c8c2be8c57b8c16ea40b6b42b5944467628aca7049a33d180e718167482cb198a51689ff18e9407f9c0709c13cac4ea8c274acd46107bc6055465274713452132c6254d622f03c6708e6b01ca511580ed3979a0618c4368ca46211256033d2236 3 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨3,0,0x1910003c80191000601910011ef,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 330830357 330629120 [3,7,11,13,19,31,37,2017]) 2018 3126 heads
theorem t0:ewT tile 0 3:=by decide +kernel
theorem t1:ewT tile 3 3:=by decide +kernel
theorem t2:ewT tile 6 3:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ t0 (ewJ t1 t2))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q179
namespace EW.Q180
def row:=e2 403 3126 0 17 [⟨5,1⟩,⟨503,1⟩] 52 5 503 23 3 6 0x13bbcec62feca7ab02ae310bce3316e63516aa318076a412c8c2be8c57b8c16ea40b6b42b5944467628aca7049a33d180e718167482cb198a51689ff18e9407f9c0709c13cac4ea8c274acd46107bc6055465274713452132c6254d622f03c6708e6b01ca511580ed3979a0618c4368ca46211256033da1fc4ff26 3 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨3,0,0x590003c8590006590011ef,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 329846231 329646080 [3,7,11,13,19,31,37,2011]) 2012 3126 heads
theorem t0:ewT tile 0 3:=by decide +kernel
theorem t1:ewT tile 3 3:=by decide +kernel
theorem t2:ewT tile 6 3:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ t0 (ewJ t1 t2))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q180
namespace EW.Q181
def row:=e2 382 3126 0 16 [⟨5,1⟩,⟨829,1⟩] 53 5 829 23 3 6 0x13bbcec62feca7ab02ae310bce3316e63516aa318076a412c8c2be8c57b8c16ea40b6b42b5944467628aca7049a33d180e718167482cb198a51689ff18e9407f9c0709c13cac4ea8c274acd46107bc6055465274713452132c6254d622f03c6708e6b01ca511580ed3979a0618c4368ca46211256033da1fc460fdcfeee 4 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨4,0,0x1800003c80180000601800002a00180000fcf,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 271782797 271646720 [3,7,11,13,19,31,37,1657]) 1997 3126 heads
theorem t0:ewT tile 0 3:=by decide +kernel
theorem t1:ewT tile 3 3:=by decide +kernel
theorem t2:ewT tile 6 3:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ t0 (ewJ t1 t2))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q181
namespace EW
def zkH:Array zam:=#[
  ⟨Q172.row,Q172.coverage⟩,
  ⟨Q173.row,Q173.coverage⟩,
  ⟨Q174.row,Q174.coverage⟩,
  ⟨Q175.row,Q175.coverage⟩,
  ⟨Q176.row,Q176.coverage⟩,
  ⟨Q177.row,Q177.coverage⟩,
  ⟨Q178.row,Q178.coverage⟩,
  ⟨Q179.row,Q179.coverage⟩,
  ⟨Q180.row,Q180.coverage⟩,
  ⟨Q181.row,Q181.coverage⟩
]
end EW
namespace EW.Q182
def row:=e2 401 3126 0 16 [⟨5,1⟩,⟨997,1⟩] 53 5 997 23 3 6 0x13bbcec62feca7ab02ae310bce3316e63516aa318076a412c8c2be8c57b8c16ea40b6b42b5944467628aca7049a33d180e718167482cb198a51689ff18e9407f9c0709c13cac4ea8c274acd46107bc6055465274713452132c6254d622f03c6708e6b01ca511580ed3979a0618c4368ca46211256033da1fc460fdcfeee 4 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨4,0,0x1900003c80190000601900002a00190000fcf,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 326893853 326696960 [3,7,11,13,19,31,37,1993]) 1994 3126 heads
theorem t0:ewT tile 0 3:=by decide +kernel
theorem t1:ewT tile 3 3:=by decide +kernel
theorem t2:ewT tile 6 3:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ t0 (ewJ t1 t2))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q182
namespace EW.Q183
def row:=e2 384 3126 0 16 [⟨5,2⟩,⟨167,1⟩] 53 5 167 23 3 6 0x13bbcec62feca7ab02ae310bce3316e63516aa318076a412c8c2be8c57b8c16ea40b6b42b5944467628aca7049a33d180e7582cb198a51689ff18e9407f9c0709c13cac4ea8c274acd46107bc6055465274713452132c6254d622f03c6708e6b01ca511580ed3979a0618c4368ca46211256033da1fc460fdce1f94fe66 5 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨5,0,0x21004e210002fa210006210002a021000fcf,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 273751049 273612800 [3,7,11,13,19,31,37,1669]) 1980 3126 heads
theorem t0:ewT tile 0 3:=by decide +kernel
theorem t1:ewT tile 3 3:=by decide +kernel
theorem t2:ewT tile 6 3:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ t0 (ewJ t1 t2))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q183
namespace EW.Q184
def row:=e2 359 4729 0 16 [⟨5,1⟩,⟨607,1⟩] 50 5 607 17 3 6 0x95d1a9a8c0a48a4a59474e491ce23fda11ec647a5e03c467a90782f0296322da3b118632286b08ba3321b2521a6710ca517281d33817f49069480c3782412948c06c976cfed187f558fdb1d8e923eba43e89c1a2b4bd4ae0f78cc75610ecb181e918ec54958c0639c0b3ac3a78c0758a0f19c0a58ca5e2be 3 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨3,0,0x680001c068007868001e87,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 198957473 198901760 [3,7,11,13,19,31,37,1213]) 3571 4729 heads
theorem t0:ewT tile 0 3:=by decide +kernel
theorem t1:ewT tile 3 3:=by decide +kernel
theorem t2:ewT tile 6 3:=by decide +kernel
theorem t3:ewT tile 9 1:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 t1) (ewJ t2 t3))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q184
namespace EW.Q185
def row:=e2 385 3126 0 16 [⟨5,1⟩,⟨29,2⟩] 51 5 29 23 3 5 0x9dde07b181bfb281f5613718979c6606dcc6a06cd46303b52239195f4606bdc62bd485b5a56b291184565388b4607d1839c616748aac66068c5a067fce0ff38384e2795819b5193a561807bc6135292c524ab1819335917878ce47358394a4560ed38c0a318186d1990a560af69fc463f739f94fe66 7 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨7,0,0x40001c6040001ae0400540400060400019c0400018404000fcf,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 275719301 275578880 [3,7,11,13,19,31,37,41]) 1963 3126 heads
theorem t0:ewT tile 0 3:=by decide +kernel
theorem t1:ewT tile 3 3:=by decide +kernel
theorem t2:ewT tile 6 3:=by decide +kernel
theorem t3:ewT tile 9 1:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 t1) (ewJ t2 t3))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q185
namespace EW.Q186
def row:=e2 399 3126 0 16 [⟨5,1⟩,⟨967,1⟩] 55 5 967 23 3 6 0x27779d8c5fd94f56055c62179c662dcc6a2d546300ed482591857d18af7182dd4816d6856b2888cec51594e093467a301ce302ce905963314a2d13fe31d280ff380e138279589d5184e959a8c20f78c0aa8ca4e8e268a42658c4a9ac45e078ce11cd60394a22b01da72f340c31886d1948c4224ac067b43f88c1fb9c3f2bcf4fafe 4 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨4,0,0x18c0003c8018c0006018c0002a0018c000fcf,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 317052593 316866560 [3,7,11,13,19,31,37,1933]) 1934 3126 heads
theorem t0:ewT tile 0 3:=by decide +kernel
theorem t1:ewT tile 3 3:=by decide +kernel
theorem t2:ewT tile 6 3:=by decide +kernel
theorem t3:ewT tile 9 1:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 t1) (ewJ t2 t3))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q186
namespace EW.Q187
def row:=e2 387 3126 0 17 [⟨5,1⟩,⟨431,1⟩] 56 5 431 23 3 6 0x27779d8c5fd94f56055c62179c662dcc6a2d546300ed482591857d18af7182dd4816d6856b2888cec51594e093467a301ce302ce905963314a2d13fe31d280ff380e138279589d5184e959a8c20f78c0aa8ca4e8e268a42658c4a9ac45e078ce11cd60394a22b01da72f340c31886d1948c4224ac067b43f88c1fb9c3f2bcf4e1f1cfa76 4 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨4,0,0x4d0003c84d00064d0002a04d000fcf,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 282608183 282460160 [3,7,11,13,19,31,37,1723]) 1909 3126 heads
theorem t0:ewT tile 0 3:=by decide +kernel
theorem t1:ewT tile 3 3:=by decide +kernel
theorem t2:ewT tile 6 3:=by decide +kernel
theorem t3:ewT tile 9 1:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 t1) (ewJ t2 t3))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q187
namespace EW.Q188
def row:=e2 373 3593 0 21 [⟨5,1⟩,⟨23,1⟩] 58 5 23 29 3 6 0xd9286f7382e128ddf1837758dcd282db18371588bcd5652f01a6319f230cf6301feb06b2502c6319b6d1992b0cba32b2827d1a827779d8c5fd94f56055c62179c662dcc6a2d55203b520964615f462bdc60b75205b5a15aca2233b185653824d19e8c0738c0b3a41658cc528b44ff8c401fe701c2704f2b13aa309d2b351881ef181551841345362e 2 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨2,0,0x30066030015bd,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 241274891 241172480 [3,7,11,13,19,31,37,1471]) 2355 3593 heads
theorem t0:ewT tile 0 3:=by decide +kernel
theorem t1:ewT tile 3 3:=by decide +kernel
theorem t2:ewT tile 6 3:=by decide +kernel
theorem t3:ewT tile 9 1:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 t1) (ewJ t2 t3))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q188
namespace EW.Q189
def row:=e2 198 3592 0 17 [⟨5,2⟩,⟨23,1⟩] 59 5 23 17 3 3 0x17ca1b92877bce5c928eefc66ef58ee74a5bb19ba5671b5659786ac639f91873ec61ff59ae4a2cb18e6ed220e66561cbd1934a4fd1a93bde7b18bfeca7d58abce19f586f3c662eeb1a8bab521dd492e461afd18b7bc65bd48b75a1adb2847b186b34e49d2873c62cf4966c662ca968affce1ff38724e4f958aeb4619d959b4623df18ab463d1866a5362e 1 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨1,0,0x30016a3,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 75398479 75366400 [3,7,11,13,19,31,43,229]) 2350 3592 heads
theorem t0:ewT tile 0 3:=by decide +kernel
theorem t1:ewT tile 3 3:=by decide +kernel
theorem t2:ewT tile 6 3:=by decide +kernel
theorem t3:ewT tile 9 1:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 t1) (ewJ t2 t3))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q189
namespace EW.Q190
def row:=e2 358 4922 0 16 [⟨5,1⟩,⟨601,1⟩] 52 5 601 17 3 6 0xfac61395e50157380d33a987be31719958c4ae8d4d4605245252ca3a7248e711fed08f6323d2f01e233d483c17814b1916d1d88c3191435845d1990d9290d33886528b940e99c0bfa4834a4061bc12094a460364bb67f68c3faac7ed8ec7491f5d21f44e0d15a5ea5707bc663ab087658c0f48c762a4ac6031de76e 3 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨3,0,0x670001c067007867001e87,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 196989221 196935680 [3,7,11,13,19,31,37,1201]) 3679 4922 heads
theorem t0:ewT tile 0 3:=by decide +kernel
theorem t1:ewT tile 3 3:=by decide +kernel
theorem t2:ewT tile 6 3:=by decide +kernel
theorem t3:ewT tile 9 1:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 t1) (ewJ t2 t3))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q190
namespace EW.Q191
def row:=e2 398 3126 0 18 [⟨5,2⟩,⟨47,1⟩] 55 5 47 23 3 5 0x277781ec606feca07d584dc625e71981b731a81b3518c0ed488e4657d181af718af5216d695aca44611594e22d181f460e71859d22ab1981a316819ff19d283fce0e1389e56066d464e958601ef184d460697474b1492ac6064cd645e1e3391cd60e5783b4e3028c6061b460691890a560af69fc463f739f95e07d39e9cfa76 5 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨5,0,0x90003c809000609004e010001d209000fcf,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 308195459 308019200 [3,7,11,13,19,31,37,1879]) 1880 3126 heads
theorem t0:ewT tile 0 3:=by decide +kernel
theorem t1:ewT tile 3 3:=by decide +kernel
theorem t2:ewT tile 6 3:=by decide +kernel
theorem t3:ewT tile 9 1:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 t1) (ewJ t2 t3))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q191
namespace EW
def zkG:Array zam:=#[
  ⟨Q182.row,Q182.coverage⟩,
  ⟨Q183.row,Q183.coverage⟩,
  ⟨Q184.row,Q184.coverage⟩,
  ⟨Q185.row,Q185.coverage⟩,
  ⟨Q186.row,Q186.coverage⟩,
  ⟨Q187.row,Q187.coverage⟩,
  ⟨Q188.row,Q188.coverage⟩,
  ⟨Q189.row,Q189.coverage⟩,
  ⟨Q190.row,Q190.coverage⟩,
  ⟨Q191.row,Q191.coverage⟩
]
end EW
namespace EW.Q192
def row:=e2 397 3126 0 16 [⟨5,1⟩,⟨937,1⟩] 57 5 937 23 3 6 0x4eef3b18bfb29eac0ab8c42f38cc5b98d45aa8c601da904b230afa315ee305ba902dad0ad651119d8a2b29c1268cf46039c6059d20b2c662945a27fc63a501fe701c2704f2b13aa309d2b351841ef181551949d1c4d1484cb18953588bc0f19c239ac0729445603b4e5e68186310da329188449580cf687f1183f7387e579e9c3e38ccbcf6be 4 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨4,0,0x18a0003c8018a0006018a0002a0018a000fcf,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 307211333 307036160 [3,7,11,13,19,31,37,1873]) 1874 3126 heads
theorem t0:ewT tile 0 3:=by decide +kernel
theorem t1:ewT tile 3 3:=by decide +kernel
theorem t2:ewT tile 6 3:=by decide +kernel
theorem t3:ewT tile 9 1:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 t1) (ewJ t2 t3))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q192
namespace EW.Q193
def row:=e2 389 3126 0 16 [⟨5,1⟩,⟨877,1⟩] 58 5 877 23 3 6 0x4eef3b18bfb29eac0ab8c42f38cc5b98d45aa8c601da904b230afa315ee305ba902dad0ad651119d8a2b29c1268cf46039c6059d20b2c662945a27fc63a501fe701c2704f2b13aa309d2b351841ef181551949d1c4d1484cb18953588bc0f19c239ac0729445603b4e5e68186310da329188449580cf687f1183f7387e579e9c3e38ccbc61da4f6a6 4 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨4,0,0x1860003c80186000601860002a00186000fcf,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 287528813 287375360 [3,7,11,13,19,31,37,1753]) 1873 3126 heads
theorem t0:ewT tile 0 3:=by decide +kernel
theorem t1:ewT tile 3 3:=by decide +kernel
theorem t2:ewT tile 6 3:=by decide +kernel
theorem t3:ewT tile 9 1:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 t1) (ewJ t2 t3))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q193
namespace EW.Q194
def row:=e2 396 3126 0 17 [⟨5,1⟩,⟨467,1⟩] 58 5 467 23 3 6 0x4eef3b18bfb29eac0ab8c42f38cc5b98d45aa8c601da904b230afa315ee305ba902dad0ad651119d8a2b29c1268cf46039c6059d20b2c662945a27fc63a501fe701c2704f2b13aa309d2b351841ef181551949d1c4d1484cb18953588bc0f19c239ac0729445603b4e5e68186310da329188449580cf687f1183f7387e579e9c3e38ccbc61da4f6a6 4 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨4,0,0x540003c8540006540002a054000fcf,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 306227207 306053120 [3,7,11,13,19,31,37,1867]) 1868 3126 heads
theorem t0:ewT tile 0 3:=by decide +kernel
theorem t1:ewT tile 3 3:=by decide +kernel
theorem t2:ewT tile 6 3:=by decide +kernel
theorem t3:ewT tile 9 1:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 t1) (ewJ t2 t3))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q194
namespace EW.Q195
def row:=e2 391 3126 0 18 [⟨5,1⟩,⟨223,1⟩] 59 5 223 23 3 6 0x4eef3b18bfb29eac0ab8c42f38cc5b98d45aa8c601da904b230afa315ee305ba902dad0ad651119d8a2b29c1268cf46039c6059d20b2c662945a27fc63a501fe701c2704f2b13aa309d2b351841ef181551949d1c4d1484cb18953588bc0f19c239ac0729445603b4e5e68186310da329188449580cf687f1183f7387e579e9c3e38ccbc61da460f4cf66e 5 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨5,0,0x2a0003c82a00062a0002a02a0001962a000eb9,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 292449443 292290560 [3,7,11,13,19,31,37,1783]) 1840 3126 heads
theorem t0:ewT tile 0 3:=by decide +kernel
theorem t1:ewT tile 3 3:=by decide +kernel
theorem t2:ewT tile 6 3:=by decide +kernel
theorem t3:ewT tile 9 2:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 t1) (ewJ t2 t3))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q195
namespace EW.Q196
def row:=e2 364 4258 0 18 [⟨5,1⟩,⟨163,1⟩] 58 5 163 41 3 5 0x6194a5ca1b3385fd20a1a520a378884a102e576c1fed19fd5607eec767512dedd27b138c95a06f547bc6675644607aac61e9181ea5481ac60a73859d672f183ad11c78ce12b18600b929bdce2e1281dbf18ddd6076b4a2bb18dc560e545f07559c0b3181cf9199ec60ff58ce4e072eda072a5663d181aca27d1a89dde07b181bfb281f5613718979d7aee 4 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨4,0,0x200001c0200078200004cc200019bb,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 213719363 213647360 [3,7,11,13,19,31,37,1303]) 2968 4258 heads
theorem t0:ewT tile 0 3:=by decide +kernel
theorem t1:ewT tile 3 3:=by decide +kernel
theorem t2:ewT tile 6 3:=by decide +kernel
theorem t3:ewT tile 9 2:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 t1) (ewJ t2 t3))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q196
namespace EW.Q197
def row:=e2 392 3126 0 16 [⟨5,2⟩,⟨179,1⟩] 59 5 179 23 3 6 0x4eef3b18bfb29eac0ab8c42f38cc5b98d45aa8c601da904b230afa315ee305ba902dad0ad651119d8a2b29c1268cf46039c6059d20b2c662945a27fc63a501fe701c2704f2b13aa309d2b351841ef181551949d1c4d1484cb18953588bc0f19c239ac0729445603b4e5e68186310da329188449580cf687f1183f7387e579e9c3e38ccbc61da460f4cf66e 5 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨5,0,0x230003c8230006230002a02300019623000eb9,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 293433569 293273600 [3,7,11,13,19,31,37,1789]) 1834 3126 heads
theorem t0:ewT tile 0 3:=by decide +kernel
theorem t1:ewT tile 3 3:=by decide +kernel
theorem t2:ewT tile 6 3:=by decide +kernel
theorem t3:ewT tile 9 2:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 t1) (ewJ t2 t3))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q197
namespace EW.Q198
def row:=e2 394 3126 0 18 [⟨5,1⟩,⟨229,1⟩] 59 5 229 23 3 6 0x4eef3b18bfb29eac0ab8c42f38cc5b98d45aa8c601da904b230afa315ee305ba902dad0ad651119d8a2b29c1268cf46039c6059d20b2c662945a27fc63a501fe701c2704f2b13aa309d2b351841ef181551949d1c4d1484cb18953588bc0f19c239ac0729445603b4e5e68186310da329188449580cf687f1183f7387e579e9c3e38ccbc61da460f4cf66e 5 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨5,0,0x2c0003c82c00062c0002a02c0001962c000eb9,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 300322451 300154880 [3,7,11,13,19,31,37,1831]) 1832 3126 heads
theorem t0:ewT tile 0 3:=by decide +kernel
theorem t1:ewT tile 3 3:=by decide +kernel
theorem t2:ewT tile 6 3:=by decide +kernel
theorem t3:ewT tile 9 2:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 t1) (ewJ t2 t3))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q198
namespace EW.Q199
def row:=ewR 126 2192 0 15 [] 0 0 0 0 0x0 0x0 0 0 24 0 ([⟨733,.o 367⟩,⟨751,.o 47⟩,⟨757,.o 379⟩,⟨787,.o 197⟩,⟨823,.o 103⟩,⟨841,.o 421⟩,⟨877,.o 439⟩,⟨907,.o 227⟩,⟨991,.o 31⟩,⟨997,.o 499⟩,⟨1033,.o 47⟩,⟨1051,.o 263⟩,⟨1087,.o 17⟩,⟨1093,.o 547⟩,⟨1123,.o 281⟩,⟨1153,.o 577⟩,⟨1171,.o 293⟩,⟨1201,.o 601⟩,⟨1213,.o 607⟩,⟨1237,.o 619⟩,⟨1291,.o 17⟩,⟨1297,.o 59⟩,⟨1303,.o 163⟩,⟨1321,.o 661⟩,⟨1327,.o 83⟩,⟨1381,.o 691⟩,⟨1423,.o 89⟩,⟨1447,.o 181⟩,⟨1453,.o 727⟩,⟨1471,.o 23⟩])
def fi:List (ewC (fRule row)):=[]
def ca:List (ewC (cRule row)):=[⟨12,0,0x202122b2b1e018a018a060404184d4d2a050518018401841e07070601800180180a023627270c47470bfb,by decide +kernel⟩,⟨12,1801,0x404120e0e06019f019f365a5a420198019806585812019701972a0d0d12019301933c01910191065353242d2d1e,by decide +kernel⟩]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 32813 32768 [3,5,7,11,13,19,79,157]) 729 2192 heads
theorem t0:ewT tile 0 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 4096 in
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact t0
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q199
namespace EW.Q200
def row:=e2 182 2810 0 14 [⟨17,1⟩,⟨53,1⟩] 67 17 53 23 3 5 0x57d181af718af5216d695ace11594e22d181f4a16748aac66068c5a067fc674a0ff689e56066d464e958601ef184d460697474b1492ac6064cc620657d31e3391cd60e539d483b4e06f44186d1990a46e7f118fdce7e5781f4e7a71981bc676918ecda1e5785cc61bf59bb4640dbde74a167299f56065199ad206f382bda1a128bfde1353880a9196dc6175482e5e573284a5e0b3194d4b366 6 0 1 0 ([])
def fi:List (ewC (fRule row)):=[⟨6,0,0xa0103980a0101a80a01360a0102a00a012a0a010ddf,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[⟨1,0,0x373715f9,by decide +kernel⟩]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 14773165 14761984 [3,5,7,11,13,19,67,211]) 1321 2810 heads
theorem t0:ewT tile 0 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 4096 in
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact t0
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q200
namespace EW.Q201
def row:=e2 402 3705 0 19 [⟨5,4⟩] 6 5 23 17 6 7 0x6b44b281f09dae8d454523a932f43c6 49 0 28 0 ([⟨2287,.o 5⟩,⟨2293,.o 5⟩,⟨2749,.o 5⟩])
def fi:List (ewC (fRule row)):=[⟨12,0,(jx 0x2b8b6092148d019217ac0d84838407ec5b9210ac0191ff8459000fdbff),by decide +kernel⟩,⟨12,2269,(jx 0x48d198b138b3b92019eff846a004e2e841d8d659f64bd9bff9201bb),by decide +kernel⟩,⟨12,2551,(jx 0x409f22ac718d018d708b33840c841584219f3d003601a4ffac01a1ff84),by decide +kernel⟩,⟨12,2791,(jx 0xbbdb7ff8d0c921eec77003601b0ff003c01aeff84038b179f368473bdacff84),by decide +kernel⟩,⟨1,3067,0x3a002a,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[⟨12,0,(jx 0x8bb12bdd8ffbd83ff841a924a8d21bdd6ffac01d2ff927e84098d3d9fe1ff),by decide +kernel⟩,⟨12,3361,0x2c2c121d000608083013000c018d018d1242420c01dc01dc064f4f1e01db01db0c4040064e4e480b0b1e,by decide +kernel⟩,⟨4,3631,0x909060f001222221e018f018f0c,by decide +kernel⟩]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 327877979 327680000 [3,7,11,13,19,31,37,1999]) 2000 3705 heads
theorem t0:ewT tile 0 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 12 2:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ t0 t1)
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q201
namespace EW
def zkF:Array zam:=#[
  ⟨Q192.row,Q192.coverage⟩,
  ⟨Q193.row,Q193.coverage⟩,
  ⟨Q194.row,Q194.coverage⟩,
  ⟨Q195.row,Q195.coverage⟩,
  ⟨Q196.row,Q196.coverage⟩,
  ⟨Q197.row,Q197.coverage⟩,
  ⟨Q198.row,Q198.coverage⟩,
  ⟨Q199.row,Q199.coverage⟩,
  ⟨Q200.row,Q200.coverage⟩,
  ⟨Q201.row,Q201.coverage⟩
]
end EW
namespace EW.Q202
def row:=e2 356 5942 0 16 [⟨5,1⟩,⟨577,1⟩] 75 5 577 23 3 6 0x2f25e05b4896265940729d3c0c92978c063a95c175288ac205cef2cc6508f2b04b630482305c2372bce508da301d6d0ae6303f672b48149580ed18ad11955f3824f195531e94944a3c8c52d9c224940788f29fe8c4fe8c9fba49f59c627b2702bab03c632b3ab8186309d6726c6907d6309caf1158157380d33a987be30c8ac625746a6a30292447252ca3a7248e711fed08f6323d2f01e233d483c17814b1916d1d88c3191435845d1990d9290d338865288074c627ee 2 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨2,0,0x63007863002787,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 189116213 189071360 [3,7,11,13,19,31,37,1153]) 4216 5942 heads
theorem t0:ewT tile 0 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 12 2:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ t0 t1)
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q202
namespace EW.Q203
def row:=e2 357 5750 0 17 [⟨5,1⟩,⟨293,1⟩] 75 5 293 23 3 6 0x40b9de598ca11e56096c6090460b846e579ca11b4603ada15cc607ece5690292b01da315a232abe7049e32aa63d2928947918a5b38449280f11e53fd189fd193f7493eb38c4f64e05756078c656757030c613ace4d8d20fac61395e22b02ae701a67530f7c619158c4ae8d4d46052488e4a59474e491ce23fda11ec647a5e03c467a90782f0296322da3b118632286b08ba3321b2521a6710ca5100e99c0bfa4834a4061bc12094a46036593fb461fd563f6dfbb6 3 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨3,0,0x380078380006c8380020bf,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 192068591 192020480 [3,7,11,13,19,31,37,1171]) 3992 5750 heads
theorem t0:ewT tile 0 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 12 2:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ t0 t1)
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q203
namespace EW.Q204
def row:=e2 400 3722 0 20 [⟨5,1⟩,⟨61,1⟩] 82 5 61 17 3 5 0x6b1829ce16759cbc61078ce12b181a4620b929bdce2e1281dbf18ddd6076b4a2bb18dc56701d56069782cc6073e4667b183fd63392858c6072eda072a5663d181aca27d1a89dde07b181bfb784dc625e71981b731a81b35197383b52239195f4606bdc62bd485b5a56b28407b5c7565388b4a0e71859d22ab1981a316819ff19d283fce0e1389e56066d464e9581d5718c7bc6135181a5d1d2c524ab18193359c1e3391cd60e52940ed381bd73c28c6061b460691890a560af69fc463f739f94fe66 6 0 1 0 ([])
def fi:List (ewC (fRule row)):=[⟨6,0,0xc0002ac0c00420c0003860c00060c0002a00c000fcf,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[⟨1,0,0x1e001e01d89,by decide +kernel⟩]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 320004971 319815680 [3,7,11,13,19,31,37,1951]) 1952 3722 heads
theorem t0:ewT tile 0 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 12 2:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ t0 t1)
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q204
namespace EW.Q205
def row:=ewR 113 2679 0 17 [] 0 0 0 0 0x0 0x0 1 0 29 0 ([⟨907,.o 227⟩,⟨991,.o 31⟩,⟨997,.o 499⟩,⟨1033,.o 47⟩,⟨1051,.o 263⟩,⟨1087,.o 17⟩,⟨1093,.o 547⟩,⟨1123,.o 281⟩,⟨1153,.o 577⟩,⟨1171,.o 293⟩,⟨1201,.o 601⟩,⟨1213,.o 607⟩,⟨1237,.o 619⟩,⟨1297,.o 59⟩,⟨1303,.o 163⟩,⟨1321,.o 661⟩,⟨1327,.o 83⟩,⟨1381,.o 691⟩,⟨1423,.o 89⟩,⟨1447,.o 181⟩,⟨1453,.o 727⟩,⟨1471,.o 23⟩,⟨1531,.o 383⟩,⟨1543,.o 193⟩,⟨1621,.o 811⟩,⟨1627,.o 37⟩,⟨1657,.o 829⟩,⟨1681,.o 29⟩,⟨1723,.o 431⟩,⟨1753,.o 877⟩,⟨1783,.o 223⟩,⟨1951,.o 61⟩,⟨2143,.o 67⟩])
def fi:List (ewC (fRule row)):=[⟨1,0,0x9010cbd,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[⟨12,0,0x15153c040418019f019f365a5a420198019806585812019701973c019301933c01910191065353242d2d1e0b020e89,by decide +kernel⟩,⟨12,2221,(jx 0x3c3c1e01aeff01aeff0668681e0404361e1e06a1066464186363d3ab1ecf12de2a5f5f1e),by decide +kernel⟩,⟨5,2503,0x2222183e3e3601b601b62401b201b206050530,by decide +kernel⟩]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 131219 131072 [3,5,7,11,13,19,79,151]) 892 2679 heads
theorem t0:ewT tile 0 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 12 2:=by decide +kernel
set_option maxRecDepth 4096 in
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ t0 t1)
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q205
namespace EW.Q206
def row:=e2 226 3769 0 13 [⟨31,1⟩,⟨71,1⟩] 80 31 71 17 3 6 0x21d96303d2b2b481675874f184078d252d2f280d9286f7382e128ddf1837758dcd282db1837159c6ab29780d318cf91867b683592816318cdb48833256197465694b09f46a09dc622fede055ce033d6179c662dcc6a2d5462ef04b230afa315ee305ba902dad0ad6508ecb8e2b29c1269c0b3a41658cc528b44ff8c74a03fda09e562754613a566a5c6307bc6055465274713452132c6254d6312a40f19c239ac0729c75203b4e5e5cf030c621b46611246e1fc460fdce1f94fe66 4 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨4,0,0xe0505940e0504d20e05018a0e050f9f,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 18039835 18030592 [3,5,7,11,13,19,61,283]) 1951 3769 heads
theorem t0:ewT tile 0 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 12 3:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ t0 t1)
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q206
namespace EW.Q207
def row:=e2 378 4068 0 17 [⟨5,2⟩,⟨79,1⟩] 93 5 79 17 3 6 0x7f68c3faac7ed8ec7491f5d21f44e0d15a5ea5707bc663ab087658c0f48c762a4ac6031ce059d61d3c6101e33814b1948c406c9437b9c170946ef8c1bbac6e69416d8c1b8ace35594bc0698c67c8c33d8c07fac1ac940b18c66db4664ac32e8caca09f46a09dde76317f653d581571885e7198b731a8b5518b9c076a412c8c2be8c57b8c16ea40b6b42b59423b2e38aca7049a33d180e718167482cb198a51689ff18e9407f9c0709c13cac4ea8c274acd4b8c60f78c0aa8ca4e8e268a42658c4a9ace03c6708e6b01ca5280769cbcb9e0618c4368ca526ae 5 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨5,0,0x100078100008ca100003c8100006100011ef,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 258989159 258867200 [3,7,11,13,19,31,37,1579]) 2123 4068 heads
theorem t0:ewT tile 0 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 12 3:=by decide +kernel
theorem t2:ewT tile 15 1:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ t0 (ewJ t1 t2))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q207
namespace EW.Q208
def row:=e2 386 4045 0 17 [⟨5,3⟩,⟨17,1⟩] 93 5 17 41 3 5 0x7eec7674a7b749ec4e3256941ef199d681eab187a4607a95206b1829ce16759cbc60eb1878ce12b18600b929bdce2e1281dbf18ddd6076b4a2bb18dc560e5781d56702cc6073e4667b183fd63392858c6072eda072a5663d181aca27d1a89dde07b181bfb281f5613718979c6606dcc6a06cd465ce0ed488e4657d181af718af5216d695ace5c6565388b4607d1839c616748aac66068c5a067fc674a0ff38384e2795819b5193a565c621ef184d467464b1492ac6064cc721e3391cd60e5783b4e5ce0a318186d1860429582bda7f118fdce7e5781f4fafe 10 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨10,0,0x1007801006c010007de01001e0100039801001201000601004e010001d201000fcf,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 278671679 278528000 [3,7,11,13,19,31,37,1699]) 1939 4045 heads
theorem t0:ewT tile 0 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 12 3:=by decide +kernel
theorem t2:ewT tile 15 2:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ t0 (ewJ t1 t2))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q208
namespace EW.Q209
def row:=e2 204 4914 0 15 [⟨17,1⟩,⟨31,1⟩] 83 17 31 23 3 6 0x1f58c2728e40ab9c7520f7c6a56312ba3535181491894b28e9c9239c47fb423d8c8f4bc0788c9520f04676d0296322da3b118632286b08ba3321b2521a6710ca5100e99c0bfa4834a4061bc1209cc1fda30fea93518fdb1d8e943eba43e89c1a2b4a5607bc7e3b2c607a5656902ceb0e9e301d6303c69296979406c9437b9c170946ef8c1bbac6e69416d8c1b8ac072bcd5652f01a6319f230cf6d06b2502c6319b6d1992b0cba3252827d1a8277188bfb78157380cf585e7198b731a8b5519c09656fe6 4 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨4,0,0x50101e40501038c0501720501199d,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 17274895 17268736 [3,5,7,11,13,19,61,271]) 2804 4914 heads
theorem t0:ewT tile 0 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 12 3:=by decide +kernel
theorem t2:ewT tile 15 2:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ t0 (ewJ t1 t2))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q209
namespace EW.Q210
def row:=e2 395 4020 0 16 [⟨5,3⟩] 8 5 23 17 6 7 0x747a5e52936b44b281f09dae8d454523a932f43c6 55 0 35 0 ([⟨1999,.o 5⟩,⟨2287,.o 5⟩,⟨2749,.o 5⟩,⟨3697,.o 5⟩,⟨3967,.o 5⟩])
def fi:List (ewC (fRule row)):=[⟨12,0,(jx 0x838407ec5b9210ac0191ff84598befbb0c8b018cff003609bd8aff8454000ecbff),by decide +kernel⟩,⟨12,2137,(jx 0x2e841d8d659f64bd9bff9201bb2b8b6092148d019217ac0d84),by decide +kernel⟩,⟨12,2389,(jx 0xc841584219f3d003601a4ffac01a1ff84048d198b138b3b92019eff846a004e),by decide +kernel⟩,⟨12,2683,(jx 0x1aeff84038b179f368473bdacff84409f22ac718d018d708b3384),by decide +kernel⟩,⟨7,2857,(jx 0x3abb0bbdb7ff8d0c921eec77003601b0ff003c),by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[⟨12,0,(jx 0xb9208bb12bdd8ffbd83ff841a924a8d21bdd6ffac01d2ff927e8b3d9fe1ff),by decide +kernel⟩,⟨12,3391,(jx 0x18fff018fff0c2c8b1d8408ec138d018dff8b428d01dcff844f9201dbff8d40844e0048),by decide +kernel⟩,⟨11,3643,0x19501951801940194124848422f2f3605001e02000601e101e1062e2e0601e001e01e0f001222001e,by decide +kernel⟩]
def heads:List Nat:=packedGaps 103 1867 0x8220cc54942109023284230a043104a2094e5384212882628d47088a84a8232042120c620846108489304431942540421204a418ca228c610a0a6088271a421
def tile:Nat→Bool:=zap (zav 8196617 8192000 [3,7,11,13,19,31,37,43]) 1850 4020 heads
theorem t0:ewT tile 0 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 8 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t2:ewT tile 16 1:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  have eq:zai row fi ca=heads:=by decide +kernel
  rw [eq]
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ t0 (ewJ t1 t2))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q210
namespace EW.Q211
def row:=e2 368 4736 0 19 [⟨5,1⟩,⟨89,1⟩] 102 5 89 17 3 6 0xac625746a6a3084a59474e491ce23fda11ec647a5e03c467a90782f0296322da3b118632286b08ba3321b2521a6710ca517281d33817f49069480c3782412948c5da3fb461fd563f6c763a48fae90fa27068ad2f52b83de331d5843b2c607a463b152563018e702ceb0e9e3080f19c0a58ca46a1bdce0b84a377c60ddd63734a0b6c60dc5671aaca5e034c633e4619ec603fd60d64a058c6336da332561974656504fa3504eef3b18bfb29eac0ab8c42f38cc5b98d45aa8c5ce03b520964615f462bdc60b75205b5a15aca11d971c5653824d19e8c0738c0b3a41658cc528b44ff8c74a03fce0384e09e53e3e 5 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨5,0,0x120001c0120078120002a0120006aa120015bd,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 233401883 233308160 [3,7,11,13,19,31,37,1423]) 2490 4736 heads
theorem t0:ewT tile 0 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 12 3:=by decide +kernel
theorem t2:ewT tile 15 3:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ t0 (ewJ t1 t2))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q211
namespace EW
def zkE:Array zam:=#[
  ⟨Q202.row,Q202.coverage⟩,
  ⟨Q203.row,Q203.coverage⟩,
  ⟨Q204.row,Q204.coverage⟩,
  ⟨Q205.row,Q205.coverage⟩,
  ⟨Q206.row,Q206.coverage⟩,
  ⟨Q207.row,Q207.coverage⟩,
  ⟨Q208.row,Q208.coverage⟩,
  ⟨Q209.row,Q209.coverage⟩,
  ⟨Q210.row,Q210.coverage⟩,
  ⟨Q211.row,Q211.coverage⟩
]
end EW
namespace EW.Q212
def row:=e2 388 4145 0 16 [⟨5,1⟩,⟨67,1⟩] 90 5 67 17 3 6 0x48252918bb47f68c3faac7ed8ec7491f5d21f44e0d15a5ea5707bc7a10ecb181e918ec5495a40b3ac3a78c203c69291880d9286f7382e128ddf18377782db1837159c6ab29780d318cf91867b683592816318cdb68cc95865d1959413e8d413b8c45fd94f56055c62179c662dcc6a2d5462ef04b230afa315ee305ba902dad0ad6508ecb8e2b29c1268cf4a059d20b2c662945a27fc63a501fed04f2b13aa309d2b352e3183de302aa3293a389a290996312a6b380f19c239ac072bc0769cbcba64368cc2248dc3f88c1fb9c3f2bcf4e1f1cfa76 6 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨6,0,0xd0003e60d0005dc0d0003c80d0001960d0001900d000fcf,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 21966197 21954560 [3,7,11,13,19,31,37,1741]) 1887 4145 heads
theorem t0:ewT tile 0 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 12 3:=by decide +kernel
theorem t2:ewT tile 15 3:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ t0 (ewJ t1 t2))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q212
namespace EW.Q213
def row:=e2 66 4914 0 20 [⟨5,2⟩,⟨17,1⟩] 103 5 17 23 3 6 0x7d6309ca3902ae71d483df186456312ba3535181491894b28e9c9239c47fb423d8c8f4bc0788c95676d0296322da3b118632286b08ba3321b2521a6710ca5100e99c0bfa48348dc12094a4660fed187f549a8c7ed8ec74a1f5d21f44e0d15a52325481ef198eb47658c0f48c762a4ac6031ce059d61d3c603ac6078ce052c652d2f280d9286f7382e128ddf1837758dcd282db18371580e579aaca5e034c633e4619ec603fd60d64a058c6336da33256197464a504fa3504eef3b18bfb29eac0ab8c42f38cc5b98d45aa8c601da904b230afa315ee305ba902dad0ad67082b29c1268cf46039c6059d20b2d66be 10 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨10,0,0x10005be010006010001ba010001e40100038c010072010001e4010001fc01001e0100159f,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 445813511 445644800 [3,7,11,13,19,31,67,79]) 2642 4914 heads
theorem t0:ewT tile 0 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 12 3:=by decide +kernel
theorem t2:ewT tile 15 3:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ t0 (ewJ t1 t2))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q213
namespace EW.Q214
def row:=e2 164 5441 0 13 [⟨17,1⟩,⟨97,1⟩] 95 17 97 43 3 6 0x2abe7049e32aa65d02963128f2314b6708925171e93fd189fd193f7493eb38b9c9ec9c0aeac0f18c7554a309d6726c6907d6309ca3902ae701a67530f7c6a1095d1a9a8c0a48c4a59474e491ce23fda11ec647a5e03c467a95776d0296322da3b118632286b08ba3321b2521a6710ca517281d33817f4906948fbc1209c06c976cfed187f549a8c7ed8cc7d23a50fae90fa27068ad2f52b83de3f1d96303d231d8a9200b3ac3a78c0758c0f1a4a5a5e501b250dee705c251bbe306eeb1b9a505b6306e2b01caf35594bc0698c67c8c33db41ac940b18c66db4664ac32e8c94909f5a726 3 0 2 0 ([])
def fi:List (ewC (fRule row)):=[⟨3,0,0x1301038c1301721301199d,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[⟨2,0,0x140230140227ff,by decide +kernel⟩]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 13512895 13508608 [3,5,7,11,13,19,67,193]) 3152 5441 heads
theorem t0:ewT tile 0 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 12 3:=by decide +kernel
theorem t2:ewT tile 15 3:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ t0 (ewJ t1 t2))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q214
namespace EW.Q215
def row:=e2 390 4240 0 20 [⟨5,2⟩] 9 5 23 17 6 7 0x2c998747a5e52936b44b281f09dae8d454523a932f43c6 52 0 42 0 ([⟨1999,.o 5⟩,⟨2293,.o 5⟩,⟨3517,.o 5⟩,⟨3847,.o 5⟩,⟨3967,.o 5⟩,⟨4159,.o 5⟩])
def fi:List (ewC (fRule row)):=[⟨12,0,(jx 0x838407ec5b9210ac0191ff84598befbb0c8b018cff003609bd8aff8454000ecbff),by decide +kernel⟩,⟨12,2137,(jx 0x6a004e2e841d8d659f64bd9bff9201bb2b8b60bb019217ac0d84),by decide +kernel⟩,⟨12,2467,(jx 0x18d708b338d1584219f3d003601a4ffac01a1ff8b198b138b3b92019eff84),by decide +kernel⟩,⟨12,2719,(jx 0x1eec77003601b0ff003c01aeff84038b179f368473bdacff84409f22ac718d),by decide +kernel⟩,⟨4,3019,(jx 0x3abb0bbdb7ff8d0c92),by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[⟨12,0,(jx 0x8bb12bdd8ffbd83ff841a924a8d21bdd6ffac01d2ff927e84098d3d9fe1ff),by decide +kernel⟩,⟨12,3361,(jx 0xfec018fff8d2c8b1d0036138d018dff8b428b4f9201dbff8d40844e00480b92),by decide +kernel⟩,⟨12,3691,0x1ee01ee06019901991e01ec01ec5a019501951801940194124848422f003605002401e100062e000601e00018090006,by decide +kernel⟩,⟨6,4057,0x4000c2a2a2a01f101f1180e002a32320c08082a,by decide +kernel⟩]
def heads:List Nat:=packedGaps 109 1867 0x11c61388260952411066091260848140423488620944129ca708425104c508947088a84a823204212184108c41224c318ca12a021090251906728c610a0a6088271a421
def tile:Nat→Bool:=zap (zav 26228449 26214400 [3,7,11,13,19,31,37,1759]) 1866 4240 heads
theorem t0:ewT tile 0 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 8 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t2:ewT tile 16 2:=by decide +kernel
theorem t3:ewT tile 18 1:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  have eq:zai row fi ca=heads:=by decide +kernel
  rw [eq]
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 t1) (ewJ t2 t3))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q215
namespace EW.Q216
def row:=e2 383 4556 0 22 [⟨5,1⟩] 9 5 23 17 6 7 0x2c998747a5e52936b44b281f09dae8d454523a932f43c6 46 0 51 0 ([⟨1999,.o 5⟩,⟨2293,.o 5⟩,⟨2749,.o 5⟩,⟨3967,.o 5⟩])
def fi:List (ewC (fRule row)):=[⟨12,0,(jx 0x19bff9201bb2b8b609214bb17ac0d848300365b00420191ff84598bef000fc9ff),by decide +kernel⟩,⟨12,2341,(jx 0x3d003601a4ffac01a1ff84048d19ac3b92019eff846a004e2e841d8d659f6484),by decide +kernel⟩,⟨12,2647,(jx 0x3bb368473bdacff84409f22ac718d018d708b33840c8d219f),by decide +kernel⟩,⟨10,2851,0xd00039e010003a4110001d23a003001b7000c0c001e1e003077003601b0003c01ae0006,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[⟨12,0,(jx 0x4e00480b9208ec01d8ffbd83ffac4a8d21bdd6ffac01d2ff927e84098d3d9fe1ff),by decide +kernel⟩,⟨12,3463,(jx 0x99f2292018fff8d2c9f08ec138d018dff8b428d01dcff844f9201dbff8d4084),by decide +kernel⟩,⟨12,3697,0x32320c08082a01ee01ee06019901991e01ec01ec5a01950018019400124800422f005a01e100062e000601e00018,by decide +kernel⟩,⟨12,4111,0x1d1d0601fb01fb4e01a101a10601f801f81e5c5c3601f501f50c01f401f412019e019e0c04000c2a2a1226001801f101f142,by decide +kernel⟩,⟨3,4447,0x1900060d0d1850502a,by decide +kernel⟩]
def heads:List Nat:=packedGaps 110 1993 0x121c2d0952218843210e20982549044198ae084242142122043104a2094e538426104c50894811509504e1084831882118444498223142540421204a320ca718c2958441
def tile:Nat→Bool:=zap (zav 20982071 20971520 [3,7,11,13,19,31,37,1663]) 1988 4556 heads
theorem t0:ewT tile 0 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 8 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t2:ewT tile 16 2:=by decide +kernel
theorem t3:ewT tile 18 2:=by decide +kernel
theorem t4:ewT tile 20 1:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  have eq:zai row fi ca=heads:=by decide +kernel
  rw [eq]
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 t1) (ewJ t2 (ewJ t3 t4)))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q216
namespace EW.Q217
def row:=e2 354 7330 0 17 [⟨5,1⟩,⟨281,1⟩] 114 5 281 23 3 6 0x15912c0d952339ca6b38ae33522b81c2702e6b0e0de48d4db5ac0618ceca052de0574e6a31af250db6b04ee50ad630daab019eacb69fc727a306c6902ce3018ebcb690d267dce0b2de11a9c0789d1cce53854d1a854738ccd48cc7188e8cc798c0e38cc769cf466385a0525103255ae0638cc38a4c328c6288c4061923209cbfd94bfaac5f99cbee8ca522f9c65f2d617bc66079562f25e05b4896265940729d3c0c92978c063a95c175288ac205cef2cc6508f2b04b630482305c2372bce508da301d6d0ae6303f672b48149580ed18ad11955f3824f195531e94944a3c8c52d9c224940788f29fe8c4fe8c9fba49f59c627b2702bab03c632b3ab8186309d6726c6907d6309caf1158157380d33a987be30c8ac62574667ae 4 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨4,0,0x360006c8360008b836007836002787,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 184195583 184156160 [3,7,11,13,19,31,37,1123]) 4672 7330 heads
theorem t0:ewT tile 0 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 12 3:=by decide +kernel
theorem t2:ewT tile 15 3:=by decide +kernel
theorem t3:ewT tile 18 3:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 t1) (ewJ t2 t3))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q217
namespace EW.Q218
def row:=e2 381 4709 0 17 [⟨5,1⟩] 10 5 23 17 6 7 0xc481bcac998747a5e52936b44b281f09dae8d454523a932f43c6 47 0 54 0 ([⟨3253,.o 5⟩,⟨3967,.o 5⟩,⟨4159,.o 5⟩])
def fi:List (ewC (fRule row)):=[⟨12,0,(jx 0x64bd9bff9201bb2b8b60bb019217ac0d84838407ec5b9210001085ff),by decide +kernel⟩,⟨12,2347,(jx 0x219f3d003601a4ffac01a1ff8b198b138b3b92019eff846a004e2e841d8d659f),by decide +kernel⟩,⟨12,2671,(jx 0x38b179f368473bdacff84409f22ac718d018d708b338d1584),by decide +kernel⟩,⟨11,2851,(jx 0xd96ceff0e0002f4ff1186d2ff3abb0bbdb7ff8d0c921eec77003601b0ff003c01aeff84),by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[⟨12,0,(jx 0x40844e00480b9208ec01d8ffbd83ff841a924a8d21bb01d2ff927e8b3d9fe1ff),by decide +kernel⟩,⟨12,3469,(jx 0x2ebde0ff9f090036018fff8d2c8b1d0036138d018dff8b428d01dcff844f9201dbff8d),by decide +kernel⟩,⟨12,3727,0x1f101f14232000c08002a01ee00060199001e01ec005a01950018019400124800422f003605002401e10006,by decide +kernel⟩,⟨12,4177,0x19001e50502a1d000601fb01fb4e01a101a10601f801f81e5c5c3601f501f50c01f401f412019e019e0c04000c2a002a,by decide +kernel⟩,⟨6,4519,0x1a601a60c050512028302831201a401a424616106028102812a,by decide +kernel⟩]
def heads:List Nat:=packedGaps 114 2053 0x110c6609ca70b4254886211c613882609524110662a4c1090280846910c4128825394e1084a2098a351c222a12a08c8108486104231048930c63284a808424094e33946308505
def tile:Nat→Bool:=zap (zav 655681 655360 [3,7,11,13,19,31,37,1627]) 2042 4709 heads
theorem t0:ewT tile 0 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 8 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t2:ewT tile 16 2:=by decide +kernel
theorem t3:ewT tile 18 2:=by decide +kernel
theorem t4:ewT tile 20 1:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  have eq:zai row fi ca=heads:=by decide +kernel
  rw [eq]
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 t1) (ewJ t2 (ewJ t3 t4)))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q218
namespace EW.Q219
def row:=e2 57 4428 0 18 [⟨19,1⟩] 10 19 17 23 6 7 0x59328e8f8bca526d68a6503e23b5c9a8a4a475265ef1353926 30 0 76 0 ([⟨1759,.o 19⟩,⟨2089,.o 19⟩,⟨2293,.o 19⟩,⟨2887,.o 19⟩,⟨3001,.o 19⟩,⟨3343,.o 19⟩,⟨3967,.o 19⟩])
def fi:List (ewC (fRule row)):=[⟨12,0,0xc0212018c0236090206018a02065402242c022a2302062a021e018602060302184d022a04020d91,by decide +kernel⟩,⟨12,1951,0x1d024802012a2b02301402120402181702240d0206019702365b0242019102065902120190022a,by decide +kernel⟩,⟨6,2383,0xd02039e020103fe020103fe0201240c0201901902019c,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[⟨12,0,0x3e033601b6032401b203060503303c031e01ae030668034e2f031264031863030601a7035a5f0311cb,by decide +kernel⟩,⟨12,2647,0x1c5033c01c3030604032a37030673030601c00306410318230324710318700312340312220318,by decide +kernel⟩,⟨12,2917,0x18303244a030c21030601d6032401d2031e7e030609030c3d033c3b033001cc032a1f0330780336,by decide +kernel⟩,⟨12,3307,0x13030c018d018d1242420c01dc01dc064f4f1e01db01db0c4040064e4e480b0b1e08032a12030601d80306,by decide +kernel⟩,⟨12,3559,0x1940194124848422f2f5a01e101e1062e2e0601e001e01809091822221e018f018f0c2c2c180808240a0a0c,by decide +kernel⟩,⟨12,3907,0x1f401f412019e019e0c04040c2a2a1226261801f101f14232323601ee01ee0601990199180b0b0601ec01ec5a0195019518,by decide +kernel⟩,⟨4,4261,0x1a101a10601f801f81e5c5c3601f501f50c,by decide +kernel⟩]
def heads:List Nat:=packedGaps 123 1681 0x254886210c8438cc120524110662b8210908508486108620944129ca320426104822844a41c65494a1384212184108c22224c1118a12a0210902519065190630a02b08ce3484262882408487
def tile:Nat→Bool:=zap (zav 4983715 4980736 [3,5,7,11,13,31,37,79]) 1672 4428 heads
theorem t0:ewT tile 0 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 8 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t2:ewT tile 16 2:=by decide +kernel
theorem t3:ewT tile 18 2:=by decide +kernel
theorem t4:ewT tile 20 2:=by decide +kernel
set_option maxRecDepth 4096 in
theorem scan:ewS row fi ca:=by
  unfold ewS
  have eq:zai row fi ca=heads:=by decide +kernel
  rw [eq]
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 t1) (ewJ t2 (ewJ t3 t4)))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q219
namespace EW.Q220
def row:=e2 353 7646 0 16 [⟨5,1⟩,⟨43,1⟩] 115 5 43 23 3 6 0x17f380e738eed19815729d7958ed559d5b382f579cfd1889ce78a40619c3abbc44a52331ca6b38ae311580e13817358706f246a6dada7650296f02ba91af250db6b04ee50ad630daab019e534fe393d183634816719794d21a4cfb9c1658c4d4e3a319ca70a9a350a8e7199a9198e311d198f3181c7198ed498e169003256031c661c526194631446220641397fb297f558bf3397dd194a45f38cbe5ac2f78f45e4bc44a132ca3a7019252f194ac0ba94456102e779663284795825b18241182e11b95e72846d78573181fb78149580ed18ad11955f3824f195533e947918a5b3844928784ff4627f464fdd24face313d93815d581e318eac0618c2759c9b1a41f58c2728e40ab9c7520f7c66bb6 5 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨5,0,0x80006c8080005b80800038008007808002787,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 14093189 14090240 [3,7,11,13,19,31,37,1117]) 4778 7646 heads
theorem t0:ewT tile 0 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 12 3:=by decide +kernel
theorem t2:ewT tile 15 3:=by decide +kernel
theorem t3:ewT tile 18 3:=by decide +kernel
theorem t4:ewT tile 21 2:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 t1) (ewJ t2 (ewJ t3 t4)))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q220
namespace EW.Q221
def row:=e2 377 5091 0 16 [⟨5,3⟩] 11 5 29 17 7 7 0xac76531a8062579591719c3c2f2924dac8965784ec5cbb35170aca44b26 45 0 76 0 ([⟨2287,.o 5⟩,⟨2749,.o 5⟩,⟨3847,.o 5⟩,⟨4159,.o 5⟩])
def fi:List (ewC (fRule row)):=[⟨12,0,(jx 0x19eff846a004e2e841d8d659f64bd9bff9201bb2b8b6092148d01cea1ff),by decide +kernel⟩,⟨12,2473,(jx 0x708b33840c841584219f3d003601a4ffac01a1ff84048d198b138b3b92),by decide +kernel⟩,⟨12,2707,(jx 0x1eec77003601b0ff003c01aeff9f179f368473bdacff84409f22ac718d018d),by decide +kernel⟩,⟨9,3019,(jx 0x10008e2ff01ec0e8684ff1286f0ff1186d2ff3abb0bbdb7ff8d0c92),by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[⟨12,0,(jx 0xb9208ec01d8ffbd83ff841a924a8d21bdd6ffac01d2ff927e84098d3d9fe1ff),by decide +kernel⟩,⟨12,3391,(jx 0x2292018fff8d2c8b1d8408003c018dff8b428d01dcff844f9201dbff8d40844e0048),by decide +kernel⟩,⟨12,3673,(jx 0x1eeffbd99ff9201ecff005a0195ff9f0194ff8b4800422f003605ac01e1ff842ebde0ff9f099f),by decide +kernel⟩,⟨12,4057,(jx 0x1a1ffbdf8ff925c003601f5ff8d01f4ff8b019eff8d048d2a8b269f01f1ff0042328d08bb),by decide +kernel⟩,⟨12,4363,0xb0b0c01a601a60c050012028302831201a401a424616106028102812a1900060d0d1850502a1d000601fb01fb4e,by decide +kernel⟩,⟨12,4663,0x62c2c240e0e06696912028a028a185656066767481f1f2a54540604003609090601a801a83c,by decide +kernel⟩,⟨4,4999,0x28f028f12040012028d028d12202018,by decide +kernel⟩]
def heads:List Nat:=packedGaps 136 2209 0xc632042508c81394640a42a0844319827090e1684a910c4219068104c12b444198244942109023284230a043104a2094e538421288262844a38445425442042120c620846108489304431942540421204a418ca2
def tile:Nat→Bool:=zap (zav 8195759 8192000 [3,7,11,13,19,31,37,1549]) 2180 5091 heads
theorem t0:ewT tile 0 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 8 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t2:ewT tile 16 2:=by decide +kernel
theorem t3:ewT tile 18 2:=by decide +kernel
theorem t4:ewT tile 20 2:=by decide +kernel
theorem t5:ewT tile 22 1:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  have eq:zai row fi ca=heads:=by decide +kernel
  rw [eq]
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 (ewJ t1 t2)) (ewJ t3 (ewJ t4 t5)))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q221
namespace EW
def zkD:Array zam:=#[
  ⟨Q212.row,Q212.coverage⟩,
  ⟨Q213.row,Q213.coverage⟩,
  ⟨Q214.row,Q214.coverage⟩,
  ⟨Q215.row,Q215.coverage⟩,
  ⟨Q216.row,Q216.coverage⟩,
  ⟨Q217.row,Q217.coverage⟩,
  ⟨Q218.row,Q218.coverage⟩,
  ⟨Q219.row,Q219.coverage⟩,
  ⟨Q220.row,Q220.coverage⟩,
  ⟨Q221.row,Q221.coverage⟩
]
end EW
namespace EW.Q222
def row:=e2 372 5330 0 17 [⟨5,2⟩,⟨73,1⟩] 129 5 73 23 3 6 0x51e46296ce1124a1e13fd189fd193f7493eb38c4f64e05756078c656757030c613ace4d8d20fac61395e22b02ae71d483df186456312ba35351888c4a59474e491ce23fda11ec647a5e03c467a90782f0296322da3b118632286b08ba3321b2521a6710ca5100e99c0bfa4834a4061bc12094a4660fed187f558fdb1d8e912c7d7487d138345697a95c1ef198eac4463b2c607a463b152563018e702ceb0e9e311181e33814b1948c406c9437b9c170946ef8c1bbac6e69416d8c1b8ac45e6ab29780d318cf91867b180ff583592816318cdb68cc95865d1959413e8d413bbcec62feca7ab02ae310bce5716aa318076a412c8c2be8c57b8c16ea40b6b42b5944467628aca7049a33d180e718167482cb198a51689ff18e9407f9c0709c13cac4ea8c274acd46107bd36b6 7 0 1 0 ([])
def fi:List (ewC (fRule row)):=[⟨7,0,0xf00780f0006c80f0001c00f00780f0007a20f0001a80f0015bd,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[⟨1,0,0x80829d1,by decide +kernel⟩]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 239306639 239206400 [3,7,11,13,19,31,37,1459]) 2387 5330 heads
theorem t0:ewT tile 0 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 12 3:=by decide +kernel
theorem t2:ewT tile 15 3:=by decide +kernel
theorem t3:ewT tile 18 3:=by decide +kernel
theorem t4:ewT tile 21 2:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 t1) (ewJ t2 (ewJ t3 t4)))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q222
namespace EW.Q223
def row:=e2 352 8307 0 16 [⟨5,1⟩,⟨547,1⟩] 127 5 547 23 3 4 0x7a90e7b1890cacb9921843e50e755839c943ff46e7f6650e5969fbdbc7ecc625d567dfe30fbf19d90c5f65463fcae34467caab1f1b19d30c5b55c91ed65fce35ce3dba5132f26e53b7958f5aacecece0deaf3afd18dd0c4f75e2912670f37785b0c4b2e45919cf19ace8dc61d4315cd1397358706f3235375b5893187b291b793d387518dbc943aed60cee50b5b1875aac4f8b65b67f1c87d183a9a4ab8c4b8be5b613499fb9c1a6de107538f10f4735aa70b1d1a858b9c6a752352e3107a332f319971996e9c3e8ccb45a46512645b5c9719938a4c954634623112648e11397fd94bfd562fe672fbd185948beb8cbe6d617be333aab1799795d0c4b153651aa1e9e4c942f8c4b8b2baea5062b081b5de5ca650a795831d8c184460da2372bd72852e8c6db42dcc67ece16d2465637462d6232b3f3830f8caccc7a1646aea6 3 0 1 0 ([])
def fi:List (ewC (fRule row)):=[⟨3,0,0x5e0007fc5e0006c85e0030b7,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[⟨1,0,0x5d003fff,by decide +kernel⟩]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 179274953 179240960 [3,7,11,13,19,31,37,1093]) 5273 8307 heads
theorem t0:ewT tile 0 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 12 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ t0 t1)
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q223
namespace EW.Q224
def row:=e2 134 6242 0 12 [⟨37,1⟩,⟨79,1⟩] 137 37 79 17 3 6 0x30ca318a23101865cb1904e5feca5fd562fcce5f74652917ce32f96b0bde3d1792f10265947565e7c7031d4ae0ba94c05ce302aed2cc6508f2b04b630482305c2372bce508daf0ae6303f672b4814968ad11955f3824f195532e814b18947918a5b3844928bac3227fa313fa327ee927d6717393d91881e31959d5c0c3184eb39363483eb184e51c815738ea41ef8d4ac625746a6a3084a59474e491ce23fda11ec647a5e03c467a9078233b6814b1916d1d88c3191435845d1990d9290d33886528b940e99c0bfa4834a40619f7c24138bb47f68c3faa4d463f6c663e91d247d7487d138345697a95c1ef1e843b2c607a463b15256902ceb0e9e3080f1a4a5a5e501b250dee705c251bbe306eeb1b9a505b6306e2b38d5652f01a6319f230cf6d06b2502c6319b6910664ac32e8caca09f46a09dc622fede055c62179c662dcd7736 6 0 2 0 ([])
def fi:List (ewC (fRule row)):=[⟨6,0,0x100601d8100603f810066010060d90100602d6100617b9,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[⟨2,0,0x2b70701a211072fbf,by decide +kernel⟩]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 11976745 11972608 [3,5,7,11,13,19,73,157]) 2895 6242 heads
theorem t0:ewT tile 0 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 12 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t2:ewT tile 24 3:=by decide +kernel
set_option maxRecDepth 4096 in
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ t0 (ewJ t1 t2))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q224
namespace EW.Q225
def row:=ewR 16 5059 0 16 [] 0 0 0 0 0x0 0x0 8 0 62 0 ([⟨1681,.o 29⟩,⟨1699,.o 17⟩,⟨1723,.o 431⟩,⟨1753,.o 877⟩,⟨1783,.o 223⟩,⟨1789,.o 179⟩,⟨1831,.o 229⟩,⟨1867,.o 467⟩,⟨1873,.o 937⟩,⟨1879,.o 47⟩,⟨1933,.o 967⟩,⟨1951,.z 23 #[.up 3,.manyPrimes 97 257 673,.up 3,.manyPrimes 53 157 1613,.up 3,.mpw 17,.up 3,.up 13,.up 3,.mpw 641,.up 3,.manyPrimes 137 953 26317,.up 3,.manyPrimes 17 241 433,.up 3,.mpw 229,.up 3,.mpw 257,.up 3,.up 13,.up 3,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld]⟩,⟨1993,.o 997⟩,⟨2011,.o 503⟩,⟨2017,.o 1009⟩,⟨2083,.o 521⟩,⟨2137,.o 1069⟩,⟨2143,.o 67⟩,⟨2179,.o 109⟩,⟨2251,.o 563⟩,⟨2269,.o 227⟩,⟨2311,.o 17⟩,⟨2341,.o 1171⟩,⟨2347,.o 587⟩,⟨2371,.o 593⟩,⟨2383,.o 149⟩,⟨2389,.o 239⟩,⟨2467,.o 617⟩,⟨2473,.o 1237⟩,⟨2503,.o 313⟩,⟨2539,.o 127⟩,⟨2557,.o 1279⟩,⟨2593,.o 1297⟩,⟨2647,.o 331⟩,⟨2671,.o 167⟩,⟨2689,.o 269⟩,⟨2707,.o 677⟩,⟨2719,.o 17⟩,⟨2731,.o 683⟩,⟨2767,.o 173⟩,⟨2791,.o 349⟩,⟨2797,.o 1399⟩,⟨2803,.o 701⟩,⟨2809,.o 281⟩,⟨2857,.o 1429⟩,⟨2887,.o 19⟩,⟨2917,.o 1459⟩,⟨2971,.o 743⟩,⟨3019,.o 151⟩,⟨3049,.z 19 #[.up 3,.mpw 17,.up 3,.up 5,.up 3,.manyPrimes 97 257 673,.up 3,.up 5,.up 3,.mpw 17,.up 3,.up 5,.up 3,.mpw 641,.up 3,.up 5,.up 3,.manyPrimes 17 241 433,.up 3,.up 5,.up 3,.mpw 257,.up 3,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld,.ld]⟩,⟨3061,.o 1531⟩,⟨3109,.o 311⟩,⟨3169,.o 317⟩,⟨3181,.o 37⟩,⟨3187,.o 797⟩,⟨3217,.o 1609⟩,⟨3253,.o 1627⟩,⟨3259,.o 163⟩,⟨3271,.o 409⟩,⟨3307,.o 827⟩,⟨3313,.o 1657⟩,⟨3319,.o 83⟩,⟨3361,.o 41⟩,⟨3391,.o 53⟩,⟨3559,.o 89⟩])
def fi:List (ewC (fRule row)):=[⟨8,0,0x20101e4100202a00b0302940a0301ea04022a090302e80a013603020dd3,by decide +kernel⟩]
def cp0:List (ewC (cRule row)):=[⟨12,0,0x1702062c2c3c0a0a18018d018d1242420c01dc01dc064f4f1e01db01db0c4040064e4e1e150208a0080512c9,by decide +kernel⟩,⟨12,3637,0x1990199180b0b0601ec01ec4e05050c0195019518019401941248482408081e2f2f5a01e101e1062e2e54018f018f06,by decide +kernel⟩]
def cp1:List (ewC (cRule row)):=[⟨12,4051,0x1f801f81e5c5c3601f501f50c01f401f412019e019e0c04040c2a2a2a01f101f14232320c08080604042401ee01ee06,by decide +kernel⟩,⟨12,4357,0x50512028302831201a401a424616106028102812a1919060707185050060303241d1d0601fb01fb4e01a101a106,by decide +kernel⟩]
def cp2:List (ewC (cRule row)):=[⟨12,4639,0x5051e070706696912028a028a185656066767481f1f1205051854544201a801a8421c1c0601a601a60c,by decide +kernel⟩,⟨2,4987,0x28d028d12202024,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=cp0++cp1++cp2
def heads : List Nat := [1681, 1699, 1723, 1747, 1753, 1783, 1789, 1801, 1831, 1867, 1873, 1879, 1933, 1951, 1993, 2011, 2017, 2083, 2137, 2143, 2161, 2179, 2203, 2251, 2269, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2539, 2557, 2593, 2647, 2671, 2689, 2707, 2713, 2719, 2731, 2767, 2791, 2797, 2803, 2809, 2857, 2887, 2917, 2971, 3001, 3019, 3049, 3061, 3109, 3169, 3181, 3187, 3217, 3229, 3253, 3259, 3271, 3307, 3313, 3319, 3361, 3391, 3433, 3463, 3469, 3481, 3511, 3517, 3529, 3547, 3559, 3571, 3631, 3637, 3643, 3727, 3733, 3823, 3853, 3889, 3907, 3931, 3943, 4021, 4027, 4051, 4057, 4093, 4099, 4111, 4177, 4219, 4231, 4243, 4261, 4273, 4327, 4357, 4363, 4441, 4447, 4483, 4489, 4513, 4519, 4561, 4567, 4603, 4621, 4639, 4651, 4657, 4723, 4789, 4813, 4831, 4903, 4909, 4933, 4951, 4957, 4987, 5023, 5041]
def tile:Nat→Bool:=zap (zav 65575 65536 [3,5,7,11,13,31,43,61]) 1681 5059 heads

theorem he:zai row fi ca=heads:=by decide +kernel
theorem ea {f:zc8→Bool} {l:List zc8} (n:Nat)
    (a:(l.take n).all f=true) (d:(l.drop n).all f=true) : l.all f=true:=by
  rw [← List.take_append_drop n l,List.all_append,a,d]
  rfl
theorem ex0:((row.extras).take 11).all (zcf row.a row.b row.old)=true:=by decide +kernel
theorem ex1:((row.extras.drop 11).take 1).all (zcf row.a row.b row.old)=true:=by decide +kernel
theorem ex2:((row.extras.drop 12).take 37).all (zcf row.a row.b row.old)=true:=by decide +kernel
theorem ex3:((row.extras.drop 49).take 1).all (zcf row.a row.b row.old)=true:=by decide +kernel
theorem ex4:(row.extras.drop 50).all (zcf row.a row.b row.old)=true:=by decide +kernel
theorem rowOK:zja row:=by
  refine ⟨?_,?_,?_,?_, (ea 11 ex0 (ea 1 ex1 (ea 37 ex2 (ea 1 ex3 ex4))))⟩ <;> decide +kernel
theorem t0:ewT tile 0 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 8 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t2:ewT tile 16 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t3:ewT tile 24 2:=by decide +kernel
theorem t4:ewT tile 26 1:=by decide +kernel
set_option maxRecDepth 4096 in
theorem scan:ewS row fi ca:=by
  unfold ewS
  rw [he]
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 t1) (ewJ t2 (ewJ t3 t4)))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca rowOK scan xs
end EW.Q225
namespace EW.Q226
def row:=e2 369 5905 0 16 [⟨5,2⟩] 13 5 17 29 7 7 0x6b412650651ca5a3711723cac75531a406257a591719c3c2f2924dac8a65788ec5c5667 27 0 90 0 [⟨2857,.o 5⟩,⟨3967,.o 5⟩,⟨4999,.o 5⟩,⟨5119,.o 5⟩]
def fi:List (ewC (fRule row)):=[⟨12,0,(jx 0x22ac718d018d708b338b219f3d003601a4ffac01a1ff8b19ac3b9201b813a9ff),by decide +kernel⟩,⟨12,2767,(jx 0x208696ff3aec01b7ff8d0c921eec77003601b0ff004203bb368473bdacff84409f),by decide +kernel⟩,⟨3,3259,0xd0004d2120001f011003c,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[⟨12,0,(jx 0x40844e00480b9208ec01d8ffbd83ffac4a8b01d6ffac01d2ff927e84098d3d9fe1ff),by decide +kernel⟩,⟨12,3469,(jx 0x2f005a01e1ff842ebde0ff9f090036018fff8d2c0054018dff8b428d01dcff844f9201dbff8d),by decide +kernel⟩,⟨12,3823,(jx 0x19eff8d048d2abb01f1ff0042328d08bb01eeffbd99ff9201ecff005a0195ff9f0194ff8b480042),by decide +kernel⟩,⟨12,4243,(jx 0x6184fcbb19840d9f50bb1dbdfbff004e01a1ffbdf8ff925c003601f5ff8d01f4ff8b),by decide +kernel⟩,⟨12,4567,(jx 0xe84698b028aff9f56846700481fbb54004201a8ff004801a6ff8d058b0283ff8b01a4ffac),by decide +kernel⟩,⟨12,4957,0x29b029b123535060299029901b4029302930601b801b8125a5a60029102910601b101b1060290029018028f028f24028d028d12200042,by decide +kernel⟩,⟨12,5437,0x43432a02a202a20c60601e38380c42424202a002a00c5e5e2a7272180909181c001e18000601bc01bc06,by decide +kernel⟩,⟨6,5743,0x63631e10100c0a0a2425250c02021e040006,by decide +kernel⟩]
def heads:List Nat:=packedGaps 134 2473 0x210c41288a1388a2588e421421187c1189a1084861904508c8160c8b5844319827090e1684a910c42390e20982549044198af084890858218825104a729c21308262844a408a84a827084243082118c8930cc5
def tile:Nat→Bool:=zap (zav 1639063 1638400 [3,7,11,13,19,31,37,1429]) 2472 5905 heads
theorem t0:ewT tile 0 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 8 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t2:ewT tile 16 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t3:ewT tile 24 2:=by decide +kernel
theorem t4:ewT tile 26 1:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  have eq:zai row fi ca=heads:=by decide +kernel
  rw [eq]
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 t1) (ewJ t2 (ewJ t3 t4)))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q226
namespace EW.Q227
def row:=e2 351 9212 0 21 [⟨5,1⟩,⟨17,1⟩] 167 5 17 23 3 6 0x108fc8c063ef1880c7ae90e9e308f2523c2923b6702ead018d6c611cda470d6091ce500c5be301ca904aaf06a27018e906ee705a29048233b280ed180c48a9019e50187cd610e9436facada4375a523018594663a301851ce41fd20d9561b1ca769018345a0303f8c4279c75219ec621256200c09e50ceab06b250ffa373fa650cd2d3ef6f1fa63102eab3dfe30fbe303d2f038a301fe5701c233ccab1e96303c6d10ed605fce039ce3bb4a0325e055ca75e563b556756ce0bd5e73f4603b4e73c52030ce1d5de56529198e5359c5719aac0709c0b9ac3837923536d6b018633b2814b7815d39a8c6bc9436dac13b942b58c36aacaca69fc727a306c6902ce32f29a43499f7382cb7846a71d18ce53854d1a854738ccd48cc7188e8cc798c0e38cc769cf466385a415ac0638cc38a4c328c6288c440c8272ff652feab17e672fba32948be7197cb585ef1981e558bc97816d284cb28e9c06494bc652b02eaf08173bcb319423cac12d8c1208c1708dcaf3942368c075b42b98c0fd9cad20525603b462b446557ce093c6b36e 8 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨8,0,0x10002b801000398010001f001000184010007fc010006c8010003a401002d93,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 178290827 178257920 [3,7,11,13,19,31,37,1087]) 5418 9212 heads
theorem t0:ewT tile 0 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 12 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t2:ewT tile 24 3:=by decide +kernel
theorem t3:ewT tile 27 3:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 t1) (ewJ t2 t3))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q227
namespace EW.Q228
def row:=e2 366 6890 0 19 [⟨5,1⟩,⟨83,1⟩] 178 5 83 23 3 6 0x6bc9436dac13b942b58c36aac067ab2da7f1c9e8c1b1a40b38c063af2da43499f7382cb7846a71d18ce53854d1a854738ccd48cc7188e8cc798c0e38cc769cf466385a400c956b818e330e2930ca318a231018648c8272ff652feab17e672fba32948be7197cb585ef1981e558bc9788942659474e0324a5e3018ea5705d4a22b08173bcb319423cac12d8c1208c1708dcaf3942368c075b42b98c0fd9cad20525603b462b446557ce093c6554c7a525128f2314b67089250f09fe8c4fe8c9fba49f59c627b2702bab03c632b3ab8186309d6726c6907d6309caf115815738ea41ef8c322b1895d1a9a8c446252ca3a7248e711fed08f6323d2f01e233d483c17814b1916d1d88c3191435845d1990d9290d338865288074ce05fd241a52030de0904a523307f68c3faac7ed8ec748963eba43e89c1a2b4bd4ae0f78cc7562231d96303d231d8a92b180c7381675874f1888c0f19c0a58ca4620364a1bdce0b84a377c60ddd63734a0b6c60dc5622f355948c467c8c33d8c07fac1ac940b18c66db4664ac32e8caca09f46a09dde76317f653d581571885e7198b731a8b5519732c 7 0 1 0 ([])
def fi:List (ewC (fRule row)):=[⟨7,0,0x110008b8110078110006c8110001c011007811000490110019f7,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[⟨1,0,0xb0b35e9,by decide +kernel⟩]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 217655867 217579520 [3,7,11,13,19,31,37,1327]) 2850 6890 heads
theorem t0:ewT tile 0 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 12 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t2:ewT tile 24 3:=by decide +kernel
theorem t3:ewT tile 27 3:=by decide +kernel
theorem t4:ewT tile 30 2:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 t1) (ewJ t2 (ewJ t3 t4)))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q228
namespace EW.Q229
def row:=e2 362 7735 0 23 [⟨5,2⟩] 24 5 17 29 3 7 0x1e368069c5d776d298aca59291fcd46364f2b2cd1cbcb3715a406245d3492b2bd0c5d7f01ad4995947291d8dc45d2f2b3d54ce901891be9645ce71f0bca5336b4a995b766 47 0 133 0 ([⟨3847,.o 5⟩,⟨3967,.o 5⟩,⟨4159,.o 5⟩,⟨4999,.o 5⟩,⟨5119,.o 5⟩,⟨6199,.o 5⟩,⟨7039,.o 5⟩])
def fi:List (ewC (fRule row)):=[⟨12,0,(jx 0x11849a847f8419924a8d20bdbfffac01bcff927b84088d3c003c3a9fa5ff),by decide +kernel⟩,⟨12,3319,(jx 0x1c8407ec128d0187ff8b418dba844f9201c4ff8d3f844e00480a9207bb),by decide +kernel⟩,⟨12,3613,(jx 0x4700422e0036049201bdc9ff842dbdc8ff9f08840e8b21920188ff8d2b8b),by decide +kernel⟩,⟨11,3889,0x16007217000386030001c601004e030002881800481c0001d803000c2900122500300d000288,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[⟨12,0,0x5c003601f5000c01f40012019e004201f1004232000c08002a01ee00060199001e01ec005a019500180194001ec3,by decide +kernel⟩,⟨12,4327,(jx 0xb8d01a6ff8d058b0283ff8b01a4ffac6184fcec0d9f50ec01fbff004e01a1ffbdf8ff92),by decide +kernel⟩,⟨12,4663,(jx 0x28dff8b20922cac0e84698b028aff9f56846700481fbb54003c09bda8ff003c),by decide +kernel⟩,⟨12,5041,(jx 0x1bcff849c8b3584aa00540800600293ffbdb8ff8b5a00600291ffbdb1ff840290ff9f8eac),by decide +kernel⟩,⟨12,5443,(jx 0x43bb02a2ff8d60923884328442004202a0ff8d5ebb7284318b099f1cac),by decide +kernel⟩,⟨12,5743,(jx 0x89f01caff8402afff927900362d9201c6ff00366392108d0aac258d02920484),by decide +kernel⟩,⟨12,6067,0x2bb02bb120d0d0602ba02ba5a0f000602b702b71802b602b60601cf01cf3c7c001202b4000c02b3001e01cb001202b00006,by decide +kernel⟩,⟨12,6361,0x2c002c0123e3e2a0400060b0b1801d701d7126d6d3c6c6c1201d301d31801d101d13005000602bc02bc06290006,by decide +kernel⟩,⟨12,6637,0x2000120b0b0601da01da0c018801881e3b3b0c717106018601862a02c302c3480d0d064b4b1822001202c202c218,by decide +kernel⟩,⟨12,6907,0xe0e12019001906c01de01de1e02ca02ca2414001224241e04004802c802c83c02c602c61e0e0e060c0c0c1d002a,by decide +kernel⟩,⟨12,7369,0xc0c1e26261216001201e501e50c10102a1f1f0c02cf02cf1e01e301e31e02ce02ce1245452a02cd02cd1802cc02cc18,by decide +kernel⟩,⟨1,7669,0x1e701e736,by decide +kernel⟩]
def heads:List Nat:=packedGaps 211 3109 0x261146311c4528ce119067124a128cac19ca111c6111441289812044419c2308d432202108c2621424088c2188a309025494e210c41288a1388a10ac4130464284230ba01189a10848318c8109423204e5190290a82110c6609c24385a12a44310864184e20982549044198244942109023284230a043104a2094e538421288262844a
def tile:Nat→Bool:=zap (zav 209782859 209715200 [3,7,11,13,19,31,37,1279]) 3100 7735 heads
theorem t0:ewT tile 0 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 8 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t2:ewT tile 16 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t3:ewT tile 24 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t4:ewT tile 32 2:=by decide +kernel
theorem t5:ewT tile 34 2:=by decide +kernel
theorem t6:ewT tile 36 1:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  have eq:zai row fi ca=heads:=by decide +kernel
  rw [eq]
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 (ewJ t1 t2)) (ewJ (ewJ t3 t4) (ewJ t5 t6)))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q229
namespace EW.Q230
def row:=e2 361 8407 0 16 [⟨5,5⟩] 27 5 17 23 3 8 0x238ece359b62e94a9c6d29d753694c2b28b2291fc6a31b13c565991c5e599c43ab5a251248acaf21afaad48ca1d6c8e291d8ce2968ac3a7b94c3a75a246fa2c9ca1d1f85e294ccd695195b766 48 0 146 0 ([⟨3847,.o 5⟩,⟨3967,.o 5⟩,⟨4159,.o 5⟩,⟨4999,.o 5⟩,⟨5119,.o 5⟩,⟨6199,.o 5⟩,⟨7039,.o 5⟩,⟨8059,.o 5⟩,⟨8191,.o 5⟩])
def fi:List (ewC (fRule row)):=[⟨12,0,(jx 0x418dba844f9201c4ff8d3f844e00480a9207bb11849a847f84190019e5ff),by decide +kernel⟩,⟨12,3529,(jx 0x1c9ff842dbdc8ff9f08840e8b21920188ff8d2b8b1c8407ec128d0187ff8b),by decide +kernel⟩,⟨12,3733,(jx 0x999f0dbb31003601d2ffbd92ff9201d1ff005a018eff9f018dff8b4700422e003604920184),by decide +kernel⟩,⟨12,4177,(jx 0x138dceff1696f8ff0386c6ff01921eec038690ff0400781800481c86d8ff038d298b259f),by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[⟨12,0,(jx 0x6184fcec0d9f50ec01fbff004e01a1ffbdf8ff925c003601f5ff8d01f4ff8b019eff8690ff08002083ff),by decide +kernel⟩,⟨12,4567,(jx 0xe84698b028aff9f568467007254003c09bda8ff003c0b8d01a6ff920283ff8b01a4ffac),by decide +kernel⟩,⟨12,4957,(jx 0xaa00540800600293ffbdb8ff8b5a00600291ffbdb1ff840290ff9f8eac028dff8b20922cac),by decide +kernel⟩,⟨12,5413,(jx 0x328442004202a0ff8d5ebb7284318b099f1c9218bdbcff849c8b3584),by decide +kernel⟩,⟨12,5653,(jx 0x2d9201c6ff00366392108d0aac258d0292048443bb02a2ff8d60923884),by decide +kernel⟩,⟨12,5953,(jx 0xa89f02b6ffbdcfff003c7c8b02b4ff8d02b3ff9201cbff8b02b0ff84089f01caff8402afff92790036),by decide +kernel⟩,⟨12,6241,(jx 0x1d7ff8b6d003c6c8b999f01d1ffec058402bcff84298402bbff8b0d8402baff005a0f84),by decide +kernel⟩,⟨12,6547,0x3b000c717106018601862a02c302c3480d00064b001822001202c202c21802c002c0123e002a0400060b0018,by decide +kernel⟩,⟨12,6841,0x2ca02ca3624001e04004802c802c83c02c602c61e0e0e060c0c0c00002a2000120b0b0601da01da0c018801881e,by decide +kernel⟩,⟨12,7213,0x1e501e50c10102a00000c02cf02cf1e01e301e31e02ce02ce1245452a02cd02cd1802cc02cc180e0e12019001906c01de01de1e,by decide +kernel⟩,⟨12,7603,0x1eb01eb3025251e02d702d70601960196302828061a007214000602d302d31e01e701e7360c0c1e262612160012,by decide +kernel⟩,⟨12,8011,0x2dc02dc06019c019c120505180183018306019b019b2a02db02db0c018101811e4a4a0c019a019a4202d902d90c7f7f2402d802d82a,by decide +kernel⟩,⟨2,8317,0x18501852402dd02dd24,by decide +kernel⟩]
def heads:List Nat:=packedGaps 230 3301 0x221823204a210c42588a13a0a109c33094261146311c4528ce119067124a128cac19ca111c6111441289812044419c2308d432202108c2621424088c2188a309025494e210c41288a1388a10ac4130464284230ba01189a10848318c8109423204e5190290a82110c6609c24385a12a44310864184e20982549044198244942109023284230a043104a2094e538421
def tile:Nat→Bool:=zap (zav 204862229 204800000 [3,7,11,13,19,31,37,1249]) 3292 8407 heads
theorem t0:ewT tile 0 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 8 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t2:ewT tile 16 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t3:ewT tile 24 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t4:ewT tile 32 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem scan:ewS row fi ca:=by
  unfold ewS
  have eq:zai row fi ca=heads:=by decide +kernel
  rw [eq]
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 t1) (ewJ t2 (ewJ t3 t4)))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q230
namespace EW.Q231
def row:=e2 350 11450 0 16 [⟨5,2⟩,⟨107,1⟩] 233 5 107 17 3 7 0x5ab46a0b8f1999ca2c9b39c4a53540ec46611d2c0a65e03fd48065ca2bcd28077d6018b18aed562006b520ae51985c643295cab9ce04a358230c62f1d7caadd22aab181695e53385615e1d399d201a748ac64918539d214e1382295e0aa96853256593b7c122c628eb1e8f4928bb48a2bca038d1880f4c6400715e27ed79fce03cd593ca651a807ec6e26fb48071ce01bf484eb4626d75813a4a1d541f5ca26ad18077d2138f19250cb07d1580f9c6019d2897f5202f568977ca01c1184bade25c11f8a474733b1964d5307ad184abc67f18132de1125201e968074c6249f689235e172847e4623ef1888f5d2078f1812e4a11e148476ce01b5688e6c604b368470d631845d722df19952029548c0391391d203b7380b45210eca6d188a1524f2887cd62f171c74a06df58ada10dd68a4621a51992474721873842fca200e95606c7291ced320d16882fc6088f3875206bb18222561728823ca06b5580e64a07fd1b87f4ca06a9687eede0fd318806d561eff181f7c670071467f2b98461ea5583e2c6605ca3b5806fce67383bb4a4978065ca1db9583b5561d9b380bd5e1cfd18c1cf1490ce079778ac9592919c3a4d61c9718d55613806cd6171c86f246a1bab590c63b28062de019d38d460db9281b6d602b72816ac606d5593cacb1abf1c8f4603a348069c6472f2c6a0d219f7380b2de1718d4e1d183394e058d1a8161ce0ccd48331c621d1863cc601c71863b4e3d186385a174924ad7471862c5218a51832446243172c1a04e17fb285fd560bf3385f74629482f9c617cb5817bc6601e5582f246f32e 8 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨8,0,0x2c00089a1600068c160003d4160007c016000184160007fc160006c8160030b7,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 175338449 175308800 [3,7,11,13,19,31,37,1069]) 5913 11450 heads
theorem t0:ewT tile 0 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 12 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t2:ewT tile 24 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t3:ewT tile 36 3:=by decide +kernel
theorem t4:ewT tile 39 3:=by decide +kernel
theorem t5:ewT tile 42 2:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 (ewJ t1 t2)) (ewJ t3 (ewJ t4 t5)))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q231
namespace EW
def zkC:Array zam:=#[
  ⟨Q222.row,Q222.coverage⟩,
  ⟨Q223.row,Q223.coverage⟩,
  ⟨Q224.row,Q224.coverage⟩,
  ⟨Q225.row,Q225.coverage⟩,
  ⟨Q226.row,Q226.coverage⟩,
  ⟨Q227.row,Q227.coverage⟩,
  ⟨Q228.row,Q228.coverage⟩,
  ⟨Q229.row,Q229.coverage⟩,
  ⟨Q230.row,Q230.coverage⟩,
  ⟨Q231.row,Q231.coverage⟩
]
end EW
namespace EW.Q232
def row:=e2 345 15626 0 16 [⟨5,1⟩,⟨499,1⟩] 226 5 499 17 3 7 0x47283e7c6028d1d3c0f9d203851b9fcf5f1e972807046e3c8728f204a02b33877e4a02ff2964acf018b28ef5c653175cef14626b471c77546205f538ee24623af1280eed50ed738eb4d60ed16994e0bd5783b14e0bcf393cbd302d118e7cde05e3291d639c919fc74631cd7580ebc693981580b2c601fb1d1dac7101b558838b318a520e89382e7de01d315951cf1bfd7807046a04a348079462029b1981bc768377de3d173dc4621ba358dadca36b1393d202db1c81b7c622b582b746492f2c1b64e01a7291cec74735b9282b5da0391146b3d6048b18368d23519807a475b02a5176cbd234b5390ce34a378745df6d3d1c67ed26b38d560595699c604d7196472018318ce4d6471719c2a54619b348eca0cd51d82a25a329b28ca54a0a831a827f4618f718c7ada31d9380e346e59473c13dce319d2827ada3185186304630ff4812e4617194c3546029b38c324a30c32924d0c8d2813ac6028d175c321de3087282735a04ad28bfa56472b18c5f8462fbf1a80a1c5d32f954807c4617c3180f3c6e49292c5c6018b2b5c0a3da05e7180f24e0bcb5984f47178d180a045c7702ef480a94e2ddb48b73c6a019d48416d11a8060d205cf18b3d563d2f3c0794616ad1a82e3c666728b26ce71294d503b1198474b0299780ff52019728af34a01df58062c62bb558068c901ad482b946601ef171d0ca572ae738128d608c318bc75f2ab748aaac605a5794ce15857874e6748069d22b1924614e7485384e08a5782aa5a14c95964edf048b18a3ac7a3d24a2ed228af280e346203d318065d101c5789fb5e7f380f3564f29946a01fb1b89bed201c73806fd213ad189b5d604e92874aea2d 5 0 1 0 ([])
def fi:List (ewC (fRule row)):=[⟨5,0,0x580012f2580001ae580007c058000ba05800519f,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[⟨1,0,0x65577a89,by decide +kernel⟩]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 163528937 163512320 [3,7,11,13,19,31,37,997]) 9841 15626 heads
theorem t0:ewT tile 0 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 12 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t2:ewT tile 24 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t3:ewT tile 36 3:=by decide +kernel
theorem t4:ewT tile 39 3:=by decide +kernel
theorem t5:ewT tile 42 3:=by decide +kernel
theorem t6:ewT tile 45 1:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 (ewJ t1 t2)) (ewJ (ewJ t3 t4) (ewJ t5 t6)))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q232
namespace EW.Q233
def row:=e2 346 15626 0 16 [⟨5,2⟩,⟨101,1⟩] 269 5 101 17 3 7 0x11ca0f9f1874e03e7480e146e3d787a5ca01c11b8f21ca3c81280acce1df9280bfca592b3c062ca3bd7194c5d73bc51891c61dd518817d4e3b89188ebc4a503b5ce3ad3583b44660bd5783b14e0bcf393cbd302d118e7cde05e3291d639c91874621cd758683981580b2c61d187001b558838b318a520e89382e7de111ce1bfd7807046a04a348079462029b1981bc768377de3d173dc4621ba358dadca36b1393d202db1c81b7c622b582b746492f2c1b64e2918ec74735b9282b5da106b3d6048b18368d23519875a1768bd234b5390ce34a378745df3d1867ed26b38d560595699c604d7196472018318ce4d6471719c2a54619b348ec603f3183354760a8968ca6ca3295282a0c6a09fd1863dc631eb68c764e038d1b9651cf04f738c674a09eb68c614618c118c3fd204b9185c6530d5180a6ce30c928c30ca49343234a04eb185d60c8778c21ca09cd6812b4a2fe9591cac6317e118befc6a1748be55201f1185f0c603cf1b924a4b1718ad6028f68179c603c9382f2d6613d1c5e346171d80bbd202a538b76d22dcf1a806752105b446a018348173c62cf558f4bcf01e5185ab46a0b8f1999ca2c9b39c4a53540ec46611d2c0a65e03fd48065ca2bcd28077d6018b18aed562006b520ae51985c643295cab9ce04a358230c62f1d7caadd22aab181695e53385615e1d399d201a748ac64918539d214e1382295e0aa96853256593b7c122c628eb1e8f4928bb48a2bca038d1880f4c64007147a7f380f3564f1c807ec6e26fb48071ce01bf484eb4626d75813a4a1d541f5ca26ad18077d2138f19250cb07d1580f9c6019d2897f5202f568977ca01c1184bade25c11f8a474733b1964d5307ad184abc67f18132de1125201e968074c6249f689235e172847e4623ef1888f5d2078f1812e4a11e148476ce01b5688e6c604b368470d631845d722df580a552300e44a67b6 10 0 1 0 ([])
def fi:List (ewC (fRule row)):=[⟨10,0,0x140003bc140010e4140007c014000ba0140001c602ad0066140003e0140003d414000288140045b7,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[⟨1,0,0x65157a89,by decide +kernel⟩]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 165497189 165478400 [3,7,11,13,19,31,37,1009]) 8808 15626 heads
theorem t0:ewT tile 0 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 12 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t2:ewT tile 24 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t3:ewT tile 36 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t4:ewT tile 48 3:=by decide +kernel
theorem t5:ewT tile 51 3:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 (ewJ t1 t2)) (ewJ t3 (ewJ t4 t5)))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q233
namespace EW.Q234
def row:=e2 349 13569 0 17 [⟨5,1⟩,⟨263,1⟩] 290 5 263 17 3 7 0x3519807a475b1768bd234b5390ce34a378745df6d3d1c67ed26b38d560595699c604d7196472018318ce4d6471719c2a54619b348ec603f3183354760a8968ca6ca3295282a0c6a09fd1863dc631eb68c764e038d1b9651cf04f738c674a09eb68c614618c118c3fd204b9185c6530d5180a6ce30c928c30ca49343234a04eb185d60c8778c21ca09cd6812b4a2fe9591cac6317e118befc6a1748be55201f1185f0c603cf1b924a4b1718062cad7028f68179c603c9382f2d6613d1c5e3460281171dc0bbd202a538b76d22dcf1a806752105b446a018348173c62cf558f4bcf01e5185ab46a0b8f1999ca2c9b39c4a53540ec46611d2c0a65e03fd48065ca2bcd28077d6018b18aed5601a32406b520ae519807bc5c743295cab9ce04a358230c62f1d7caadd22aab181695e53385615e1d399d201a748ac64918539d214e1382295e0aa96853256593b7c122c628eb1e8f4928bb48a2bca038d1880f4c60197440715e27ed79fce03cd593ca651a807ec6e26fb48071ce01bf484eb4626d75813a4a1d541f5ca26ad18077d2138f19250cb07d1580f9c6019d2897f5202f568977ca01c1184bade25c11f8a474733b1964d5307ad184abc67f18132de1125201e968074c6249f689235e172847e4623ef1888f5d2078f1812e4a11e148476ce01b5688e6c604b368470d631845d722df19952029548c0391391d203b7380b452028114eca6d188a1524f2887cd62f171c065474b06df58ada10dd68a4621a51992474721873842fca200e95606c7291ced320d16882fc6088f3875206bb182225601b3172c823ca06b5580e64a07fd1b87f4ca06a9687eede0fd318806d561eff181f7c601e974071467f2b98461ea5583e2c601e364069c5cb3b5806fce67383bb4a4978065ca1db9583b5561d9b380bd5e1cfd19b4d1cf1490ce079778ac9592919c3a4d61c9718d55613806cd6171c86f246a1bab590c63b28062de019d38d460db9281b6d602b72816ac606d5593cacb1abf1c8f4603a348069c6472f2c6a0d219f7380b2de1718d4e711d1c339473aae 8 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨8,0,0x320007c032000ba03200068c320003d4320007c032000184320007fc320036ff,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 172386071 172359680 [3,7,11,13,19,31,37,1051]) 6532 13569 heads
theorem t0:ewT tile 0 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 12 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t2:ewT tile 24 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t3:ewT tile 36 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t4:ewT tile 48 3:=by decide +kernel
theorem t5:ewT tile 51 3:=by decide +kernel
theorem t6:ewT tile 54 1:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 (ewJ t1 t2)) (ewJ (ewJ t3 t4) (ewJ t5 t6)))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q234
namespace EW.Q235
def row:=e2 355 12770 0 16 [⟨5,2⟩,⟨113,1⟩] 347 5 113 17 3 7 0x63dc631eb68c764e038d1b9651cf04f738c674a09eb68c614618c118c3fd204b9185c6530d5180a6ce30c928c30ca49343234a04eb185d60c8778c21ca09cd6812b4a2fe9591cac6317e118befc6a1748be55201f1185f0c603cf1b924a4b1718ad6028f68179c603c9382f2d6613d1c5e346171d80bbd202a538b76d22dcf1a806752105b446a018348173c62cf558f4bcf01e5185ab46a0b8f1999ca2c9b594d503b1198474b0299780ff52019728af34a01df58062c62bb558801ad482b946617190ca572ae738128d608c318bc75f2ab748aaac605a5794ce15857874e6748069d22b1924614e7485384e08a5782aa5a14c95964edf048b18a3ac7a3d24a2ed228af280e346203d319001c5789fb5e7f380f3564f29946a01fb1b89bed201c73806fd213ad189b5d604e92875507d7289ab4601df484e3c649432c1f45603e7180674a25fd480bd5a25df280704612eb7897047e291d1ccec659354c1eb4612af19fc604cb784494807a5a01d318927da248d785ca11f9188fbc6223d7481e3c604b9284785211db3806d5a239b1812cda11c358c61175c8b7c665480a552300e44e47480edce02d14843b29b462285493ca21f358bc5c71d281b7d62b684375a2918869466491d1c861ce10bf28803a5581b1ca473b4c8345a20bf18223ce1d481aec60889585ca208f281ad560399281ff46e1fd3281aa5a1fbb783f4c6201b5587bfc607df19c01c519fcae61187a9560f8b1981728ed601bf399ce0eed2925e01972876e560ed558766ce02f57873f466d3473c5243381e5de2b2564a4670e9358725c6355584e01b3585c721bc91a86ead64318eca018b780674e351836e4a06db580adca05ab181b5564f2b2c6afc723d180e8d201a7191cbcb1a834867dce02cb785c635387460ce53816346a058738333520cc718874618f318071c618ed38f4618e1685d2492b5d1c618b148629460c911890c5cb0681385feca17f5582fcce17dd18a520be7185f2d605ef198079560bc978804cb299474f4928bc647295c06d4a505c602e7785a8ca04b9580a6c60281180b846e15e72812b466b6816cc601fb38ad2018959b460ad118567ce028f18564c7a2928852e460a9b381224a171e84ff4609fd184fdd213eb385ce13d9380675601e318ac757431813ace13a3480fac604e57940197394c75303df185c662b1826746a35184098b2874e12873823fc63fee 11 0 1 0 ([])
def fi:List (ewC (fRule row)):=[⟨11,0,0x1800049c180007841800068c180003d4180007c018000184180007fc180006c8180008b818007818002787,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[⟨1,0,0x1b101b163e1,by decide +kernel⟩]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 185179709 185139200 [3,7,11,13,19,31,37,1129]) 4571 12770 heads
theorem t0:ewT tile 0 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 12 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t2:ewT tile 24 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t3:ewT tile 36 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t4:ewT tile 48 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t5:ewT tile 60 3:=by decide +kernel
theorem t6:ewT tile 63 2:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 (ewJ t1 t2)) (ewJ (ewJ t3 t4) (ewJ t5 t6)))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q235
namespace EW.Q236
def row:=e2 347 15626 0 16 [⟨5,1⟩,⟨47,1⟩] 308 5 47 17 3 7 0xf9f1874e03e7480e146e3d787a5ca01c11b8f21ca3c81280acce1df9280bfca2b58ef5c61758ef1462471877546205f538ee24623af12940ed738eb4d60ed16994e0bd5783b14e0bcf393d639f378178ca4758e72461d188735d61a0e605a1d187001b558838b3583a24e0b9f78447386ff5e01c11a8128d201e51880a6c6606f1da0ddf785ce711886e8d636b728dac5e02db1c81b7c622b582b74649281b64e291874635b9282b5da106b3d6048b18368d23519875a171a8d2d4e4338d28de1d177cf4619fb49ace35581655a67296472018318ce4d6171982a54619b3580fcc60cd51d82a25a329b28ca54a0a831a827f4618f718c7ada31d9380e346e473813dce319d2827ada3185186304630ff585c6530d548c324a30c328c0c8d2813ac61758321de3087282734622fe958ac6217e118befc6a1748be55201f1185f0c603cf1b8a4a1718ac6e05e7180f24e0bcb58f46178d185c7602ef480a94e2ddb48b73c6a019d585b447a05cf18b3d563d380794616ad1a82e3c6e2c9b39c4a500ec461d280a646e019728af34a01df58062c62bb558801ad482b94661718a562ae738128d608c31875e2ab748aaac605a5794ce15857874e6748069d22b1924614e7485384e08a5782aa5a14c958ede048b18a3ac7a20a2ed228af280e3466400715e27ed79fc624f29946a01fb1b89bed201c73806fd213ad189b5d604e92875507d7289ab56138f190ca07d1580f9c6019d2897f5202f568977ca01c1184bade25c11f8a474733b18d5207ad184abc67f18132c62494807a5e249f689235e172847e4623ef1888f5d2078f1812e4a11e148476ce01b5688e6c604b368470d6305d622df580a552611d203b7380b45210eca6d188a15a21f3585c61d281b7d62b684375a29188694661d18861ce10bf28803a5581b1ca3b488345a20bf18223de06bb685ca208f281ad560399281ff46e1fd3281aa5a1fbb783f4c761eff181f7c670071467f2b98461ea5583e2c6605ca3b5806fce67383bb4a4978065ca1db9583b5561d9b380bd5e1cfd18c1cf1781e5c7abbe 8 0 1 0 ([])
def fi:List (ewC (fRule row)):=[⟨8,0,0x90014a0090007c009000ba00900068c09000acc0900480900018409003efb,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[⟨1,0,0x65657a89,by decide +kernel⟩]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 15403063 15400960 [3,7,11,13,19,31,37,1033]) 7324 15626 heads
theorem t0:ewT tile 0 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 12 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t2:ewT tile 24 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t3:ewT tile 36 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t4:ewT tile 48 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t5:ewT tile 60 3:=by decide +kernel
theorem t6:ewT tile 63 2:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ t0 (ewJ t1 t2)) (ewJ (ewJ t3 t4) (ewJ t5 t6)))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q236
namespace EW.Q237
def row:=e2 348 15626 0 19 [⟨5,2⟩] 62 5 17 23 3 8 0x186874ab3f8f4ff2c8adb298ea6b2397601dda5c4f179667f0e8ee01d7944fb0e8e6b4a9a631948ed98f5ad248bd7538a471d8746700e44b274875b00c94bd0eba6d1ea7e4718f4b2472dca424b401869da471595e018396a49149e8b15966611e960180bda3d179f65368c21d3cd463f3bc5218a47b1787462f2c8ecbb1e94c9718c83a3b12486bb8a43a3b9646a3558060e7184fd00c047e178a950e9ee490e8fe471d9c6b36c5d29538da53aea6d298565164523f8d47a33e 200 0 61 0 ([⟨7039,.o 5⟩,⟨8191,.o 5⟩,⟨8311,.o 5⟩,⟨11839,.o 5⟩,⟨12799,.o 5⟩])
def fi:List (ewC (fRule row)):=[⟨12,0,(jx 0x291ff8b44bb0290ff9f8e9f0d8ba6006cb092028dffac138b2392030048028bff003791ff),by decide +kernel⟩,⟨12,7477,(jx 0x18fffec278419007213840296ff9201ceff0054258b158b01cdff00361e8d0292ff9201cbff92),by decide +kernel⟩,⟨12,7927,(jx 0x7fbd94ffbb029aff8d7e924a8d0193ff0042aa8d7cac0298ffbb01d0ffec24920297ff84),by decide +kernel⟩,⟨12,8269,(jx 0x29fffec0185ff9208ac01d7ffbb02b83c029dff8b01d4ff8d018d4c920181ffac029cffac9cec),by decide +kernel⟩,⟨12,8677,(jx 0x60ac01daff004e02a1ff84149f35bb498b0e9f4fec0b8d178402a0ff9f108d),by decide +kernel⟩,⟨12,9007,(jx 0x2a6ffac02a5ffbb038d01deff8402a4ffec02a3ff9f0188ff84618d01dcff9f01dbff8b24ac02a2ff84),by decide +kernel⟩,⟨12,9277,(jx 0x26bde1ffbb02a7ff86a2ff0b92a2bde0ff84198464bb01840f9f2dac2984),by decide +kernel⟩,⟨12,9649,(jx 0x1e4ff8402abff926abb018eff8d02aaff842a9f01e2ff8b018dff9256841f8d02a9ff003c02a8ff8d),by decide +kernel⟩,⟨12,9907,0x2b0006002af001802ae003c54004802ad002a19001252001e10000c14003c30004202ac001828002a,by decide +kernel⟩,⟨12,10453,(jx 0x70003c01edffbb04bb219f08840fbdecff9f01ebff8b0196ffbbabac01eaff00485c84),by decide +kernel⟩,⟨12,10831,(jx 0x1e8d02b5ff8d2a921c8402b4ffbb229f01abff005a02b3ff8b5e9201e83002b2ff9f02b1ff84),by decide +kernel⟩,⟨12,11173,(jx 0x1f3ff003c1a9f7484a8ec2cbdf2ff003c940036158d02b6ff8b18003c36bb5a9f),by decide +kernel⟩,⟨12,11587,(jx 0x2fbdf5ff007834ac779f01b2ffac01f4ff0054439f388b8f9f02b8ff003c1f9f0184),by decide +kernel⟩,⟨12,12049,0x2bf000c02be001e01b9000c6b002401b8002a02bd000c019d00245f000c02bc004e01f8000602bb005402ba0018,by decide +kernel⟩,⟨12,12433,(jx 0x2c5ffac02c4ff8b4800546c8b02c3ff8d019fffac02c2ffbdfdff8402c1ff9f61003c02c0ff84378b),by decide +kernel⟩,⟨12,12757,0x3f0078080001c00a0002be0a004866004e1a00780b005a01a3003002c6000c01a2003c01a0000602810006,by decide +kernel⟩,⟨8,13879,0x260001961c0006aa24001e010012070001962600542c00303700028e,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[⟨12,0,0xe001203b4005a02c100181700306e002416000c13004e03b1005401b7000602be002401d5007203af0064b5,by decide +kernel⟩,⟨12,13399,0x2c5001e03bc000c03bb00121100600189004e01be00120187001e03b9000c01bd002a02c4002401d90001ae03b50012,by decide +kernel⟩,⟨12,13963,0x77772a03c103c13602cb02cb5a03c003c01e3e007e03bf03bf1e01dd01dd1201c401c44202c902c901d802c702c72401dc003c190030,by decide +kernel⟩,⟨12,14779,0x7a7a1203c503c53003c403c42a01e401e41203c303c31e01e201e22415151201c901c92a01e001e01201c801c82a3f000603c203c22a,by decide +kernel⟩,⟨12,15139,0x1e901e91855551848486c02d202d24e03c903c90c03c803c80c3a3a1202d102d10c47472a03c703c72403c603c63602d002d030,by decide +kernel⟩,⟨1,15607,0xf0f0c,by decide +kernel⟩]
def heads:List Nat:=packedGaps 328 7039 0x82322ce258843108620950140d0228ca619c63204e70a0aa2842c2882419c233b90731c6828864620a110c2111826224ca18ce7090653042c09521209a6108a5084c358c62304240a42310862094e2308a80a8840b06531081085a4191440a88128c2a48862308e4108a1288890946509c8151ce408483398a70b844505671944a590e1288a2090222844a104ef60481084e12182638828204441982628ca121c6438441208a1114c74846211444304e1288431096231d05084e1984a131c63488a519c2320ce24942519583
def tile:Nat→Bool:=zap (zav 13109063 13107200 [3,7,11,13,19,31,37,1039]) 7036 15626 heads
theorem t0:ewT tile 0 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 8 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t2:ewT tile 16 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t3:ewT tile 24 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t4:ewT tile 32 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t5:ewT tile 40 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t6:ewT tile 48 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t7:ewT tile 56 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t8:ewT tile 64 2:=by decide +kernel
theorem t9:ewT tile 66 2:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  have eq:zai row fi ca=heads:=by decide +kernel
  rw [eq]
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ (ewJ t0 t1) (ewJ t2 (ewJ t3 t4))) (ewJ (ewJ t5 t6) (ewJ t7 (ewJ t8 t9))))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q237
namespace EW.Q238
def row:=e2 69 14972 0 15 [⟨5,1⟩] 71 5 17 23 3 8 0x278bcb33f8747700ebca27d874735a54d318ca4738dca1f3cc7a69c43ed19245eba9c5238ec3a3380722593a43ad8064a5e875d368f573587d2b238c7a592396e52125a00c357900c1cb5248a4bf308f4b00c05ed1e8bcfb29b4610e9e6a31f9de290c523d8bc3a317964765d8f4a64b8c641d1d8924318d3a1f4dc521d1dcb2351aac030738c25891c3e37806023f0bc54a874f724875b0f8cc471d9c6b36c5d2311fc3e75b8da53aea6d2b8b2291fc6a3b07c671238bca71a87cf388756b4497a435f55a91943ab8bc3e391c523b19c46a675 93 0 182 0 ([⟨4999,.o 5⟩,⟨5119,.o 5⟩,⟨5503,.o 5⟩,⟨7621,.o 5⟩,⟨8191,.o 5⟩,⟨8599,.o 5⟩,⟨11839,.o 5⟩,⟨12799,.o 5⟩,⟨13183,.o 5⟩,⟨13759,.o 5⟩])
def fi:List (ewC (fRule row)):=[⟨12,0,(jx 0x34bdeeff86b4ff01e9ffbda6ff8b5b006001e8ffbda0ffbde7ff9f01e6ffaca98b1fac040026fbff),by decide +kernel⟩,⟨12,5419,(jx 0x42bb01f1ff8d6192378d41004201f0ff8d5fbb72ec1b9217bda8ff84a78b),by decide +kernel⟩,⟨12,5743,(jx 0x1b6ff8b01f7ff84079f01b5ffbdf6ff9278005401b1ff003664920fec248d01920384),by decide +kernel⟩,⟨12,6091,(jx 0x280ff8428bdffff9f01feff003c0fac01fcff9f01fbffbdbaff8d05ec7a8b01faff8d01f9ff92),by decide +kernel⟩,⟨12,6373,0x10000c0286004e4b001821001202850018028300123d004801c000126e003c6d001201bd001801bb0036,by decide +kernel⟩,⟨12,6793,(jx 0xb092028dffac138b230066028bff003c0289ffac0b8d1c004201c3ff8d0184ffbb71bd82ff92),by decide +kernel⟩,⟨12,7243,(jx 0x1784c8ff27007813004805ec25005a1e00480291ff8b44bb0290ff9f8ebba6bb010042),by decide +kernel⟩,⟨9,8719,0x1c00058e180001b41c000386040004ba19003c140005be190001c603000196240002ca,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[⟨12,0,0x19a004202d9000c7f002402d8002a01eb004e02d7000601960001ae02d3001e01e7007801e5004202cf001e01e3003ad3,by decide +kernel⟩,⟨12,8167,(jx 0x2dfff8b01f2ff9f4c920185ffac02ddffac02dcffbd9cffbbf9bd9bffbb02dbff8d0181ff924a8d),by decide +kernel⟩,⟨12,8461,0x2ec00065f002401fe004e02e7001e3600544f00300c001202e4002402e300300189004201f6002a02e2003c,by decide +kernel⟩,⟨12,9013,(jx 0x63ec109f2ebb02f0ffacd800360282ff8402eeffec02edff9f018fff84608d0280ff9f01ffff0036),by decide +kernel⟩,⟨12,9391,(jx 0x2f8ff920289ff8b0194ff92558bee003c02f4ff8d27840286ffbb02f2ff86a2ff0c920192ff840284ff8d),by decide +kernel⟩,⟨12,9817,0x3840384600383038318038203820184038003805a11114831004202fc001829002a028b000602f9001e68002a0195000c,by decide +kernel⟩,⟨12,10453,0x38a038a18038903890670703c02980298542200180600061010060297029718029602963c01ba01ba2402950295485b5b06,by decide +kernel⟩,⟨12,10861,0x1c201c242039203924e3737421f000c039103910c2b0024038f038f2a23001801bf01bf5a038b038b125d5d1e01a101a130,by decide +kernel⟩,⟨12,11383,0x1c701c72402a902a954444418393912039b039b18039903993c20001e02a502a55475750603940394302d2d0602a302a33c,by decide +kernel⟩,⟨12,11863,0x69692401cd01cd2a03a103a10c01ad01ad30039f039f1e0f0f3002b102b106039e039e54039d039d1830300602ae02ae019c787818,by decide +kernel⟩,⟨12,12379,0x3ac03ac124949546a6a1203a903a90c01b001b02403a703a70602b802b80603a603a65403a503a51803a403a40c03a303a31e01ce01ce0c,by decide +kernel⟩,⟨12,12721,0x1b000603b103b15401b701b70602be02be2401d501d54e01b401b42403af03af0c03ae03ae0c01b301b33c01b101b10602bd02bd0603ad03ad24,by decide +kernel⟩,⟨12,13099,0x3b903b90c01bd01bd2a02c402c42401d901d9180b0b019603b503b5120e0e1203b403b45a02c102c12a0b0b1e6e6e30131348,by decide +kernel⟩,⟨12,13681,0x2c902c92a2727018438382a02c702c72401dc01dc6c02c502c51e03bc03bc0c03bb03bb2a404048018901894e01be01be12018701871e,by decide +kernel⟩,⟨12,14323,0x1201c801c83003c203c22a00002a03c103c13602cb02cb5a03c003c07225251e02020c03bf03bf1e01dd01dd1201c401c442,by decide +kernel⟩,⟨2,14887,0x1201c901c92a,by decide +kernel⟩]
def heads:List Nat:=packedGaps 356 4987 0xce3194e70a0aa305851146708cee41cc71a0a23b10508861088c13112650c67384832984c09521334c2114a10986b18c46084a920843104a7120a80a8840b06b210210b483228ae0946152c6230962114251112128ca13902a39c810914629c2e1116b3a04a590e1288a2284450894209dec090210a08731c414102220cc1314652a887088262844531d2118845110c1384a210c42588c7684270cc250942718d222946708ce7124a128cac5184b11c2513481110681846a19121090c4310223086228c24095c7108620944509c4512c47210a108c3e08c4d0842430c82
def tile:Nat→Bool:=zap (zav 163873 163840 [3,7,11,13,19,37,43,103]) 4965 14972 heads
theorem t0:ewT tile 0 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 8 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t2:ewT tile 16 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t3:ewT tile 24 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t4:ewT tile 32 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t5:ewT tile 40 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t6:ewT tile 48 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t7:ewT tile 56 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t8:ewT tile 64 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t9:ewT tile 72 2:=by decide +kernel
theorem t10:ewT tile 74 2:=by decide +kernel
theorem t11:ewT tile 76 2:=by decide +kernel
theorem t12:ewT tile 78 1:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  have eq:zai row fi ca=heads:=by decide +kernel
  rw [eq]
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ (ewJ t0 (ewJ t1 t2)) (ewJ t3 (ewJ t4 t5))) (ewJ (ewJ t6 (ewJ t7 t8)) (ewJ (ewJ t9 t10) (ewJ t11 t12))))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q238
namespace EW.Q239
def row:=e2 187 28801 0 18 [⟨5,1⟩,⟨53,1⟩] 372 5 53 23 3 7 0x16bf38e264a05cf68069ca2578bc61bff6845237ef193c60dfb282e55604bb2817bd2028d687462169b38defce6ef518bda03bb780654a6ec51d844e3b380a3c6a4f480a64a1bb718178d26dcd18db94666daf586002dd585794636bb68ed22f254c062c608ad786e34a491b9947e03af78bca15c1781b6d66ba158d724e15b5189abc526ae51980b9c630bc7476abb280a05635931e86afce1597381224e69e1190d234e929b47202d119a694634d11b9a604e51a3a4a68e31e8746291e86a0c7614e1582abde67c1380b2d6219e8d619e5680b6c6666e7499b6de33a3493ce14bd18ce5de67781634a3d48cbe5e1d280624a65d11b81aaca0a9119969d60cd3584461d1882a2c621148a463d18875a649d381604e2007146254827fce63ed49c46e01c74863b5a31d11980e646213e318636de1138c69c662cb3985a0693598a846318f5816546491d987946609e12862c520c97680f7ce0183783244661851a9839ce29594da01e918c275e1d113c621c6a2fff198a595fd1284e3d62f397ecd617e929c029b2a84bdc605f579aca12f1385f2de12eb1845e91180af5601e3289462efb4826c4a17b95813dc603cd784b64a5db73807bc60797182f5564f48446a5cef185e6c66d78134562172fc6211185e2523b18bca078b38062465c831884abca02fb1b8746a2dd31a8bce04e54806cce2db548b6bd22da9596b0c601b568b65c720981196a1ca294845259e958b3b5e492b85a8c606ed3965e534894e01e358476d6029b3962bc625897582e04a0183595fcc6267187411bd1b8a444b2bc52812b47611588029558469462b9b2816cce56a77894a1d28ae0d22afd1844615bd593c7e0ad7282314e43495674e6d280e8da159f2822fc6e54d529533ca03b169952112952946210e918aa15a11187806b73822b46a29194e85611194e3d65368a6dce52e518a6c4e1d291da3b198452a378226ce528538f52018328a3d47e51bd1884285a2f114d4c614a1291d201a71b94345628a1299da6159426ca02cb1d80a34a09fd484fdce0ff7580ff464fc1189f7d227d9680af4e0feb690c72113827ad65929401c1783f4c613c7289e2ce06811b8bda26ed489b9c64dcb781f7c64db32936b47a4d83380714a1017d4722528a46e0281489a34e0f9d189a1c64c8b18270564bf92874604df68946e4bbd283e2da10974564b93181364e05e31c8446609a9383bcc6a0eed5924601b32b8a46d49b5483b54a531b89304a03d379239c665122f4a4948bda4899780f34605c51845647ef381e5c6e47c518447bf28ed2f7a6 7 0 0 0 ([])
def fi:List (ewC (fRule row)):=[⟨7,0,0xa0009b00a0016a80a0003bc0a0007fc0a0002ca0a0003860a00019aaf,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[]
def heads:List Nat:=zai row fi ca
def tile:Nat→Bool:=zap (zav 69471961 69468160 [3,7,11,13,19,31,43,211]) 18277 28801 heads
theorem t0:ewT tile 0 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 12 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t2:ewT tile 24 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t3:ewT tile 36 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t4:ewT tile 48 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t5:ewT tile 60 12:=ew4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t6:ewT tile 72 3:=by decide +kernel
theorem t7:ewT tile 75 3:=by decide +kernel
theorem t8:ewT tile 78 3:=by decide +kernel
theorem t9:ewT tile 81 2:=by decide +kernel
set_option maxRecDepth 4096 in
theorem scan:ewS row fi ca:=by
  unfold ewS
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ (ewJ t0 t1) (ewJ t2 (ewJ t3 t4))) (ewJ (ewJ t5 t6) (ewJ t7 (ewJ t8 t9))))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q239
namespace EW.Q240
def row:=e2 344 24203 0 20 [⟨5,1⟩] 117 5 17 23 3 8 0x1c4d63ba0dd718d52b4b93d3016f4e2338d28b69f62f5d122b2ecca1d189c031914a602d29449d249f68929a5e83158ee6d338e3d384525300b1ab3c4f50161da4593cb35190c7b159c26b32a67f2989e3007a69280672571243a5a548edacc7633b94791e8ad2f17bc49239e6611ab7e97218e602a88c4712c9fe3517ac66b1f5de293cc861d3ac03a32e405333c966352bc52529c4a67b995d3f9253628bc7f00c3cb2638f243293a1d7c9e308a4e232965333594c6301424ba4a8ec733396c3514be1d2f52c00c943ab393c6a33807d6f2d5fd3393df3369247308a5700f4c66159dabf148d60186874ab3f8f4ff2c8adb298ea6b2397601dda5c4f179667f0e8ee01d7944fb0e8e6b4a9a631948ed98f5ad248bd7538a471d8746700e44b274875b00c94bd0eba6d1ea7e4718f4b2472dca424b401869da471595e018396a49149e8b15966611e960180bda3d179f65368c21d3cd463f3bc5218a47b1787462f2c8ecb3237 167 0 247 0 ([⟨11839,.o 5⟩,⟨12799,.o 5⟩,⟨15391,.o 5⟩,⟨15625,.o 601⟩,⟨16249,.o 5⟩,⟨17599,.o 5⟩,⟨19819,.o 5⟩,⟨20479,.o 5⟩,⟨21163,.o 5⟩,⟨24049,.o 5⟩])
def fi:List (ewC (fRule row)):=[⟨12,0,(jx 0x70bb118b01edffbb048b159f21920fbdecff9f01ebff8b0196ffbbabac01eaff0052a3ff),by decide +kernel⟩,⟨12,10831,(jx 0x1e8d02b5ff8d2a921c8402b4ffbb229f01abff005a02b3ff8b5e9201e83002b2ff9f02b1ff84),by decide +kernel⟩,⟨12,11173,(jx 0x1a9f7484a8ec2cbdf2ff003c940036158d02b6ff8b18bb4e8b36bb5a9f),by decide +kernel⟩,⟨12,11527,(jx 0x3ac34ac7784518b01b2ffac01f4ff0054439f388b8f9f02b8ff003c1f9201f3ff003c),by decide +kernel⟩,⟨12,11959,(jx 0x6bac01b8ffbb02bdff8d85ac5f8d02bcff004e01f8ff8402bbff005402baff9f2fbdf5ff8453004e),by decide +kernel⟩,⟨12,12379,(jx 0x6c8b02c3ff8d019fffac02c2ffbdfdff8402c1ff9f61003c02c0ff84378b02bfff8d02beff9201b9ff8d),by decide +kernel⟩,⟨12,12619,(jx 0xb8458bdbeff004e91ac02c7ff8d02c6ff8d01a2ff003c01a0ff84fc8402c5ffac02c4ff8b480054),by decide +kernel⟩,⟨12,12979,(jx 0xd8b02c9ff005a0284ffbb0a926fac158466841200481a8402c8ff005401a5ff840282ff9f),by decide +kernel⟩,⟨12,13399,(jx 0x185ffec089201aaff8bf9928a8d01a9ffbb0287ff925cbdc2ff9f0a007e099f02caff8b),by decide +kernel⟩,⟨12,13807,(jx 0x28cffbb26003c5e004837bdac028affacba006c0288ff9202cdff8d02ccff8b109f3f0048),by decide +kernel⟩,⟨12,14323,0x76000c0e001e02d00036028e005a02cf001e3d005424001e01000c02ce000607001801c6001201af0042,by decide +kernel⟩,⟨12,14779,(jx 0x798b02d4ffec02d3ffbb01ccff8b02d2ff9201caffac148b01b4ffbb01c8ff8b01b3ffbb3e8402d1ffbb),by decide +kernel⟩,⟨12,15139,(jx 0x47006c9e8d26004202d8ff8d02d7ff8d398b0294ff8d46921c8d02d6ffac02d5ff00360293ffec),by decide +kernel⟩,⟨11,15559,0x1d00209a2000018a1c0003ec220001840400018a1a0002ca2100068c280002ac0e000c01cf0018560018,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=[⟨12,0,0x1ea003667002403cb002a0d002a75001e02d600307d000603ca00060195003c02d500123c000602d4007a9b,by decide +kernel⟩,⟨12,15991,0x45001e03ce000c01d7000602da001e03cd006601ee002a01d4003c01d3002a01ec001201d1000631001e03cc002a,by decide +kernel⟩,⟨12,16411,0x3d3001201f300182a002402de000c3300484b00127b005403d2001803d1003c03d0007e32001e03cf0006,by decide +kernel⟩,⟨12,16921,0x3d9002403d800124d001e01da003003d7005403d6001803d5000601f4000603d4001e02e1003002e00024040006,by decide +kernel⟩,⟨12,17293,(jx 0x18cffac01f9ff0048918d018affbb6f8402e5ff9f498b418b01f8ff8d0e920a8d03daff0054),by decide +kernel⟩,⟨12,17659,0x40001e03dc002a02eb000c50002402ea000c01fd001e03db001e02e9000c2b000c02e8004e0f004202e60018,by decide +kernel⟩,⟨12,18043,0x3e400120190004203e3000c03e2003003e1001801df000c03e0002403df003003de000616001e03dd002401810012,by decide +kernel⟩,⟨12,18397,(jx 0x9007e03e8ff9fa4004e02f1ff8d53bb03e7ff005403e6ff924cbb03e5ff9f0185ff8b528474ac),by decide +kernel⟩,⟨12,18919,(jx 0x3eaff8d01e7ffbb02f3ff9203e9ff84658b779218006001aaff8b01e6ff8b4ebba99210003c),by decide +kernel⟩,⟨12,19321,(jx 0x7a00480b006602f7ff8b01e8ff8402f6ff8403ecffbdacff9f028403ebff8b66ac1b84a2003c),by decide +kernel⟩,⟨12,19681,(jx 0x27bb01ebff84028cff8d02fdff8b7c0066c79f02faff8403f0ffec03efff8d03eeff005403edff8b288b),by decide +kernel⟩,⟨12,20071,(jx 0x3f2ff006601b1ff9f0290ff8ba792598403f1ff8402ffff9f02feffac3d8b01edff007e01b0ffac51ac),by decide +kernel⟩,⟨12,20533,0x2f000c019d001203f503f52a1b000c0385005a03f4003001f0003c1200060292006603f3001e0381000c160042,by decide +kernel⟩,⟨12,21031,0x9000601940194600182018212019f019f3c08000603f903f92403f803f81e120024038703871203f703f706038603867e03f603f61e,by decide +kernel⟩,⟨12,21499,0x1a201a22a03fd03fd1218180c4b0024029b029b0c01a001a04203fc03fc0c03fb03fb0c4e004803fa03fa3001f701f7060388038818,by decide +kernel⟩,⟨12,21859,0x39003900c5e5e7836001e01fa01fa06038e038e0c72721203fe03fe42038d038d18038c038c0c029d029d302a004801bd01bd0c,by decide +kernel⟩,⟨12,22291,0x18a018a121313423a00122c001e01ff01ff1e3800120481048130048004801808000601c101c12a03ff03ff018401fc01fc4e,by decide +kernel⟩,⟨12,22801,0x2a0006039603961e048404840625001833000c039503954801a501a506048304832a5b5b12048204821e03930393019c02a202a206,by decide +kernel⟩,⟨12,23209,0x48604860634003002a802a8180c0c12018e018e18048504851217171e02840284018a039a039a6624001203980398180397039712,by decide +kernel⟩,⟨12,23677,0x2ad02ad0601a101a11e52522a028502850c04880488122f0006019001900601c901c972048704870602ab02ab0618182a64642a,by decide +kernel⟩,⟨7,24007,0x28702871202af02af1201a301a318028602860c0489048936039c039c1801ab01ab0c,by decide +kernel⟩]
def heads:List Nat:=packedGaps 541 10501 0x10c64084c20904129c43084a4504272882709022184656aa2320c250904c08881194f308ce4194a3410222a02d5884d288a110ce4204251b04320c45089621188240481085c3504a12986118426484a218c827a0c4089e5118a9410650848619983284c70886b31027089c31058278c21090220982a1182508ca748c672852a5904b11d2510c2620c2128d610a081084a23042430ca6088a1114a2118a23148620ca22882418c45084c7098650982e2042218ca608c8613041384c11aaa5094412a8833a8e3094e91842120cc12a0215044118441191671206210c421882540503408a32986718c81388a1415450858510483384675302631d6510c8c4142218422304a1224c620c67384e53042c095212042d30845284261ac63118212052118843104a711845405442042b104a608c81085a419145510251854910c45088e4108a1288890946509c8138ce32142419cc5
def tile:Nat→Bool:=zap (zav 5243381 5242880 [3,7,11,13,19,31,37,991]) 10465 24203 heads
theorem t0:ewT tile 0 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 8 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t2:ewT tile 16 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t3:ewT tile 24 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t4:ewT tile 32 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t5:ewT tile 40 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t6:ewT tile 48 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t7:ewT tile 56 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t8:ewT tile 64 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t9:ewT tile 72 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t10:ewT tile 80 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t11:ewT tile 88 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t12:ewT tile 96 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t13:ewT tile 104 2:=by decide +kernel
theorem t14:ewT tile 106 2:=by decide +kernel
theorem scan:ewS row fi ca:=by
  unfold ewS
  have eq:zai row fi ca=heads:=by decide +kernel
  rw [eq]
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ (ewJ t0 (ewJ t1 t2)) (ewJ (ewJ t3 t4) (ewJ t5 t6))) (ewJ (ewJ (ewJ t7 t8) (ewJ t9 t10)) (ewJ (ewJ t11 t12) (ewJ t13 t14))))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q240
namespace EW.Q241
def row:=e2 114 30007 0 14 [⟨37,1⟩] 166 37 17 23 3 8 0x6f90d700edc7e0161c755a8a56300ec4600d9c52dbc47a33874a13391df3f9a59149e01fb875b01d652a4b14e2b19c7a2f7c03a5596a4f1ec030d1ab601f58756f299cef1d8ee59279de290fb46893297601928bd7301544d17874f00c046a7b99486d9b43ed38079a1d1d46291acca64f1bcfe6719cd63d1bc03c10e9e602fc8cdf0e94601bda49d148ed31e8c601dd87473014b57100e643e5180bce9510dba4a94db748d5b71aba018d8aceb389ac7741bae31aa7602de9c4671a516d3ec5eba245637806f61f1bcca1d2cc5e1f5dc031914a602d2af48929a5e83158ee6d338e3d384525300b1ab3c4f50161da4593cb35190c7b159c26b32a67f2989e3007a692806725b2548edacc7633b94791e8ad7b5387ce3308d5f00d2c3ef980aa2311c4b27f8d45e7387c3a3f9ac7d778a4f321874eb00e8cb9014ccf2598d4af1494a71299ee651b58a2f1fc030f2c98e68ec3e3790ca4e875f27a42652ca666b298c60284974951d8e6672d86a293ed2c00c943a3a243eb193c6a33807d6f2d5fd3393df7308a5700f4c66159dabf148d60186874ab3f8f4ff2c8adb298ea6b2397601dda5c4f179667f0e8ee01d7944fb0e8e6b4a9a631948e71b943e798f4d3887db7538a471d8746700e44b274875b00c94bd0eba6d1eae6b0fa564718f4b2472dcbc00c34ed238acaf00c1ce1458acb3308f4b00c05390f96c3d179f65368c21d3cd463f3bc5218a47b17875631587cb3b3f 123 0 379 0 ([⟨11173,.o 37⟩,⟨11839,.o 37⟩,⟨20479,.o 37⟩])
def fi:List (ewC (fRule row)):=[⟨12,0,0x22061801ab065a02b306125e061e0198063002b2061802b1060670063c01ed062a06042a21062401ec06539b,by decide +kernel⟩,⟨12,11071,0x1a061874060602b7063601f2063c01ad063615060c02b6064e36062a5a062402b5062a1c060602b4062a,by decide +kernel⟩,⟨12,11527,0x1f5064807063034062477061801b2062401f4065443061838061202b9061802b8063c1f061e01f3063c,by decide +kernel⟩,⟨12,12043,0x2be060c06011201b9060c6b062401b8062a02bd060c019d06245f060c02bc064e01f8060602bb065402ba061e,by decide +kernel⟩,⟨12,12421,0x2c406124806546c061202c3060c019f062402c2060601fd060602c1061861063c02c0060637061202bf060c,by decide +kernel⟩,⟨12,12721,0x2c8065401a50606028206180b060c01be064e01a3062402c7060c02c6060c01a2063c01a006060281060602c50624,by decide +kernel⟩,⟨12,13093,0x2cb060c01a9062a0287062401c206180a06019602ca062402c9065a028406486f062415060666060612064e,by decide +kernel⟩,⟨12,13681,0x260601ae028a0601900288061e02cd060c02cc06121006183f06480185063008061e01aa060609060c0183061e,by decide +kernel⟩,⟨12,14281,0x1c0602e801b4063c01b3062a3e060602d1065402d006019002cf061e3d065424062a02ce060607062a01af066c,by decide +kernel⟩,⟨12,15289,0x6040f9e06050a8a20065a2a06301c060392090601de060402a0290603b03106038030060190280603e026060196,by decide +kernel⟩,⟨3,21169,0x220614fa1f0606e61d0606f2,by decide +kernel⟩]
def cpart0:List (ewC (cRule row)):=[⟨12,0,0x3c5073003c4072a01e4071203c3071e01e2072415073c01e0076c77076002cb07029401dd075402c90701fc01dc076df7,by decide +kernel⟩,⟨12,15121,0x1e9071855071848076c02d2074e03c9070c03c8071e02d1070c47072a03c7072403c6073602d007307a0712,by decide +kernel⟩]
def cpart1:List (ewC (cRule row)):=[⟨12,15607,0x3cc072a01ea074e18070c03cb075475071e02d607307d070603ca07060195073c02d5071802d407180f070c,by decide +kernel⟩,⟨12,16033,0x3d007019c03cf070645071e03ce070c01d7070602da071e03cd076601ee072a01d4073c01d3072a01ec071201d10724,by decide +kernel⟩]
def cpart2:List (ewC (cRule row)):=[⟨12,16573,0x3d4071e02e1073002e0072407040603d3071201f3073c02de070c3307484b07127b075403d2071803d1073c,by decide +kernel⟩,⟨12,17041,0x2e5071849072401f8073603da075403d9072403d807124d071e01da073003d7075403d6071803d5070601f40706,by decide +kernel⟩]
def cpart3:List (ewC (cRule row)):=[⟨12,17491,0x2eb070c50072402ea070c01fd071e03db071e02e9071802e807019002e60718018c072401f9074801a3070c018a0730,by decide +kernel⟩,⟨12,17971,0x190074203e3070c03e2073003e1071801df070c03e0072403df073003de070616071e03dd07240181073003dc072a,by decide +kernel⟩]
def cpart4:List (ewC (cRule row)):=[⟨12,18379,0x3e8071801e3074e02f1070c53072a03e7075403e6070c1a07124c072a03e507180185071252072a03e40712,by decide +kernel⟩,⟨12,18793,0x18b073c03ea070c01e7072a02f3071e03e9070665073018076001aa071201e607124e072a01e5075a09077e,by decide +kernel⟩]
def cpart5:List (ewC (cRule row)):=[⟨12,19381,0x3ef070c03ee075403ed076c0b076602f7071201e8070602f6070603ec070601ac071e03eb07126607241b0706,by decide +kernel⟩,⟨12,19813,0x3d071201ed07240e075a01b0072451074e01eb0706028c070c02fd077802fb071802fa070603f0072a01960706,by decide +kernel⟩]
def cpart6:List (ewC (cRule row)):=[⟨12,20287,0x292070c0f075a03f3071e0381074e03f2076601b107180290071201ef071e59070603f1070602ff071802fe0724,by decide +kernel⟩,⟨12,20743,0x1207240387071203f707060386077e03f6071e2f070c019d071203f5072a1b070c0385075a03f4073001f00742,by decide +kernel⟩]
def cpart7:List (ewC (cRule row)):=[⟨12,21247,0x3fd0742029b029b0c01a0074203fc070c03fb075403fa073001f707060388071e01940772019f074203f9072403f8071e,by decide +kernel⟩,⟨12,21817,0x39003900c5e077836071e01fa0706038e070c72721203fe0742038d0718038c070c029d029d7801bd01bd0c01a2072a,by decide +kernel⟩]
def cpart8:List (ewC (cRule row)):=[⟨12,22291,0x482071e03930393019c02a202a2181313423a073001ff071e380712048107300480071e01c101c12a03ff07018401fc074e,by decide +kernel⟩,⟨12,22993,0x39a039a78039803981803970397122a0706039603961e048404840625071833070c039503954801a501a5060483072a5b0712,by decide +kernel⟩]
def cpart9:List (ewC (cRule row)):=[⟨12,23371,0x1c901c91e111154048704870602ab02ab0618182a64642a048604860634073002a802a842048504851217171e02840284018a,by decide +kernel⟩,⟨12,23887,0x7a7a36028702871202af02af1201a301a318028602860c0489048936039c039c1801ab01ab0c02ad02ad0601a101a148028502850c048804881e,by decide +kernel⟩]
def cpart10:List (ewC (cRule row)):=[⟨12,24223,0x1cf01cf06048d048d3c048c048c1208074803a203a23c02b502b53c03a003a05a048b048b0c0289028930048a048a1e02b202b201a20288028806,by decide +kernel⟩,⟨12,24847,0x3aa03aa0604900490302d07067d7d1e048f048f0603a803a82409074e048e048e3601af01af0c02b702b71801d001d05419190c,by decide +kernel⟩]
def cpart11:List (ewC (cRule row)):=[⟨12,25243,0x1b501b501a204920492126b6b3c01b201b212049104911819194229071802bb02bb2403ab03ab5a01a401a40c028e028e0602b902b93c,by decide +kernel⟩,⟨12,25819,0x3b303b32a029402940603b203b2546d6d0601a901a91e03b003b042049404942401a801a81e018001800c01b601b606049304931e01d401d454,by decide +kernel⟩]
def cpart12:List (ewC (cRule row)):=[⟨12,26251,0xd0d06049a049a0c0499049901ae02c202c24e029602961e01bb01bb2a04980498123e3e2a049704971e02bf02bf5a0496049618049504952a,by decide +kernel⟩,⟨12,26839,0x49f049f54049e049e2a03b803b85402c302c312029a029a24049d049d1e03b703b7543f3f06049c049c0603b603b642049b049b12040418,by decide +kernel⟩]
def cpart13:List (ewC (cRule row)):=[⟨12,27337,0x6a6a0c07073601b001b042070730070736029e029e2a07071e04a104a11e03ba03ba12029c029c2a3b3b0604a004a018,by decide +kernel⟩,⟨12,27763,0x7072407073604a404a401d207071e04a304a30603be03be3604a204a24e07071e029f029f0603bd03bd2407071807073c,by decide +kernel⟩]
def cpart14:List (ewC (cRule row)):=[⟨12,28387,0x7070601b801b82a07071807071807072a01b701b71207070c07070c0707019602a102a11207071204a504a506,by decide +kernel⟩,⟨12,28759,0x7071e04a904a92a07072407070601b901b95a07070604a804a84e07070604a704a71804a604a61802a402a41207070c,by decide +kernel⟩]
def cpart15:List (ewC (cRule row)):=[⟨12,29131,0x4ab04ab0c02aa02aa1207072a02a902a92a07073604aa04aa5402a702a70607074807072a02a602a65a07070c070724,by decide +kernel⟩,⟨7,29641,0x2ac02ac0607072407071208084207073c0707018407071e,by decide +kernel⟩]
def ca:List (ewC (cRule row)):=cpart0 ++ cpart1 ++ cpart2 ++ cpart3 ++ cpart4 ++ cpart5 ++ cpart6 ++ cpart7 ++ cpart8 ++ cpart9 ++ cpart10 ++ cpart11 ++ cpart12 ++ cpart13 ++ cpart14 ++ cpart15
def heads:List Nat:=packedGaps 671 10651 0x261a06241da2288673a4a13082631c6718821284a7305c10b42420c4128883098230844b320630992d1b4c50a4c7284c4509243a0e2394a33848a1844570cc1209810ac64089c1734a719caf21c8309ce1090e431441294284102830c6320c8b21926104e30a025099244888e105432982a53c48288f209c431902130c820b0452914109ca209c252846512d4a51061284826044408ca7990e441468288a80b562134a22844339081095e21914112c4820901284315942530c231192128863209e85888b2a0a23a0832842430ccc1942d089c6204e111145689e308425104c1508c1284463a4633992a5904b11d2510c2620c451ac2111881084a2304a64182228445288462a0a431ca228c863842e30ca1305c4084a3090c1190c2608283046aa9425104aa39d47184a760421224254042a08c8208c8b3896228843104a80a0681146530ce319027385055142161c2419c233b9e638d0510c8c4142218422304c44994639c244182169521209a6109410986b18c46084814846210c4129c4611501510ac194c420421690645102a204a452445308e411c251112128ca13902a39c82
def tile:Nat→Bool:=zap (zav 606265 606208 [3,5,7,11,13,19,73,151]) 10636 30007 heads
theorem t0:ewT tile 0 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t1:ewT tile 8 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t2:ewT tile 16 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t3:ewT tile 24 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t4:ewT tile 32 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t5:ewT tile 40 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t6:ewT tile 48 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t7:ewT tile 56 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t8:ewT tile 64 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t9:ewT tile 72 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t10:ewT tile 80 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t11:ewT tile 88 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t12:ewT tile 96 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t13:ewT tile 104 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t14:ewT tile 112 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t15:ewT tile 120 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t16:ewT tile 128 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t17:ewT tile 136 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem t18:ewT tile 144 8:=ew4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem he:zai row fi ca=heads:=by decide +kernel
set_option maxRecDepth 4096 in
theorem scan:ewS row fi ca:=by
  unfold ewS
  rw [he]
  unfold zah
  rw [List.range_eq_range']
  exact (ewJ (ewJ (ewJ (ewJ t0 t1) (ewJ t2 t3)) (ewJ (ewJ t4 t5) (ewJ t6 (ewJ t7 t8)))) (ewJ (ewJ (ewJ t9 t10) (ewJ t11 (ewJ t12 t13))) (ewJ (ewJ t14 t15) (ewJ t16 (ewJ t17 t18)))))
theorem coverage (xs:List Nat) : ¬ zaa 4 row.x row.a row.b row.old.toFinset xs:=
  zaj row fi ca (by decide +kernel) scan xs
end EW.Q241
namespace EW
def zkB:Array zam:=#[
  ⟨Q232.row,Q232.coverage⟩,
  ⟨Q233.row,Q233.coverage⟩,
  ⟨Q234.row,Q234.coverage⟩,
  ⟨Q235.row,Q235.coverage⟩,
  ⟨Q236.row,Q236.coverage⟩,
  ⟨Q237.row,Q237.coverage⟩,
  ⟨Q238.row,Q238.coverage⟩,
  ⟨Q239.row,Q239.coverage⟩,
  ⟨Q240.row,Q240.coverage⟩,
  ⟨Q241.row,Q241.coverage⟩
]
def zki:Array zam:=zkH ++ zkG ++ zkF ++ zkE ++ zkD ++ zkC ++ zkB
end EW
namespace UpperShort
def joinedNumericOk (t:zaq) : Bool:=decide (zaI t.row)
def zf6:List zaq:=[mk 649 18 3 7 0 1 1 1 1 0x4f011,mk 660 16 3 3 0 1 1 1 1 0x58b0d]
theorem ck0:zf6.all (zae zaC)=true:=by decide +kernel
theorem nt0:zf6.all joinedNumericOk=true:=by decide +kernel
def zf5:List zaq:=[mk 644 17 5 5 0 2 1 1 1 0x4ea0d,mk 647 19 0 0 0 3 0 0 1 0x4ed11]
theorem ck2:zf5.all (zae zaC)=true:=by decide +kernel
theorem nt2:zf5.all joinedNumericOk=true:=by decide +kernel
def zf4:List zaq:=[mk 654 25 5 5 0 3 1 1 1 0x4f917,mk 646 18 3 3 0 4 1 1 2 0x4f11104e80d]
theorem ck4:zf4.all (zae zaC)=true:=by decide +kernel
theorem nt4:zf4.all joinedNumericOk=true:=by decide +kernel
def zf3:List zaq:=[mk 659 16 5 5 0 0 1 1 2 0x58a0d05840b,mk 642 19 5 5 0 3 1 1 3 0x4ec1104e70d04e20b]
theorem ck6:zf3.all (zae zaC)=true:=by decide +kernel
theorem nt6:zf3.all joinedNumericOk=true:=by decide +kernel
def zf2:List zaq:=[mk 645 21 3 3 0 2 2 2 3 0x4f31304ef1104eb0d,mk 658 18 0 0 0 2 0 0 4 0x58d1105870d05860b058209]
theorem ck8:zf2.all (zae zaC)=true:=by decide +kernel
theorem nt8:zf2.all joinedNumericOk=true:=by decide +kernel
def ze3:List zaq:=[mk 641 22 0 0 0 1 0 0 2 0x4e40d04e00b,mk 648 26 7 7 0 2 1 1 3 0x4fa1904f81704f613]
theorem ck10:ze3.all (zae zaC)=true:=by decide +kernel
theorem nt10:ze3.all joinedNumericOk=true:=by decide +kernel
def ze2:List zaq:=[mk 657 19 3 3 0 0 1 1 5 0x58c1105890d05850b058109058007,mk 662 16 0 0 1 0 0 0 6 0x5950d05940b059309059207059105059003]
theorem ck12:ze2.all (zae zaC)=true:=by decide +kernel
theorem nt12:ze2.all joinedNumericOk=true:=by decide +kernel
def ze1:List zaq:=[mk 592 29 3 3 0 6 2 2 3 0x4c11704be1304bd11,mk 640 23 3 3 0 3 1 1 5 0x4f21304ee1104e60d04e30b04df09]
theorem ck14:ze1.all (zae zaC)=true:=by decide +kernel
theorem nt14:ze1.all joinedNumericOk=true:=by decide +kernel
def ze0:List zaq:=[mk 573 34 3 3 0 7 4 4 4 0x4a41f049e1d049a17049913,mk 611 28 3 3 0 5 2 2 5 0x4d91b04d61704d31304d11104d00d]
theorem ck16:ze0.all (zae zaC)=true:=by decide +kernel
theorem nt16:ze0.all joinedNumericOk=true:=by decide +kernel
def zeZ:List zaq:=[mk 643 28 0 0 0 3 0 0 3 0x4fb1904f41304e90d,mk 656 25 0 0 0 1 0 0 5 0x58f17058e1305880d05830b04ff07]
theorem ck18:zeZ.all (zae zaC)=true:=by decide +kernel
theorem nt18:zeZ.all joinedNumericOk=true:=by decide +kernel
def zeY:List zaq:=[mk 537 42 3 3 0 9 4 4 3 0x3d22503ce1f03cb17,mk 594 43 5 5 0 7 1 1 5 0x4c92504c71f04c51d04c31904c017]
theorem ck20:zeY.all (zae zaC)=true:=by decide +kernel
theorem nt20:zeY.all joinedNumericOk=true:=by decide +kernel
def zeX:List zaq:=[mk 459 49 3 3 0 12 5 5 4 0xc2f092b0325001f,mk 639 33 0 0 0 4 0 0 7 0x4fe1f04fd1d04fc1904f71704f51304e50d04e10b]
theorem ck22:zeX.all (zae zaC)=true:=by decide +kernel
theorem nt22:zeX.all joinedNumericOk=true:=by decide +kernel
def zeW:List zaq:=[mk 613 40 0 0 0 5 0 0 6 0x4dd2504db1f04da1d04d71904d51704d213,mk 576 52 5 5 0 10 1 1 4 0x4b02b04a82504a21f049c19]
theorem ck24:zeW.all (zae zaC)=true:=by decide +kernel
theorem nt24:zeW.all joinedNumericOk=true:=by decide +kernel
def zeV:List zaq:=[mk 596 48 5 5 0 8 1 1 4 0x4cd2b04ca2504c81f04c419,mk 546 62 5 5 0 15 1 1 3 0x3eb3d03e02b03d525]
theorem ck26:zeV.all (zae zaC)=true:=by decide +kernel
theorem nt26:zeV.all joinedNumericOk=true:=by decide +kernel
def zeU:List zaq:=[mk 579 56 0 0 0 8 0 0 5 0x4b12f04ad2b04a52504a01f049d1d,mk 580 57 13 13 0 9 1 1 3 0x4af2b04a92504a31f]
theorem ck28:zeU.all (zae zaC)=true:=by decide +kernel
theorem nt28:zeU.all joinedNumericOk=true:=by decide +kernel
def zeT:List zaq:=[mk 609 43 0 0 0 6 0 0 5 0x4de2504dc1f04d81904d41304cf0d,mk 544 66 0 0 0 13 0 0 5 0x3e43d03e23b03e12f03dd2b03d125]
theorem ck30:zeT.all (zae zaC)=true:=by decide +kernel
theorem nt30:zeT.all joinedNumericOk=true:=by decide +kernel
def zeS:List zaq:=[mk 541 68 0 0 0 9 0 0 5 0x3ef4303e53d03d82b03cf2503cc1f,mk 547 70 13 13 0 14 1 1 4 0x3f84303ec3d03df2b03d625]
theorem ck32:zeS.all (zae zaC)=true:=by decide +kernel
theorem nt32:zeS.all joinedNumericOk=true:=by decide +kernel
def zeR:List zaq:=[mk 469 80 5 5 0 16 1 1 5 0x3d4f27491f43133d0a2b,mk 554 81 19 19 0 13 1 1 5 0x4874f03fd4903f74303e93d03de2b]
theorem ck34:zeR.all (zae zaC)=true:=by decide +kernel
theorem nt34:zeR.all joinedNumericOk=true:=by decide +kernel
def zeQ:List zaq:=[mk 465 82 0 0 0 14 0 0 7 0x344f24491a430f3d0d3b0b2f062b,mk 582 76 0 0 0 12 0 0 5 0x4ba4904b74304b23d04ae2b04aa25]
theorem ck36:zeQ.all (zae zaC)=true:=by decide +kernel
theorem nt36:zeQ.all joinedNumericOk=true:=by decide +kernel
def zeP:List zaq:=[mk 591 63 0 0 0 7 0 0 6 0x4ce3d04cc2b04cb2504c61f04c21904bf13,mk 540 77 0 0 0 11 0 0 6 0x3fc4903f14303e73d03db2b03d02503cd1f]
theorem ck38:zeP.all (zae zaC)=true:=by decide +kernel
theorem nt38:zeP.all joinedNumericOk=true:=by decide +kernel
def zeO:List zaq:=[mk 551 95 19 19 0 9 1 1 5 0x4834f03fa4903f44303ed3d03da2b,mk 501 126 5 17 0 13 1 1 3 0x4c67414f3149]
theorem ck40:zeO.all (zae zaC)=true:=by decide +kernel
theorem nt40:zeO.all joinedNumericOk=true:=by decide +kernel
def zeN:List zaq:=[mk 578 84 0 0 0 8 0 0 7 0x4bb4f04b84904b54304b33d04ab2b04a725049f1f,mk 470 100 13 13 0 15 1 1 5 0x3a4f29492043143d072b]
theorem ck42:zeN.all (zae zaC)=true:=by decide +kernel
theorem nt42:zeN.all joinedNumericOk=true:=by decide +kernel
def zeM:List zaq:=[mk 460 96 0 0 0 14 0 0 5 0x2b4919430e3d052b0125,mk 494 126 5 31 0 12 1 1 4 0x4b67404f30492243]
theorem ck44:zeM.all (zae zaC)=true:=by decide +kernel
theorem nt44:zeM.all joinedNumericOk=true:=by decide +kernel
def zeL:List zaq:=[mk 526 176 5 5 0 15 2 2 4 0x19b01a3018c019d7901976c7f,mk 464 105 0 0 0 12 0 0 5 0x324f23491743123d042b]
theorem ck46:zeL.all (zae zaC)=true:=by decide +kernel
theorem nt46:zeL.all joinedNumericOk=true:=by decide +kernel
def zeK:List zaq:=[mk 514 147 0 0 0 17 0 0 2 0x647f526d,mk 478 113 19 19 0 15 1 1 5 0x4a673f4f2c492143153d]
theorem ck48:zeK.all (zae zaC)=true:=by decide +kernel
theorem nt48:zeK.all joinedNumericOk=true:=by decide +kernel
def zeJ:List zaq:=[mk 499 139 17 17 0 15 1 1 4 0x6a7f546d3b4f2f49,mk 575 97 5 5 0 9 1 1 8 0x4bc4f04b94904b64304b43d04ac2b04a62504a11f049b19]
theorem ck50:zeJ.all (zae zaC)=true:=by decide +kernel
theorem nt50:zeJ.all joinedNumericOk=true:=by decide +kernel
def zeI:List zaq:=[mk 522 182 5 5 0 17 1 1 5 (jx 0x19aff91a28577836b7f5a6d),mk 516 161 5 5 0 14 2 2 4 0x180019d697f596d4967]
theorem ck52:zeI.all (zae zaC)=true:=by decide +kernel
theorem nt52:zeI.all joinedNumericOk=true:=by decide +kernel
def zeH:List zaq:=[mk 490 144 5 31 0 11 1 1 6 0x677f576d47673c4f26491e43,mk 556 126 5 5 0 11 1 1 5 0x4896704854f03ff4903f54303ee3d]
theorem ck54:zeH.all (zae zaC)=true:=by decide +kernel
theorem nt54:zeH.all joinedNumericOk=true:=by decide +kernel
def zeG:List zaq:=[mk 498 154 5 17 0 12 1 1 5 0x687f586d48673e4f2849,mk 461 121 0 0 0 16 0 0 7 0x556d384f2e491d43113d082b0225]
theorem ck56:zeG.all (zae zaC)=true:=by decide +kernel
theorem nt56:zeG.all joinedNumericOk=true:=by decide +kernel
def zeF:List zaq:=[mk 550 128 5 5 0 10 1 1 8 0x4907f048d6d04886704844f03f94903f24303ea3d03d72b,mk 543 125 0 0 0 13 0 0 7 0x48c6d04824f03fe4903f34303e33d03d92b03d425]
theorem ck58:zeF.all (zae zaC)=true:=by decide +kernel
theorem nt58:zeF.all joinedNumericOk=true:=by decide +kernel
def zeE:List zaq:=[mk 512 169 5 37 0 15 1 1 7 (jx 0x8591018eff857c836e7f5c6d4e67434f),mk 505 170 5 5 0 11 1 1 6 0x19101a30182019d5f7f516d4467374f]
theorem ck60:zeE.all (zae zaC)=true:=by decide +kernel
theorem nt60:zeE.all joinedNumericOk=true:=by decide +kernel
def zeD:List zaq:=[mk 483 170 0 0 0 14 0 0 8 (jx 0x193ff91f9857583607f506d334f2a491843),mk 474 157 19 19 0 11 1 1 6 0x780197637f364f25491c43163d]
theorem ck62:zeD.all (zae zaC)=true:=by decide +kernel
theorem nt62:zeD.all joinedNumericOk=true:=by decide +kernel
def zeC:List zaq:=[mk 545 153 5 5 0 14 1 1 10 0x493019704917f048e6d048a6704864f04804903f64303e83d03dc2b03d325,mk 530 292 0 0 0 13 0 0 9 0x1ea02a101df029b01d4029501c9028f01be01e501b201d301a001c1019001a30181019d]
theorem ck64:zeC.all (zae zaC)=true:=by decide +kernel
theorem nt64:zeC.all joinedNumericOk=true:=by decide +kernel
def zeB:List zaq:=[mk 518 221 5 5 0 18 2 2 9 0x1bd01d301b001c701aa01c1019e01a30187019d7d01976f7f5d6d4f67,mk 502 253 5 17 0 16 1 1 11 (jx 0xb0a901bcff9901afffb001a9ff9a019cff91018dff857a836d7f5b6d4d67424f)]
theorem ck66:zeB.all (zae zaC)=true:=by decide +kernel
theorem nt66:zeB.all joinedNumericOk=true:=by decide +kernel
def zeA:List zaq:=[mk 473 237 0 0 0 15 0 0 12 (jx 0x1bfffa901b5ff9901abffb0919a0195ff910185ff857683627f354f2d491b43103d),mk 527 321 0 0 0 17 0 0 11 (jx 0x1f7ff8f01eeff02a1ffa99c01daff9e01cfff8e01c3ffa901b8ff9901a6ff9a83910188ff857383)]
theorem ck68:zeA.all (zae zaC)=true:=by decide +kernel
theorem nt68:zeA.all joinedNumericOk=true:=by decide +kernel
def zez:List zaq:=[mk 539 247 0 0 0 10 0 0 12 0x49801e5049701d3049601c1049501a30494019d04920197048f7f048b6d04814f03fb4903f04303e63d,mk 468 288 19 19 0 14 1 1 13 0x1e7029b01dc029501d1028f01c401e501ba01d301ac01c701a801c1019901a3018a019d7b0197667f536d394f]
theorem ck70:zez.all (zae zaC)=true:=by decide +kernel
theorem nt70:zez.all joinedNumericOk=true:=by decide +kernel
def zey:List zaq:=[mk 488 303 5 5 0 15 1 1 14 (jx 0xa702a1ff01e6ff9c01dbff9e01d0ff8ebaa901b9ff9901aeffb0ab9a0198ff91a6857483657f566d4667),mk 523 359 0 0 0 11 0 0 11 (jx 0x1f9ff8a01f1ff8f01deff9c999e01c8ff8e01b1ff99019fff9a018fff917f8570835e7f)]
theorem ck72:zey.all (zae zaC)=true:=by decide +kernel
theorem nt72:zey.all joinedNumericOk=true:=by decide +kernel
def zex:List zaq:=[mk 471 364 5 5 0 12 1 1 14 0x1fb02cb01f302b901ed02a101e1029b01d6029501cb028f01c201e501b401d301ad01c701a201c1019401a30184019d617f4567,mk 507 506 37 37 0 11 1 1 22 0x2ab03e702a603cf02a103c9029d03b7029903a5029403990290038d028b02fb028802f5028302ef01fe02cb01f602b901ec02a101e4029b01d9029501ce028f01c101e501b701d301a501c1019601a30186019d720197]
theorem ck74:zex.all (zae zaC)=true:=by decide +kernel
theorem nt74:zex.all joinedNumericOk=true:=by decide +kernel
def zew:List zaq:=[mk 496 570 17 17 0 12 1 1 23 0x2b804a302b5049d02b2049102af048b02aa03e702a503cf02a003c9029c03b7029803a502930399028f038d028a02fb028702f5028202ef01fd02cb01f502b901e902a101e3029b01d8029501cd028f01c001e501b601d301a401c1,mk 513 518 0 0 0 14 0 0 17 0x2a903e702a303cf029e03c9029603a5028d038d028502f5028002ef01fa02cb01f202b901e0029b01d5029501ca028f01b301d301a101c1019201a37e019d710197]
theorem ck76:zew.all (zae zaC)=true:=by decide +kernel
theorem nt76:zew.all joinedNumericOk=true:=by decide +kernel
def zev:List zaq:=[mk 476 672 5 5 0 16 1 1 28 0x2c6059502c404f702c204f102c004eb02bf04e502bd04df02bb04c102b904a302b6049d02b3049102b0048b02ad03f302ac03e702a703cf02a203c9029a03a5029503990291038d028c02fb028402ef01ff02cb01f802b901f002a101e8029b01dd029501d2028f01c601e501bb01d3,mk 486 962 31 31 0 11 1 1 41 0x2d6079702d4078b02d306ed02d206db02d106c902d006bd02cf06b702ce069302cd05f502cc05ef02cb05e302ca05dd02c905c502c805b302c705a102c5059502c304f702c104eb02be04e502bc04df02ba04c102b704a302b4049d02b1049102ae048b02a803e702a403cf029f03c9029b03b7029703a502920399028e038d028902fb028602f5028102ef01fc02cb01f402b901eb02a101e2029b01d7029501cc028f]
theorem ck78:zev.all (zae zaC)=true:=by decide +kernel
theorem nt78:zev.all joinedNumericOk=true:=by decide +kernel
def zeu:List zaq:=[mk 467 3126 5 5 0 15 1 1 117 0x3ca18a503c917fb03c817f503c717e903c617cb03c5179b03c416e503c316a903c216a303c1169103c015f903bf15f303be15ed03bd15e703bc15cf03bb15bd03ba15ab03b9159f03b8159903b7159303b6158103b514fb03b414f503b314ef03b214d703b114a103b013fd03af13f703ae13eb03ad13d903ac13c703ab13a903aa13a303a9138503a812d503a712cf03a612c903a512c303a412ab03a312a503a2128703a111f503a011ef039f11dd039e11cb039d11ad039c11a1039b1183039a10f1039910df039810d9039710d3039610a30395108503940fe103930fdb03920fcf03910fc903900f9f038f0f8d038e0ed7038d0ed1038c0ecb038b0eb9038a0ea703890e8903880dfd03870df703860ddf03850dd903840dcd03830dbb03820da303810d9103800d8502ff0cff02fe0cf902fd0cdb02fc0cd502fb0cbd02fa0cab02f90c8d02f80c8702f70bfb02f60bd102f50bbf02f40bb302f30bad02f20ba702f10b9502f00b8f02ef0ae502ee0aaf02ed0aa902ec0a9702eb0a9102ea09ff02e909e102e809d502e709bd02e609b102e5099302e4098102e308e902e208e302e108dd02e008c502df08bf02de08ad02dd089b02dc088f02db088902da07f102d907e502d807df02d7079702d5078b]
theorem ck80:zeu.all (zae zaC)=true:=by decide +kernel
theorem nt80:zeu.all joinedNumericOk=true:=by decide +kernel
def zel:List zaq:=(((((zf6 ++ zf5) ++ (zf4 ++ (zf3 ++ zf2))) ++ ((ze3 ++ ze2) ++ (ze1 ++ (ze0 ++ zeZ)))) ++ (((zeY ++ zeX) ++ (zeW ++ (zeV ++ zeU))) ++ ((zeT ++ zeS) ++ (zeR ++ (zeQ ++ zeP))))) ++ ((((zeO ++ zeN) ++ (zeM ++ (zeL ++ zeK))) ++ ((zeJ ++ zeI) ++ (zeH ++ (zeG ++ zeF)))) ++ (((zeE ++ zeD) ++ (zeC ++ (zeB ++ zeA))) ++ ((zez ++ (zey ++ zex)) ++ (zew ++ (zev ++ zeu))))))
private theorem zar {f:zaq→Bool} {a b:List zaq}
    (ha:a.all f=true) (hb:b.all f=true) : (a++b).all f=true:=by
  simp only [List.all_append,ha,hb,Bool.and_self]
private theorem zkj:zel.all (zae zaC)=true:=
  (zar (zar (zar (zar (zar ck0 ck2) (zar ck4 (zar ck6 ck8))) (zar (zar ck10 ck12) (zar ck14 (zar ck16 ck18)))) (zar (zar (zar ck20 ck22) (zar ck24 (zar ck26 ck28))) (zar (zar ck30 ck32) (zar ck34 (zar ck36 ck38))))) (zar (zar (zar (zar ck40 ck42) (zar ck44 (zar ck46 ck48))) (zar (zar ck50 ck52) (zar ck54 (zar ck56 ck58)))) (zar (zar (zar ck60 ck62) (zar ck64 (zar ck66 ck68))) (zar (zar ck70 (zar ck72 ck74)) (zar ck76 (zar ck78 ck80))))))
private theorem zjM:zel.all joinedNumericOk=true:=
  (zar (zar (zar (zar (zar nt0 nt2) (zar nt4 (zar nt6 nt8))) (zar (zar nt10 nt12) (zar nt14 (zar nt16 nt18)))) (zar (zar (zar nt20 nt22) (zar nt24 (zar nt26 nt28))) (zar (zar nt30 nt32) (zar nt34 (zar nt36 nt38))))) (zar (zar (zar (zar nt40 nt42) (zar nt44 (zar nt46 nt48))) (zar (zar nt50 nt52) (zar nt54 (zar nt56 nt58)))) (zar (zar (zar nt60 nt62) (zar nt64 (zar nt66 nt68))) (zar (zar nt70 (zar nt72 nt74)) (zar nt76 (zar nt78 nt80))))))
theorem zdG (t:zaq) (h:t∈zel) :
    ∃ raw:KeyAndOut,zaC t.i=some raw ∧
      zgY raw.proofView.1 t.edges ∧
      zdz (za1 zaC) t.i raw.proofView.1 raw.out t.edges:=
    zcH (List.all_eq_true.mp zkj t h)
      (of_decide_eq_true (List.all_eq_true.mp zjM t h))
end UpperShort
def zjn:Array za2:=
  #[zhc,zhb,zha,zg9,zg8,zg7,zg6]
def zd9:Nat→Nat→List (Nat×Nat)
  | 0,_ => []
  | n+1,c =>
    let (a,t):=vn 16 c 1 0
    let (b,u):=vn 16 t 1 0
    (a,b) :: zd9 n u
def zln (c:Nat) : Option zcF:=
  let (t,c):=vn 16 c 1 0
  match t with
  | 0 | 1 =>
    let (xs,c):=vs 7 c
    match xs with
    | [hi,p,q,va,vb,vp,vq] =>
      let h:zfT:=⟨hi,p,q,va,vb,vp,vq⟩
      if t=0 then
        let (n,w):=vn 16 c 1 0
        some (.split h (zd9 n w))
      else some (.empty h)
    | _ => none
  | 2 =>
    match (vs 6 c).1 with
    | [p,q,va,vb,vp,vq] => some (.capacity p q va vb vp vq)
    | _ => none
  | 3 => some (.oddOne (vn 16 c 1 0).1)
  | 4 =>
    let (p,c):=vn 16 c 1 0
    some (.oddTwo p (vn 16 c 1 0).1)
  | 5 =>
    let (p,c):=vn 16 c 1 0
    let (q,c):=vn 16 c 1 0
    some (.oddThree p q (vn 16 c 1 0).1)
  | 6 => (zjn[(vn 16 c 1 0).1]?).map zcF.proved
  | _ => none
def zb6 (box:ewK) (i:Nat) : Option zcF:=
  if i<box.size then zln (box.payload >>> (8*((box.offset >>> (9*i)) % 512)))
  else none

def forestTags (ds ts:Array ewK) (i:Nat) : Option zaK:=do
  let row ← zaw ds i
  let blk ← ts[i/16]?
  let tag ← zb6 blk (i%16)
  return zaT row tag
def forestCheck (ds ts:Array ewK) (i:Nat) : Bool:=
  (zaw ds i).elim true (zaB (zaw ds) (forestTags ds ts) i)
theorem forest6 {f:Nat→Bool} (a:ewT f 0 8) (b:ewT f 8 8)
    (c:ewT f 16 8) (d:ewT f 24 8) (e:ewT f 32 8) (g:ewT f 40 8) :
    (List.range 48).all f=true:=by
  rw [List.range_eq_range']
  exact ewJ (ewJ a (ewJ b c)) (ewJ d (ewJ e g))
namespace TinyG2
def proofBox0:ewK:=⟨16,0x6cb2d7eb452a6910763294c8233138681800,0x1741b509c0802600019d011714c8bd17ba8080019e00432b020902eed344808044003d2b02090ab30280803e002b251f1704073af7970d8880802c002b01170191952680802c0001e5019d021702d5c49d08b6ec808001e60001d3019d02170ab9bcc726ec88808001d40001c7019d02172bd0a301bbd0808001c80001c1019d021707c7a3fd23c5f4808001c20001a3019d021702dea5d71e86a8808001a400493d2b030903f78b019480804a00492b0217019af94c80804a00432b021725fdff149880804400433d2b030903b8d90188808044003d2b02170180df4c80803e⟩
def proofBox16:ewK:=⟨16,0x542611a823c1bcc85a29124782f120681a00,0x2b01022f04802c00251f170d0703060001f7a91380802600251f020151ff04e0802600251702070e9b0198802600251702070ab74c80260025010203ab268026001f1702070ba101808020001f17020708b540802000000902d1208020003d0109049340803e002b2517030703cb8934a0802c002b1f17030702e48b2c80802c002b25020209cb0198802c002b010907b10180802c00251f17030702a0c52680802600251f17030701f7a913808026⟩
def proofBox32:ewK:=⟨16,0x4b22d007a3a19cb451220ec642a1106c1600,(jx 0x70503030005100afe0d07030400f580ff18fe0705030400210180ff18900707200e00860d400c002b170d07ca8db9ff5880ff2cb6170d07ca000ab7ff4cfbb68203a1ff13fbd7170d07ca0008b5ff4080ff20d78202d3ff1080ff20d7010701b9ff0880ff20fe01073f0480ff1afe0107f580ff1890020f0180ff0e002b1f170d0703060002a9ffe7ff16802c002b1702071195ff01b0ff80ff2c)⟩
def tagBox0:ewK:=⟨16,0x409a0c254268f87436168a44a1e0b03c1000,(jx 0xa2bae0dbc133c0009a9089907b088c1ff059105820fc013fc008210ce11020449014302900ff74b008211bc0b0203490243d403820fbc134bc01713054f3513058212c01304a7ff01614f13054f2913058210b6259810bc134dae11bc119811ce119810bc136001)⟩
def tagBox16:ewK:=⟨16,0x48a25047738194b04d1f0d85e270f8480e00,(jx 0x9f739ae0ebc132bae0cbc1302152bae0abc132e008209bc1302132bae08bc133100142b112502900ef73b00102501900df72800163d122b0f2503008df73ff70df740ae0cbc0b9810eb0b39ae0abc1333010d430c3d02900ef747eb2bae0fbc133700820ebc1302)⟩
def tagBox32:ewK:=⟨16,0x52a51187f381a4c25a26908742b0f03c1000,(jx 0x2d172c0d2b0b039004f71dbb2b2925271f2419049008f72df707f71f01251f2317029005f723002825261f220d030084f72600820aeb0b9809bc1328ae07bc1302212b1e2502900df731001d2501900bf727f70af72401202b1c25191f039009f734001b25181f029008f727d72b1a25171f039007f73600820feb0b980beb0b2f01)⟩
def d:=#[proofBox0,proofBox16,proofBox32]
def g:=#[tagBox0,tagBox16,tagBox32]
def f:=forestCheck d g
theorem c0:ewT f 0 8:=by decide +kernel
theorem c1:ewT f 8 8:=by decide +kernel
theorem c2:ewT f 16 8:=by decide +kernel
theorem c3:ewT f 24 8:=by decide +kernel
theorem c4:ewT f 32 8:=by decide +kernel
theorem c5:ewT f 40 8:=by decide +kernel
def verifiedGroup:zau:=zax d (forestTags d g) (forest6 c0 c1 c2 c3 c4 c5)
end TinyG2
namespace TinyG3
def proofBox0:ewK:=⟨16,0x69b156ea94da2cfc6e301488836140701c00,0x2b2502140193e72c80802c006d2b25031410afdf07c880806e00652b250314189ae10bd8808066004f2f2b03146bd8ef2c80808050004f2b25031409b8f505c080805000492f2b031403d6ebcd01cbc080804a00492b250314018bb35880804a00432f2b031403939aef01bb8080804400433b2b03147ed8ff2ee080804400433d2b03144182a917b080804400432b25031421aef517b0808044003d2f2b03140ae9cf05c080803e003d3b2b031403bbdf01b080803e003d2b2503146d955880803e003b2b25031401cdf301b080803c002f2b25031403b6a305c0808030⟩
def proofBox16:ewK:=⟨16,0x612dd509e471fcea6a2f1348234140701e00,0x2b1d020704db2c802c00251f0207408904e0802600251713070503060018d901d0802600251d020703f5268026001f1713070503060002f8a11a808020001f1d130705030600668f06c08020001f1d0207038f208020002b01140198811680802c002b1f1d030766850b80802c00251f1713070503070004adc73480802600251f1d030753ab09c0802600432b021439c8c30bd8808044003d2b021401d0a32c80803e003b2b0214039a955880803c002f2b02140ba2e502e0808030002b251f1d040712bfb903a280802c⟩
def proofBox32:ewK:=⟨16,0x54a7522853f9ccd461291106c2d100601600,(jx 0x13070303c002c0ff14d7130703040010d1ff5080ff20001d13070304000591ff1980ff1ebc07050304008a0d80ff1a90070b401afe1307030496f3ff1480ff18002b0107e21680ff2cb6010702d7ff13fbd71d1307ca8686ff8fff06a020d7171307ca0064edff058020d7130705cadc95ff03a020d701079e1080ff20001d130705ca000491ff1a80ff1e001d0107110180ff1efe130705ca000fbfff6880ff1a002b1f02074d87ff05872c)⟩
def tagBox0:ewK:=⟨16,0x220f06a2d15890441b0a0341408030100400,(jx 0xe6d0d650b4f09490543023d013b002f088210eb0b7100cf11eb0b75ae11ce0b9817eb0b5d010b038214b60b020b038215ce0b9813ce0b9812ce0b02110b040b030b030b030b030b03)⟩
def tagBox16:ewK:=⟨16,0x4d24916833c1c0c652251086e30128600e00,(jx 0x8209eb0b980cbc1329ae0bed0d9808bc132a011625ae0fed0d2800820ded0d2401172b152502008df736001443133d123b112f04820feb0b4400820eeb0b31ae10ed0d2801102bae0dbc132f008211ce0b020643ae10eb0b47000743033d9811eb0b498d4f0a490843043d048213eb0b5600820fbc0b02)⟩
def tagBox32:ewK:=⟨16,0x502611a8037988b6532590c762e118500e00,(jx 0x2e1f2d1d2c192a17048206e42100820be42101271f01cf07e422b61f231d9807ed0d2200292b2825241f221d040084f72c00261f21199809e423008208eb0b9807bc132701cf0ce422ae0ee424ae0ced0d2301202b1e2502900bf72f001a1fae08ed0d23d72b1c25191f039007f730001d251b1f980aed0d2600820deb0b02)⟩
def d:=#[proofBox0,proofBox16,proofBox32]
def g:=#[tagBox0,tagBox16,tagBox32]
def f:=forestCheck d g
theorem c0:ewT f 0 8:=by decide +kernel
theorem c1:ewT f 8 8:=by decide +kernel
theorem c2:ewT f 16 8:=by decide +kernel
theorem c3:ewT f 24 8:=by decide +kernel
theorem c4:ewT f 32 8:=by decide +kernel
theorem c5:ewT f 40 8:=by decide +kernel
def verifiedGroup:zau:=zax d (forestTags d g) (forest6 c0 c1 c2 c3 c4 c5)
end TinyG3
namespace TinyG4
def proofBox0:ewK:=⟨16,0x7b391a4c0582791a7c35970983c168781e00,0x3cf0295020c01fd918507efe0808003d00003c90295020c01f6a08307e2dc808003ca0003a50295020c01ccf9f70794c4808003a600038d0295020c01b1b5ef06e0b48080038e0002f50295020c0dd09549ec808002f60002ef0295020c018f80e5069fa0808002f00002cb0295020c65dad905d188808002cc0002b90295020c5187d305a9fc808002ba00029b0295020c2ed2c904e8e88080029c00674f3d2b040d16d8f70a80808068004f433d2b040d0187fef755808080500049433d2b04024cd29d0198ab80804a0049433d2b040d73aae14ed080804a0049431f1d040843898327a880804a00432f2b25040820f9b70bd8808044003d2f2b2504081c83c90ad480803e⟩
def proofBox16:ewK:=⟨16,0x662fd64a54b220f46c2f1408636150782400,0x4f3d2b030d04b5bd01a0808050004f492b030201d6e14a808050004f432b030201bacb44808050004f3d2b0302019eb53e8080500049432b030d018d8dab27a880804a0049432b030206b4e102bac0804a00493d2b030205b69f029ee0804a00493d2b030d03f78b019480804a00433d2b030204d4b50287c0804400433d2b030d03b8d9018880804400431f1d030801eceb44808044003d2f25030801afdb1f80803e003d3b25030830ab07e0803e003b2b2503081dad05c0803c002f2b25030868fd168080300003e70295020c0298d58d08a3f0808003e8⟩
def proofBox32:ewK:=⟨16,0x51a6d26873e1c0ca592710c702d118641c00,0x2b010d07b10180802c002b01023308802c002501082b048026004f2b020d03c79f50808050004f2b020204d90180805000492b020d039af94a80804a00492b0202158b04d0804a00432b020d02eed34480804400432b020212d904a08044003d2b020210a703f0803e003d2b020d0ab30280803e003d25020810bf01f8803e003b250208018710803c002f25020803f7408030002b2502080ab901b0802c000295010c0192eb029680800296⟩
def tagBox0:ewK:=⟨16,0x3a1acc4592891c7e361709c401c0a8380e00,(jx 0x8213868bff1d981086e5ffa29810cca2981086c7ffa29810868bff119813868bff1705ccffae11868bff5398100085a29811868bff479816e49815ce0502251f11058212b6119811b6119811ce0b9810d70b02)⟩
def tagBox16:ewK:=⟨16,0x419ece66b32174ac4e218d856240e8541000,(jx 0x667ae13e46800820fb6255cae10ce1171ae0fd71f6bae11b611980db611980cb61f9810b6254f010449ae0dd7114d00054f03499811ce115d000249ae10ce115600820ed71f980cd71f980deb0b3d8243d4980feb0b47008212868bff3d02)⟩
def tagBox32:ewK:=⟨16,0x672f558a44e255147f3918ca84d210dc5400,(jx 0x2c4f2a492843253d04900ef759002b4f29492743263d04900af767ac3d233b222f212b049009f73e008212e45401900ef76fae0fb625021e4fae0bb62558001b49ae10ce114f001d4f1a49980cce1163001c4f1949174303820bd71f60d74f1849164303900ff76400820ad71f02133d01900bf73f00143d01900df7438b3b112f980beb0b3d001003e7ff0f03cfff0e03c9ff0dd50cf00bee0ad8098a088f079c0a820f868bffa203ecff00)⟩
def d:=#[proofBox0,proofBox16,proofBox32]
def g:=#[tagBox0,tagBox16,tagBox32]
def f:=forestCheck d g
theorem c0:ewT f 0 8:=by decide +kernel
theorem c1:ewT f 8 8:=by decide +kernel
theorem c2:ewT f 16 8:=by decide +kernel
theorem c3:ewT f 24 8:=by decide +kernel
theorem c4:ewT f 32 8:=by decide +kernel
theorem c5:ewT f 40 8:=by decide +kernel
def verifiedGroup:zau:=zax d (forestTags d g) (forest6 c0 c1 c2 c3 c4 c5)
end TinyG4
namespace TinyG5
def proofBox0:ewK:=⟨16,0x71b4982b250a4100713295c943d1707c1e00,(jx 0xd89c02e99aff89ffcbff06b0ffc0ffb4f0ff008a9c020c6f8dff97ff05e0ffd0ffb4ccff008f9c020c59cefffdff05b8ffd8ffb4baff00b51fca01f8ff93ff0290ff89aaffc8b5031375ecffb1ff0185ffa0fff80085b503136dd7ff8fff0180ffb0ff899eff868bffb50313a8c3ff03a0ff898cff007fb5031344ecffe5ff68a5c9b51dca3d89ff1e877a0067b503132497ffddff54c0ff8068c0b503135a91ff0d80fffadfb51d04080797ff05874adc3d251d04080494ffc7ff0287ff8744dcb51d040801d6fff1ff01bbff8044d4b51f1d05112195ffc3ff1198ff803ed4b51d040801a4ff8fff01aaff873e)⟩
def proofBox16:ewK:=⟨16,0x7d3a9b4ca5d2a130863b190a842190802000,0x2b251d030808bb02e0802c0004c102fb021818f69153c5808004c20004a302fb021816d5934f9a808004a400049d02fb0218169bad4eab8080049e00048b02fb021814edfb4bde8080048c0003e7029b020c02a9a8a308bae0808003e80003e702fb021812939746c4808003e80003cf029b020c028cd5ab0885c0808003d00003cf02fb021810abff4388808003d00003c9029b020c0285c0cd07f898808003ca0003c902fb02180ff2994299808003ca0003a5029b020c01dac49907a8a8808003a60003a502fb02180d97b53cff808003a600038d029b020c01bdf1a106f3888080038e00038d02fb02180bb09d39c38080038e0002f5029b020c0ed49b4bb8808002f6⟩
def proofBox32:ewK:=⟨16,0x5c2b14496441ecdc652c92c82351386c1800,0x1d011105fb32801e002b1d021101cea91198802c00251d021108fd648026001f1d02110186e50cc08020002b1f1d031120e3f704a680802c002b251d0311029dff22b0802c00251f1d031101b2a31980802600251d0208310880260002fb011809d112c08002fc00029b010c0198e5029c8080029c0049251d03084510804a0043251d030811d304a08044003d251f1d041101f7c93280803e003d251d03080fad03f0803e002b251f1d041122f1e108cc80802c002b25021301ae9b6880802c⟩
def tagBox0:ewK:=⟨16,0x269187c3c1a8b84a230e0683016078301200,(jx 0x821400471705a7ffae120053479811008547021103821300290d9812c00d9813ed0d01baff010d03820dd43d020d030d030b03820dd71102110b040b0504820dd70b0185ff01)⟩
def tagBox16:ewK:=⟨16,0x3719cbe5727920823a1b8bc4e1f0b83c0e00,(jx 0x77904490243d404820ceb0b7a86020eb611980f8689ff25980e008e25980f8683ff25981300473d9810d425981400471d02251d04821186e5ff47980e86e5ff259811cc47980ecc25981186c7ff47980e86c7ff25981100471102)⟩
def tagBox32:ewK:=⟨16,0x703659cc15cac94a9437928843a1909c3800,(jx 0x2e2b2d252c1f03cf08e43086020aeb05022a2b01cf09e433002b2b292502cf0de43786020feb053082020beb0502233d21f5cf0ee441b6492443223d1f2b04900af7569204c1ff1d04a3ff1c049dff1bf61903e7ff1703cfff1503c9ff13d511f009820db62504dbff001a03e7ff1803cfff1603c9ff14d512f010ee0fd80e8a0d8f09821000474703f5fff70bf75bae0cce114601cf0fe443010343ae0bd71f44863d820210eb05438d01a9ff0b910a8509a2087f0667054f078211ed0d01aaff00)⟩
def d:=#[proofBox0,proofBox16,proofBox32]
def g:=#[tagBox0,tagBox16,tagBox32]
def f:=forestCheck d g
theorem c0:ewT f 0 8:=by decide +kernel
theorem c1:ewT f 8 8:=by decide +kernel
theorem c2:ewT f 16 8:=by decide +kernel
theorem c3:ewT f 24 8:=by decide +kernel
theorem c4:ewT f 32 8:=by decide +kernel
theorem c5:ewT f 40 8:=by decide +kernel
def verifiedGroup:zau:=zax d (forestTags d g) (forest6 c0 c1 c2 c3 c4 c5)
end TinyG5
namespace TinyG6
def proofBox0:ewK:=⟨16,0x6fb3d82af50a4d0a7633168903a160741a00,0x673d2b03130195dcb154c080806800672b251f1705115bb7e9378080806800673d25031336dd972aa0808068004f2b251f17051105c2d38d04a680808050004f3d2b0313128fb50d80808050004f3d25031305fcb306c080805000493d2b03134be99f3c9080804a00492b1f1d040810c4eb19b880804a00492b251f1705110febdf0de080804a00493d25031351e56880804a00432b251f17051103d1d1e903d3c080804400433d2b03133d85b537a080804400433d25031311b6b31bd080804400432b1f1d04080bc7f917b0808044003d2b251f1705110b91890de080803e003d2b1f1d04081b995880803e⟩
def proofBox16:ewK:=⟨16,0x72b5188b452251087533158903a140681a00,(jx 0x91493d03092efbffddff5ee8fff800852b1f030f668cff89ff01d9ffa0ff89b885493d03092ac1ffe3ff5bacff89b883493d03092687ffe9ff57f0ff89e8832b1f030f04e8ff99ff0ba598ff868bff3d25031302d0ffc9ff01d0ff898cff007f2b1f030f30faffa3ff01b0ffa5c97f493d030914a0ff81ff4aa5c97f3d2503134fccffafff34a5c9b51f170404018cfff6ffc1ff4ce07a002b1f17ca03bdffffff0fe07a002b1f1d03a18fffd1ff03e8ff807a006db51f1705110a9dff96ffa7ff05f4ffe06e006d2b1f030f03b5ff85ff1ee06e006d493d03091085ff0194ff806e006d3d250313018dffebff68806e)⟩
def proofBox32:ewK:=⟨16,0x6bb297ab252a651a7e38994a643198842200,0x2b0113028dad3480802c004f2b021316ecc706c080805000492b021365ced51e8880804a00493d02095eff4a80804a00432b021358fec71bd0808044003d2b021302bba76880803e003d2502130184d13480803e002b251f170411148ae306f080802c002b1f020f01e2dd01b080802c002b1f1d03086a932c80802c0001d32b1f030f01c5dfa702a3c0808001d40001d3493d030952cbad7ac8808001d40001c7493d030902f9a104d0808001c80001c12b1f030f01a5ee9d028ae0808001c20001c1493d0309459dbf7094808001c20001a32b1f030f70dcb701e1c0808001a4⟩
def tagBox0:ewK:=⟨16,0x1f8f074371a8cc58231007834170702c0400,(jx 0xcf14ed0d7f010b05040d030b05040d030d038212b60d9811b60bba010b05040d03110ba1110d048212ce0d01cbff01110b048213eb05019fff010b03)⟩
def tagBox16:ewK:=⟨16,0x1d8d05a2a1407c3a1b0c8482009030100400,(jx 0x82110029259813c00b9810c025022513040b038212ed0d0196ff010b0325030d038213d405023d038211d43d020b05040b03de0d03)⟩
def tagBox32:ewK:=⟨16,0x663117a9d4b214d8551b0943c170a8380e00,(jx 0x2e4f2d492b432a3d048210ed0d59008214ed0d5eae11b60d02249923b0219a1f911d851c83187f116d08820fb62501d8ff008212ce0d020f670b4f09490443048211ed0d72001aa2177f106d0d670a4f06490343078210ed0d0191ff001679136d0e670c4f07490543013d078212eb057ab699229a20911e851b83197f1579126d088212eb0b01d8ff00147908490243d4048210eb0b7a00821400350b9811003525022503821300610b9810006125981400290b02)⟩
def d:=#[proofBox0,proofBox16,proofBox32]
def g:=#[tagBox0,tagBox16,tagBox32]
def f:=forestCheck d g
theorem c0:ewT f 0 8:=by decide +kernel
theorem c1:ewT f 8 8:=by decide +kernel
theorem c2:ewT f 16 8:=by decide +kernel
theorem c3:ewT f 24 8:=by decide +kernel
theorem c4:ewT f 32 8:=by decide +kernel
theorem c5:ewT f 40 8:=by decide +kernel
def verifiedGroup:zau:=zax d (forestTags d g) (forest6 c0 c1 c2 c3 c4 c5)
end TinyG6
namespace TinyG7
def proofBox0:ewK:=⟨16,0x78b859ebf57a7d1a7c3697c9e40178781e00,0x1c14f4303090683b7f506b8c0808001c20001c16d49030b0681d109bcc08001c20001a34f43030904b6fbbf05b980808001a40001a36d49030b048dd30881808001a400019d4f43030906d4af08c08080019e00019d6d49030b03dced07dbc080019e0001974f43030903e596c305868080800198007f4f43030902c1cccb04a08080800180007f6d49030b01e8ef06a080800180006d4f43030903cef708c080806e00431f171304150191fe8f3ce0808044003d1f1713041543a2df1eb080803e00351f171304150c94fbd906b490808036002f1f171304150988d0db05d980808030002b1f1713041551bef53ce080802c00251f171304151aa8f31eb0808026⟩
def proofBox16:ewK:=⟨16,0x81bc5becd5eab536893b994a643188802000,0x3cf02ef020c03e691bf0ab680808003d00003c902ef020c03db88d90aa4e0808003ca0003a502ef020c0398d3f509bda0808003a600038d02ef020c02ecb0dd08f8a08080038e0002f502ef020c1d8cef61e0808002f60001c7251f03050fd6ad16d0808002ea0002cb01c702170284b7f5038aa0808002cc0002b901c7021701ee818702f4f0808002ba00029b01c7021701c8d0a502d1a08080029c00029501c7021701c193ab02ca908080029600028f01c7021701b9d6b102c380808002900001e56d49030b08a6b50b9dc08001e60001d34f43030906fe8faf078580808001d40001d301c702176ef4ed01fbe0808001d40001d36d49030b0794830aad808001d40001c76d49030b06b2b709e2808001c8⟩
def proofBox32:ewK:=⟨16,0x65afd68a84d235007131954943d190902400,0xd0705030011300e00170d0705040002d709801800130d070504003701c01400110d0705040001f106e0120017110d0705050024c701a280180017130d0705050008b12480180013110d0705050005e71b8014001713110d070506006ac1058880180002ef010c01ec9102f0808002f00001c70117019fbf0198808001c8006d49020b089106a0806e004f43020906e8b504a0808050004f2502144bdf10808050001f171303154287950f9880802000048b02ef020c04d4e9bb0be2c08080048c0003e702ef020c0492b4d70afb80808003e8⟩
def tagBox0:ewK:=⟨16,0x228f86e301709c4822100782c14060100400,(jx 0x82140061110201020d00610598150029110201020e00290502110301020dc0050213110411ca031103a11396034501030308081296034501de1596035b0103030303)⟩
def tagBox16:ewK:=⟨16,0x3397cae4f240fc7030148843c17080240400,(jx 0x1d1704821386e5ff179813cc17981386c7ff179813fe11981286b5ff01b5ff9813005313981200851398130047139812868bff130213110401030dfe05981500351198130035130201020e003505cb03)⟩
def tagBox32:ewK:=⟨16,0x74381aac8602e15aa54319c922c1203c0e00,(jx 0x2e172d132c1103820496031a00cf0796031b012a17ae0696031c002b1729130203ca96031c0004040896031a01cf0996031c0128170103030796031c0004040a96031d0121f62003e7ff1f03cfff1e03c9ff1dd51cf01bee078212fe170492ff001a02e9ff198a188f179c169e158e1299078211bc1302eaff0014a9119910b00e9a0c910a85077f07cf0ce401ecffbc990f9a0d910b850983087f066d078213ce1101deff908bf753010543043d0335022f012bb606a1119603440082148683ff179815d41702)⟩
def d:=#[proofBox0,proofBox16,proofBox32]
def g:=#[tagBox0,tagBox16,tagBox32]
def f:=forestCheck d g
theorem c0:ewT f 0 8:=by decide +kernel
theorem c1:ewT f 8 8:=by decide +kernel
theorem c2:ewT f 16 8:=by decide +kernel
theorem c3:ewT f 24 8:=by decide +kernel
theorem c4:ewT f 32 8:=by decide +kernel
theorem c5:ewT f 40 8:=by decide +kernel
def verifiedGroup:zau:=zax d (forestTags d g) (forest6 c0 c1 c2 c3 c4 c5)
end TinyG7
namespace TinyG8
def proofBox0:ewK:=⟨16,0x6d32570a84ca24fa6f309488635140641a00,(jx 0x837f6d0388d7ffa4ffefff0390ffa5e8833db5040d4bf0ff89ff5aa0ff89e87f431f030f02eaff85fffbff0290ffa5c97f3db5040d33deffa1ff4ca5c97fb5030f0a9fffcbff0ba5c9431f17ca02ccff8bffddff0283ffe07a00b517ca6bc7ff7a807a006d431f030f36b7ffedff2ee0ff806e006db5030f01b9ff9dff01f2ff806e00673db5040d8eddff04e0ff8068c03db5040d03baffd1ff2fc0fffac0431f030f18bdffcfff2280fffac0b5030f38dfff01b0fffadf431f030f5cb9ffedff85e04adfb5030f0499ff16804adcb5030f1adfff05ecff8044)⟩
def proofBox16:ewK:=⟨16,0x88bfdd8db64ad946913f9b0b2471b0902200,(jx 0x998583ca2bfcfff7ff0182ffecff89d4ff86c7ff7f6d03063a81ff98ffcdff4e90ffa5c8ff86c7ff854f0397e6ffa2ffa1ff09e2ffa5c8ff86c7ff832b03090ce4ff95ff13a5c8ffe67f6d030636e0ffadff8bff4be4ffa5c2ffe6854f0397bbffd0ff97ff09bcffc0ff89c2ffe6832b030902acffe1ffcbff03ccffe0ff89c2ffe68583ca21beff8dff77deff89c2ffc87f6d030626bcff93ffc1ff4088ffa5a4ffc8854f0393e6ffb5ffe5ff0881ffa5a4ffc8832b030901ceffe1ff81ff0385ffc0fff8c88583ca1080ff87ff659cfff8c83db5040d57f8fffdff61b0fff800857f6d0306239bffa7ffffff3ddcffa5b885832b030901bbfffaffbfff02f7ffa0ff89b8853db5040d51f4ffc3ff5de8ff899eff)⟩
def proofBox32:ewK:=⟨16,0x7bba5b4cc5fac94e94409b8b64a1c0982600,(jx 0x854f0206078dffd7ff06a0ff89b88583cb4acdff4f89b883f5090391ff8bff02b0ff89e87f6d020645bcffcbff32a5c9431f020f04ffff85ff0290ff8044d4b5030d0180ffdfff4c803e00b5020f15b5ff0b802c009e8583ca52b8ffd1ff01abffcaffb496ff008e854f030608e5fffbff99ff0da4ff80ffb490ff008e8583ca4ef9ff83ffabf0ffb490ff86e5ff854f03debbffbcffd3ff0b9dffc0ff89e6ff86e5ff832b030952dbffabff6da0ff89e6ff86e5ff8583ca0af2ffadff1cb2ff89e6ffcc7f6d030640c2ffefffd1ff52e8ffa5d4ffcc854f03a3bbffc6ffb5ff0aadffa5d4ffcc832b030902e5ff95ff91ff03f7ffc0ff89d4ff)⟩
def tagBox0:ewK:=⟨16,0x2994490461e8d85a2a1087c2c140902c1200,(jx 0x50313038219ce110191ff0113038215eb0b019affae13d411980fd43d0198ff01110b04cf0feb0b01c0ff0113038214bc050ddfff0111030b038213b611020b038210ce0b1bfdff01)⟩
def tagBox16:ewK:=⟨16,0x2d160ac54269187e38188a8461c0a8380e00,(jx 0x8210c035cbca031303010217006105020102140061059813006113980f00614f020102180029050201021500290598140029139810c029981200291302010217c0059813c0139811c01302)⟩
def tagBox32:ewK:=⟨16,0x6baed3e83379588038188a8461c0a8380e00,(jx 0x278e25a921991db01a9a1691930213e40294ff00289e268e23a91f99189a149106820ec04f0296ffaca920991cb0199a15911185068212bc13028bff0022991eb01b9a179112850f83930216e401d9ffed7f0a79086d044f0249058212ce110188ffbc9110850e830c7f0667054f068210bc139aeb7f0979076d034f0149dc06820eeb0b018cff00820f868bff4f02010217ce059812c01102010314fe059813fe13980fc0170201021800350502010215003505981400351302)⟩
def d:=#[proofBox0,proofBox16,proofBox32]
def g:=#[tagBox0,tagBox16,tagBox32]
def f:=forestCheck d g
theorem c0:ewT f 0 8:=by decide +kernel
theorem c1:ewT f 8 8:=by decide +kernel
theorem c2:ewT f 16 8:=by decide +kernel
theorem c3:ewT f 24 8:=by decide +kernel
theorem c4:ewT f 32 8:=by decide +kernel
theorem c5:ewT f 40 8:=by decide +kernel
def verifiedGroup:zau:=zax d (forestTags d g) (forest6 c0 c1 c2 c3 c4 c5)
end TinyG8
namespace TinyG9
def proofBox0:ewK:=⟨16,0x83bd1c6d05fab136893b194a63f1787c1e00,(jx 0x8f9a6dca15b6ffdfff3bbeff8702baff009c9183ca5ed3ffa1ff01b5fff8ffb49cff009c9a6dca1186ffadff35e7ffb49cff009e9183ca5af3ffefff01b2ff8cffb496ff009e9a6dca1096ffa3ff34d5ff870296ff008e9183ca5794ffbdff01aeffa0ffb490ff008e9a6dca0fa6ff99ff33c4ffb490ff86e5ff9183ca0c98ff93ff1dbcff89e6ffcc9183ca31daffc9ff0187ffe8ff89d4ffcc9a6dca06c5ffb5ff2895ff89d4ffe69183ca26bcffb3ff7ca4ff89c2ffdc3db51f130b070309003a90fff7ff15e0440035251f1304158efaff89ff44acff8036002f2b1f13041503f8ffceffbdff79c0ff8030002f251f13041501deffe9ffebff3ce0ff803000b51f13041511a3ffe5ff0588ff802c)⟩
def proofBox16:ewK:=⟨16,0x82bc9c0d2622c53c8d3d9a4ae451a88c2200,0x4f25020f0d9d0480805000432b251f130b0703080033eb9d0ad0808044003d2b251f130b0703080001bbbd2880803e002b1f13031511d0d302c480802c00251f13031508988501a28080260003cf02cb43030501cbe1db27faf0808003d00003c902cb43030501b6eb9d27b8de808003ca0003b702cb4303050297b55898808003b80003a502cb43030539a4a924abf2808003a60003a502b9020c029eb7c3088b9c808003a600039902cb430305038b890787f68080039a00038d02b9020c01fc9a9b07d0ac8080038e0002f502b9020c13e8b953b4808002f60002ef02b9020c01d1b5c90786e0808002f00002cb02b9020c019e89cd06aeb8808002cc0002cb01c16d03051886fd3ef3808002cc⟩
def proofBox32:ewK:=⟨16,0x68b1974ac4fa4906743295088381486c1c00,(jx 0xd0b0303d7700eed0b050304003301e0ff1abc0d0b030496ddff11c0ff14d7130b07ca0022a9ff028720d70d0b05ca000acdff3880ff20bc0d0b05ca8695ff0780ff1a002b1f130b070306006989ff0a802cb61f130b0703060031ffff058026d7130d0b050306001d8bff01b12000b51f130b0703078689ff9fff14802cb61f130d0b050307002cedff038726d713021506b2ffb3ff518020008a43cb03beffb5ff0b83ffb4ccff008f01e9b6ffc7ff02baffb4baffe66dcb12d7ff18a001c2ffc883cb4ff3ff52f8)⟩
def tagBox0:ewK:=⟨16,0x32174ac4e2310c7433160943c17080240400,(jx 0x820d0085619811004729980e0061479810868bff29980d868bff6102291104821000611103b0ffae100029179811003529980e00613598100061299813ce0502070710960302a114960302a1139603020303)⟩
def tagBox16:ewK:=⟨16,0x3d1ccd05d271288a3c1b8b854210c83c0e00,(jx 0x10f776ae12ce05020443ae11e44700022f010404109603319635012f002b0304040f96033600531d1105a9531105821100531128b4ff82d3ff5311058210cc850253291105821086c7ff859810008511981300851704a8ffae11008553980e00615302)⟩
def tagBox32:ewK:=⟨16,0x7135d98bf5bab1489947204f26c298e03800,(jx 0x2e192d1398040007071f002b1fae0500070720bb19ae060007051e00292b2825980de43500820a0007072101271fae070007072500820fe43801262bae0ee43bb625ae0c0007072792431d3d9810e44400820d00070728011c2b1b250204040e96032f001a03cfff1903c9ff18e117d515e205820e00531103d9ff0016d514f013ee9defff118a05820f00858503beff00108a0f8f0d9c0b9e098e88d3ff06820c00616102d5ff000e9c0c9e0a8e08a90799059a06820f00292902b8)⟩
def d:=#[proofBox0,proofBox16,proofBox32]
def g:=#[tagBox0,tagBox16,tagBox32]
def f:=forestCheck d g
theorem c0:ewT f 0 8:=by decide +kernel
theorem c1:ewT f 8 8:=by decide +kernel
theorem c2:ewT f 16 8:=by decide +kernel
theorem c3:ewT f 24 8:=by decide +kernel
theorem c4:ewT f 32 8:=by decide +kernel
theorem c5:ewT f 40 8:=by decide +kernel
def verifiedGroup:zau:=zax d (forestTags d g) (forest6 c0 c1 c2 c3 c4 c5)
end TinyG9
namespace TinyG10
def proofBox0:ewK:=⟨16,0x82bcdc0cf5f2b5388b3c194a842188801c00,0x4e504a3021645e3dacd039adde0808004e60004df04a3021603cbebed15b480808004e00004c104a302163cd3c2890382d3a0808004c200049d03b7021833d4a9019cd68080049e00048b03b7021830dadf0197bc8080048c0003e703b702182ae7cb018d88808003e80003cf03b7021826f093018690808003d00003c903b7021825f2a50184b2808003ca0001a301977f03062fbdf3cb33a080808001a400019d01977f03062ca1daf531b0808080019e00019d674f2b040406b0bb06a08080019e0001974f49030904fdc2c905bf8080800198000197674f2b040418da85198080800198007f4f49030903ba8ce104d08080800180007f674f2b040402cb988703908080800180006d4f49030905afe509a080806e⟩
def proofBox16:ewK:=⟨16,0x74b6996bf58a91308a3e1a8b0461a0882400,0x19d7f02060ae6c9a90696808080019e0001977f020644d9b9288080800198007f4f2b030467f7ed328080800180006d49020901a3b74a80806e00674f2b030405e0f90390808068004f49020908929f04d080805000492b25030e1aa906c0804a00432b25030e06dbcf01dd808044003d2b25030e05e9b101c9c0803e0005b304eb021603dd9a8d10f2c0808005b40005a104eb021603c6ad9f10baa0808005a200059504eb021603b78fab1094e0808005960004f704eb0216039184c90fb780808004f80004a32b1f03050ec89ca553e0a0808004f20004eb2b1f03050fdea74ea0808004f20004eb04a3021602a6b39d0db0c0808004ec⟩
def proofBox32:ewK:=⟨16,0x552792e8e431f4e6662d1408839158742200,0xb070303004701a00c00130b0703040009a51980140000036d02c00e0017010305d91480180000040dd73280140025010e07a568802600170104589b03908018007f01060cf0fd058080800180004f2b0204019b9332808050004901097df52580804a003d25020e02d4d132b0803e002b25020e138503a0802c0004eb011601a2bf0390808004ec0004a3011620b9c955d0808004a40003b7011814fd25808003b80001a37f02060bb3ef9706b480808001a4⟩
def tagBox0:ewK:=⟨16,0x30158a249208e8662b120742c0f0682c1200,(jx 0x2b3ffa6a182178689ffa1fbff8289ff11a1820f008e2598108683ff259811d4259812b61d980f86e5ff25981a0029059819c00502cf13e49815b613cb0325ca038213b6250287ff01)⟩
def tagBox16:ewK:=⟨16,0x4ba1cfc763214c96441e8d45a250f0541400,(jx 0x8216c00502079106859818e401abff00cf16e4018affae0fb6257a0105850383017f03cf12e401b80483027f006d038212b625019bff00820ded0d4fae0ece0d980dd70d0201021486adff05020102130002d1ff0502010213008a0502010215c0059813008fa69813008f8f0581ff8202148689ffa1e9ff01)⟩
def tagBox32:ewK:=⟨16,0x69b2d7cb75627d2e843b1a4c4531d0800e00,(jx 0x2e132d0d9805e41500cf07e416012c172b139806e418008209e402291701cf08e419b63d242b980aed0d4100cf0be4190120911f851e83038215e401a4ff001d7f1b6702cf0fe40186ff001c6d1a4f980eb6257600820bd70d0219491843173d03820ced0d4d001605b3ff1505a1ff140595ff1304f7ff1104f1ff05cf120005a1beff8b04f1ff1004ebff0f04e5ff0e04dfff0d04c1ff0582128689ff0504f2ff8d049dff0bf60a03e7ff0903cfff0803c9ff05820eb625049fff00821700290502)⟩
def d:=#[proofBox0,proofBox16,proofBox32]
def g:=#[tagBox0,tagBox16,tagBox32]
def f:=forestCheck d g
theorem c0:ewT f 0 8:=by decide +kernel
theorem c1:ewT f 8 8:=by decide +kernel
theorem c2:ewT f 16 8:=by decide +kernel
theorem c3:ewT f 24 8:=by decide +kernel
theorem c4:ewT f 32 8:=by decide +kernel
theorem c5:ewT f 40 8:=by decide +kernel
def verifiedGroup:zau:=zax d (forestTags d g) (forest6 c0 c1 c2 c3 c4 c5)
end TinyG10
namespace TinyG11
def proofBox0:ewK:=⟨16,0x7bb91a2c058275187c359649038148681800,(jx 0x9a7f49030b618afff9ff79a0ff89c2ffc84f3d2b040406a1fff0fff5ff1f83fff0fff8c8836703939bffe8ffdfff039affa5a4ffc86d3d030b2adcffabff01f8ff9ffff8c87f49030b45c7ffcbff66c0fff800858367039385ffcbffe1ff038bffa5b8856d3d030b2282ff95ffa794ff8701b8857f49030b4086fff5ff62e0ff89b8854f3d2b040408aaffc5ff30b8ff89b8834f3d2b04041b8afffbff9ae0ff89e88349b5040d6ae4ffdfff5aa0ff89e87f49b5040d4ddeff87ff4ca5c96749b5040d03dfffabff04e0ff8068c049b5040d13d0ffd7ff2fc0fffac04325030f02f6ff97ff0290fffadf4325030f2aa1ff22804a)⟩
def proofBox16:ewK:=⟨16,0x87bf1d2d8632cd428e3d9a8b2491b8902200,0x29501d36d030514f69939c78080029600028f01c17f03050bf4fe8519e2808080029000028f01e57f030503bb88a5068e808080029000028f01d36d030513f2db38a8808002900001e501a302170383fea308dfe8808001e60001e501c17f030501d1cfcb04ade0808001e60001d301a302170c86c2f928a8f0808001d40001d301c17f030506cbddf1148ac0808001d40001c7019767030603a196d303f480808001c80001c76d3d030b5ef9af02aede808001c80001c701a30217338d9d01c2e0808001c80001c77f49030b66cbcf7d80808001c80001c101a3021708f98ec324f2d8808001c20001c14f3d2b04040bf082c724dab8808001c20001c10197670306038af9d503e580808001c20001c16d3d030b569f9902a5d3c08001c2⟩
def proofBox32:ewK:=⟨16,0x7336594bc56a8528863c9b8b64a1b8982600,(jx 0xa97fcb02ffff8bff02f0ff89e6ffcc6dcb15f5ff1a8701d4ffe67fcb0badffabff0c90ff89c2ffc80117168aff83ff18acfff800836702addaff95ff02c0ff89e87f49020b75b9ff5089c96d3d020b01b9ffd9ff9ab16ec03d2b030417f8ff87ff189cfffadfb5030d019afff9ff4c804adc25020f339dff118044008fa97fca04b8ffe1fff3ff0786ffe0ffb4baff008f996dca1b8bff8dff4181ffb4baff009ca97fca03defffdffa9ff06b0ffc0ffb49cff009c996dca15f9ffd7ff3ae6ffb49cff009e9a7fca0cb9ff8eff87ff1aaaffe0ffb496ff009ea97fca03cdff82ffe7ff069fffa0ffb496ff)⟩
def tagBox0:ewK:=⟨16,0x210f86e3316094421a0b8501609038100400,(jx 0x821300610502291fa1821600290502291fa182140029059815c005024f1fa18213c005021f05041f0504cf13bc13019bff011303130313050411031103)⟩
def tagBox16:ewK:=⟨16,0x2d14ca047218f070311409438130782c0800,(jx 0x820e868bff35981600611102171104821100351102ebff012917130582130061170235291305821400613502030317e401ccff011f0504821300291303e8ff01030315e401d1ff0161291305611fa1821500610502611fa1)⟩
def tagBox32:ewK:=⟨16,0x7434978a6481e8c84e1d8b84c1e0b8401000,(jx 0x258f239c209e1d8e048212fe1702c2ffac8f229c1f9e1c8e04820d00353502caff00219e1e8e1aa918990482120061610296ff001ba9199915b0139a048210002913028efffeb0119a0d910a85048214e401caff0014b00f9a0b910885048212e401ccff0016b0109a0c9109850401020cd70501d1ff8b9a0e910785068304010210d70501c6ff000583047f0367024f048210bc130199ff864fdf980ece1165008213008517980e0085359814004717980f0047359813868bff619813868bff1702)⟩
def d:=#[proofBox0,proofBox16,proofBox32]
def g:=#[tagBox0,tagBox16,tagBox32]
def f:=forestCheck d g
theorem c0:ewT f 0 8:=by decide +kernel
theorem c1:ewT f 8 8:=by decide +kernel
theorem c2:ewT f 16 8:=by decide +kernel
theorem c3:ewT f 24 8:=by decide +kernel
theorem c4:ewT f 32 8:=by decide +kernel
theorem c5:ewT f 40 8:=by decide +kernel
def verifiedGroup:zau:=zax d (forestTags d g) (forest6 c0 c1 c2 c3 c4 c5)
end TinyG11
namespace TinyG12
def proofBox0:ewK:=⟨16,0x783799cbc55269107834968963d170802200,0x3cf02b943030555b8e925e5c8808003d00003c902b94303054385bf25a781808003ca0003b702b94303051bc753b4808003b80003a502cb020c02c796a908c6c8808003a600038d02cb020c02a1ccb10888a88080038e0002f502cb020c16f4cb5898808002f60002ef02cb020c01f2cffb07bac0808002f000019d6d67030b1ec8eb1eee8080019e007f6d67030b13f9d9198080800180004f493d25040d1eb48517e0808050004f493d25040202f6bd099a80805000493d2f03141dc59509a080804a00493d1f1d040801e0e3019480804a00433d2f031419e68708c080804400433d1f1d040801b9a1018880804400251f1d1704151593a28706e1d8808026⟩
def proofBox16:ewK:=⟨16,0x6f3458ab754a711e823b9acb84a1c0942600,0x492b020f0bcfdb039780804a00493d250302018eff49d0804a00493d25030d6eeb2680804a00433d25030222f4c913c7a0804400433d25030d1bebfd0a8c80804400432f02141683cd04a080804400432b020f0a9bc902f6808044003d2b020f08e7b702d580803e003d2f02144fed1080803e003d1f1d030806cb0280803e001f1d1703150197fdbb16e48080200004c12b1f030510b7e5d758ab90808004f20004eb04c1021602ccbdff0e8ea0808004ec0004e504c102164eef878f03b19bf0808004e60004df04c10216048894ef16ca80808004e00003e702b9430305019f869127dfe4808003e8⟩
def proofBox32:ewK:=⟨16,0x5d2c1489947a14f06c2f1408233140681800,0x17011501f08d0f9880180067010b07c102c08068003d25020201898324e8803e003d25020d59bf1380803e002f011439af08808030002b010f1e8305c0802c001f1702152afb9303e6808020001d17021507ebe55b90801e0004c1011623a9e35aa8808004c20002cb010c01c8b502cc808002cc0002b94302050388c70ab6c08002ba007f67020b04f9bf02c080800180006d67020b2da71980806e004f3d25030d249df10bf0808050004f3d25030209c6c904cd808050004f2b020f02cdc958808050⟩
def tagBox0:ewK:=⟨16,0x2f9649c461f0dc682d158a03e18080240e00,(jx 0x851d1105a985110582100085110383ffbaffae11cc53981186c7ff5398110053110253170401020fc005cb03130504820fd7130393ffae13b6259810b6255aae14ce1102110301e7bc0302)⟩
def tagBox16:ewK:=⟨16,0x3e9c8ce652f15ca0491e0bc481c098380a00,(jx 0x820eb60bcb4fae0bd71359844fae0fbc136500848210bc119813ce11980fce0b980ed70b020449024302008bf74e9649014302900ff776902501de10960328860212008f1102cf13cea1b8ff0102b3ff11a1020116cea1c8ff829dff3d1105)⟩
def tagBox32:ewK:=⟨16,0x67b0564a34b214fa722e1185e260b8401000,(jx 0x291f281d02a10a960324ac7f236d980de4a200214f1e491c4303820ad7135100224f1d491b4303820ebc135a001a43173d029011f74900204f1f491943183d04820deb0b59e40f96032501151f01de0b960325001404f1ff1304ebffe3e5ff1104dfff04020111ce0504f2ff8dd50bf00aee09d8048210005353e1001003e7ff0f03cfff0e03c9ff0de104820d00851103ebff008214e40191ff010885077f02cf0ee401a1ff008212bc05980ed71351ae11eb0b5f01)⟩
def d:=#[proofBox0,proofBox16,proofBox32]
def g:=#[tagBox0,tagBox16,tagBox32]
def f:=forestCheck d g
theorem c0:ewT f 0 8:=by decide +kernel
theorem c1:ewT f 8 8:=by decide +kernel
theorem c2:ewT f 16 8:=by decide +kernel
theorem c3:ewT f 24 8:=by decide +kernel
theorem c4:ewT f 32 8:=by decide +kernel
theorem c5:ewT f 40 8:=by decide +kernel
def verifiedGroup:zau:=zax d (forestTags d g) (forest6 c0 c1 c2 c3 c4 c5)
end TinyG12
namespace TinyG13
def proofBox0:ewK:=⟨16,0x6f34582b351249087633960983c170781e00,0x7f6d43030946b1c3448080800180006d4925031301b1cd6880806e0067432b25040d6697bd01a1c080806800674925031345a0812aa0808068004f432b25040d03a0e1b10ccf80808050004f3d251f17051135f8d51980808050004f492503130899c506c0808050004f3d25030f02a6e901f88080500049432b25040d058dab28b080804a00493d251f17051101a1f75080804a00493d25030f20df1f80804a00433d251f17051127d69115a080804400433d25030f07b4e9089e8080440035251713041501839cd133a1808036002f251713041566cec32dc8808030002b251713041507cc8d03e680802c⟩
def proofBox16:ewK:=⟨16,0x76379a4c45b2ad388f3e1a8ae451a8882000,(jx 0x6d430209a2bdff44806edf432b030419ceffafff18c9ff804adf2502130196ffd7ff34804adcb5030d25fdffffff1498ff8044d4251f1704110198ff9bff28803ed425020f2be3ff0f873eb61f171304100ea0ffc3ff01d8ff8026b61713031504e2ffadff798726c87fb50402038fffa2ff83ff0385ffc0fff8c87f3d030901cbff83ff8bff01a4ffa5a4ff00857fb504cff5ffb0ffbdff02f7ffa0ff89b8857f3d030901beffebffb5ff019effa5b8856d4303096789ffe9ff53f8ff89b8837fb504cfdbffbefff7ff02e9ffa5e8837f3d030901b2ffd3ffdfff0198ffa5e8836d43030960c4fffbff50e0ff8998ff)⟩
def proofBox32:ewK:=⟨16,0x582993892449f4e2652d13c8837150741c00,0x102850d801a002501013eb903ee8026001f0101329b03a08020001f011113bb01a0802000130110039d128014002b1f021105a4e93780802c002b1f0201019ebb0d80802c00251f02010ba1e77bc0802600251f02111dbd02c08026001f130210528304c080200017130210389b03b08018002f251f031102e39128808030002b251f031107b3bf6e80802c001f171303100a9ec56c808020007f2b25030204a8a102b080800180007f3d02090283f9018080800180⟩
def tagBox0:ewK:=⟨16,0x1b8d46430160a850260e86c3212058100400,(jx 0x11030d031311040d03131105a1030d031f038212bc1107f5ff0105031f038213ce05980fd7110208080e96030203030303)⟩
def tagBox16:ewK:=⟨16,0x45220f26a2d93088351709c4019090400e00,(jx 0x138510830f7f038210ce1101a1ff96060e6d0c67094f038210ed0d79ed670b4f0749038211bc1177000a4f06490443038211e45e00084f0549034303820dd71f60960311960327010235012f002b03a10d96033a00821400291398170029299813c0139816c04f9811c0110213038218bc1385ae13bc1102)⟩
def tagBox32:ewK:=⟨16,0x5227520833b1bcce602992c8038188982600,(jx 0x2e252d1f9807ed0d2b008208bc0d02292b2825980ced0d2ebb2b2725980ce42f00261f251702cf0896032100820eeb05980eed0d2fae0dbc0d02242f232b980de43200cf0d96032101221f0103030b960324008211e433ae0feb0502192501030310960326fe9115851283038212bc1301b1ff001691148511830390159086bfff00)⟩
def d:=#[proofBox0,proofBox16,proofBox32]
def g:=#[tagBox0,tagBox16,tagBox32]
def f:=forestCheck d g
theorem c0:ewT f 0 8:=by decide +kernel
theorem c1:ewT f 8 8:=by decide +kernel
theorem c2:ewT f 16 8:=by decide +kernel
theorem c3:ewT f 24 8:=by decide +kernel
theorem c4:ewT f 32 8:=by decide +kernel
theorem c5:ewT f 40 8:=by decide +kernel
def verifiedGroup:zau:=zax d (forestTags d g) (forest6 c0 c1 c2 c3 c4 c5)
end TinyG13
namespace TinyG14
def proofBox0:ewK:=⟨16,0x87bf1d2d6612c13a8a3b98ca23f168741c00,0x29b028f021744cedcb559cac08080029c00029b028f3d03061a81e69d2f93808080029c00029b028f7f030519b2eac725dc808080029c00029b028f2b030b0280bea705f2b08080029c00029b028f0197030501fbb9c502ade08080029c000295028f021742a6f99b57d8a080800296000295028f3d03061981c4b32e93c080800296000295028f7f030518bfe3a924f68080800296000295028f2b030b01f3ebc905e2b880800296000295028f0197030501f39e8b02a7b0808002960001c17f43030b14e38dff209ac0808001c20001a37f43030b0e9efd9d1b9d80808001a400019d7f43030b0cf7e0a31a9dc08080019e00674f492b040414a58101e7a0808068004f4943250402058ac30a8c80805000433d3b031407d1970290808044⟩
def proofBox16:ewK:=⟨16,0x813d1ceda67aed5094409b8b6471a8902400,0x4f492b030426bdeb1cf4808050004f432503020bb6b7058680805000494325030201ac8150e0804a00433b0214068dfd0188808044003d3b0214169d0480803e0018a517e9020a02d0fbdcd12d9dbed8808018a60017fb17e9020a19a9a7cb03b7aab0808017fc0017f517e9020a02c88af5e12cc49198808017f60006b705ef02121c87fed90192c6f0808006b800069305ef021219ebb3bd018c93a8808006940005f505ef021217fe9fbb0186e8ac808005f600028f3d1f1311050301cbb59702eac0808002a200028f251f1104026ae7930189e0808002a200028f7f1311040227ccd13a80808002a200028f2b25131105030feab52da8808002a200028f01971311040203878303d0808002a2⟩
def proofBox32:ewK:=⟨16,0x6b3297cb452a5d127a35970983c160701c00,0x19d010511e109f080019e00492b02040189a52ea0804a0043250202019dfd28b08044003b01140fbf0280803c0017e9010a17d7bd01eea4808017ea0005ef011207f3ef16e2808005f000028f011731a5ef28b08080029000028f3d020615b0a715a08080029000028f7f02051396c511808080029000028f2b020b028de502d48080029000028f0197020501af9f0188808002900001d3019d020513b2f310adc08001d40001c1019d020510f3a10efbe08001c20001a3019d02050cdec30cd3c08001a4007f43020b1befbf15a0808001800067492b030404f8af02f2808068⟩
def tagBox0:ewK:=⟨16,0x2a14092451f0e4682c1387c3617098280e00,(jx 0x471311054711a18217004711024711a1821300471102a2131105a211a18216868bff1102a211a18212868bff11026111a12911a14f11a1010213b605c2011311048212ce1102)⟩
def tagBox16:ewK:=⟨16,0x301609a461d8d8642d148903e18088280e00,(jx 0x267820210b6057e00820fbc1158824fae0cbc1162008211ce1102dc019010f74700a83da13d3ba10bfbff3da1672f1f05ba2f1f05c72f1f05010214001d059813001d139816001d1d021d05048212001d1d02)⟩
def tagBox32:ewK:=⟨16,0x6e33d84b55123cf8692b10c60291106c1000,(jx 0x2499239a229103820bc04f01daff0020671f4f980cb6057e924f1d49980bbc1154001c431b3d02900ff744001a18a5ff1917fbff1817f5ff03010310d40518b6fffe06b7ff160693ff1505f5ff03820f002f1f06b9ffbc02a1ff0f9c0a9e038212bc1102a2ff001402a1ff0e9c099e038213ce0502a2ff8b02a1ff0d9c089e038215ce1102a2ffce02a1ff0c9c079e038210ce0502a2ff001002a1ff0b9c9395ff038211ce1102a2ff00820dc035980c00614f980dc029cb9a04910385038213ce0501c3ff00820fb6057e01)⟩
def d:=#[proofBox0,proofBox16,proofBox32]
def g:=#[tagBox0,tagBox16,tagBox32]
def f:=forestCheck d g
theorem c0:ewT f 0 8:=by decide +kernel
theorem c1:ewT f 8 8:=by decide +kernel
theorem c2:ewT f 16 8:=by decide +kernel
theorem c3:ewT f 24 8:=by decide +kernel
theorem c4:ewT f 32 8:=by decide +kernel
theorem c5:ewT f 40 8:=by decide +kernel
def verifiedGroup:zau:=zax d (forestTags d g) (forest6 c0 c1 c2 c3 c4 c5)
end TinyG14
namespace TinyG15
def proofBox0:ewK:=⟨16,0x66b0568a84da3904753416c9a3c170782000,0x4f3d02041892e70687808050004f3d020d0287dd2880805000493d020415c9f105ccf0804a00493d020d01eeeb2580804a00433d02041380fb0592e0804400432b25030303eaa150e0804400433d020d01d5f922808044003d2b25030303b0df49d0803e00494302091cf49f13d480804a004325021325ebb10de8808044002b171303150abbeb01f380802c007f494303090983aae113d48080800180006d494303090bc5e527a880806e004f4325031301f4a0d301dd808080500049432503131aefc51bd080804a002f2b1713041501f8fca55b90808030⟩
def proofBox16:ewK:=⟨16,0x5eab9429a469f8e0622a11c7a34148642000,0x25010303ab268026001f170705030500018ee706c08020001f1d0d070305000ba750802000000e7304801c0017130d0503050003890e801a0017110b0705050001cc8707cc8018001713110705050052a302c480180017130b070505002ef101d880180013110b0705050020a701a280140013110d0703050007e7198014003d010436e909d8803e003d010d049340803e002b25020309cb0198802c00251f1d0d0703060002d2a317e080260017010e05c720801c001713110b0705060004c5811eb08018⟩
def proofBox32:ewK:=⟨16,0x54a79268a3f1ccce5c281107030120601a00,0x17070303002101801800130d03030001b504b01400110705030001a303b012000d0703030025500e001f170703040006ff208020001d0d070304003902c01e0017070503040005b91a801a00130d050304003d01e01a0017110705040019f55180180017130d03040009b12380180013110705040004950dc01400001104ef0cc01400130b0705040002b709801400110b070504000ad128c01200110d070304003d01a01200251d0d070305000dfd5f8026⟩
def tagBox0:ewK:=⟨16,0x36194bc572a9388e401909434170702c1000,(jx 0x1020ed7055cae11e4980bb61f980eb625020106820cbc11980fce11980bd71302047f036d9810b611018aff00024f01499811ce0d55902f01a10e960335b611048211b61103b4ff01110d04110d04de1296033301)⟩
def tagBox16:ewK:=⟨16,0x49228fe773799cc0552510866240b8401000,(jx 0x132bae08bc133d00820ded0d21011225ae0be428f709f71eae080007071c01a10996031b01040409960302111b0103030a96031c0010170104040896031e00cf07e416010f4f0d490b4303820ad70558000e4f0c49094303900df750000a43083d980abc134500820cbc0502008df71f01a10b96031e01)⟩
def tagBox32:ewK:=⟨16,0x5024d0c7938990b251250fc682c0f8480e00,(jx 0x2b1f2919029007f723002819261798040007051a002717251302030304960319ac1321119804e415908df7230120251d1f9806e427921fae08ed0d210082050007071b010404079603021b19ae070007051a0019170103030696031a00cf06e415011c1b181702cf0796031c001a1717130204040696031b001613ae05e415008207bc0502)⟩
def d:=#[proofBox0,proofBox16,proofBox32]
def g:=#[tagBox0,tagBox16,tagBox32]
def f:=forestCheck d g
theorem c0:ewT f 0 8:=by decide +kernel
theorem c1:ewT f 8 8:=by decide +kernel
theorem c2:ewT f 16 8:=by decide +kernel
theorem c3:ewT f 24 8:=by decide +kernel
theorem c4:ewT f 32 8:=by decide +kernel
theorem c5:ewT f 40 8:=by decide +kernel
def verifiedGroup:zau:=zax d (forestTags d g) (forest6 c0 c1 c2 c3 c4 c5)
end TinyG15
namespace TinyG16
def proofBox0:ewK:=⟨16,0x8a3fddad862ac93e8d3d1a0aa42180741a00,(jx 0x9e8e6dca24e0ffcdff49ecffb496ff86e5ffb04f03dec7ffcdffc3ffc7ff08e3ff86ffa5e6ff86e5ff9a83ca12d5ff91ff22eeff89e6ffccb04f03a3d4ffbdfff7ffa1ff088bff94ffa5d4ffcc9a3d03a399ff87ffcbff198dff90ff89d4ffcc9a83ca4eaeffe3ff01a0ffd4ff89d4ff86c7ff9a3d039784fff3ffdfff17d7ffa0ff89c8ffc87f4f030b19fcffb4ff91ff2084ffa5a4ffc8834903a3c0ffa7ff9dff1dd0ffc0fff8c87f3d030b08b0ffa1ffe3ff18e9ffc0fff8c8836d03ad85ffd9ffd3ff0480ffc0fff8008583490397b9ffb6ffa3ff1cc5ffe0ff89b8857f3d030b07adffc0ffddff17f5ffa0ff89b885836d0393e8ffd0ffedff03edffe0ff89b8857f4f030b2785ffa1ff32a5b86d4f492504022efbff26806e)⟩
def proofBox16:ewK:=⟨16,0x7436596bd58a912e8a3e9a8b2471a88c2200,0x19749020616bdbf1790808001980001976d020604ec91039080800198007f4f020b2883bb198080800180007f3d020b15e5c113b080800180004f492503022e811380805000493d02134091ff0f8480804a00433d021338ddd50de880804400432b1d030803b1e75dc08044003d2b1d030802fb9955a0803e0016a91691020a13c4bbc102fca3a8808016aa0016a31691020a50abf50c9ef0808016a40004e52b1f030512d7a4935debb0808004f20004eb04e5021602fa97db0efee0808004ec0002ef02b9021803a387db20cf9c808002f00002cb02b9021801ebbfe71db6e3808002cc00029b028f6d030526a4e34bb88080029c⟩
def proofBox32:ewK:=⟨16,0x652f964a74da410a773496c9c3e168741c00,0x3d010207877c803e0001a3010512df0aa08001a400493d02020386ff47d8804a004925020204eb0198804a00433d020202dcd541f08044003d0113019e871a80803e002b1d0208098d01b0802c001691010a01d1d91184808016920004e5011626e3cf5ff8808004e60002b90118058cd50baca08002ba00028f6d020520d922808002900001d301a3020514d2cd10fd808001d40001c74f020606b2d2bb04f180808001c80001c101a3020512819f0fc4c08001c20001c13d02060caca90f94808001c20001c1019702056ab161808001c2⟩
def tagBox0:ewK:=⟨16,0x2912c883d1c8c852220f068260f058100400,(jx 0x8210868bff1102010516fe05980f00611702010417003505026135a18210006135020103130061a1efff820217002905022925a1291fa1010214002905024f25a14f1fa1010213c005cb031303)⟩
def tagBox16:ewK:=⟨16,0x421d0c854249087634168a0481b088300e00,(jx 0x79104859812b60501bfff000591028502cf12e401c0ff000891829dff02cf15e401b9ff849103859812d70501a4ff906dae0ebc137d008210b60d9811ce0d980dce0b980cd70b020b95ff6da16d17a18212008f02b3ff020102130002b3ffa18aff829dff25170585532505821100471102)⟩
def tagBox32:ewK:=⟨16,0x61acd58a14d23500702f9387c37138802000,(jx 0x2d492b439809d71f4aac99229a980c00292901ddff00820ab61f021b4fae0abc136900820bd711021a491943980fed0d4a9f43173d980beb0b47001616a9ff1516a3ff9810006d0516d1ff001404f1ff1304ebff98110002b3ff0504f2ff8bd8118a980c00852502f2ff00109c0f9e980fce1102a2ff00820e003529020ea90c9902040415e401e9ff00820d006129020b9909b0981000610501d8ffeda90a99980e00616101eeff00)⟩
def d:=#[proofBox0,proofBox16,proofBox32]
def g:=#[tagBox0,tagBox16,tagBox32]
def f:=forestCheck d g
theorem c0:ewT f 0 8:=by decide +kernel
theorem c1:ewT f 8 8:=by decide +kernel
theorem c2:ewT f 16 8:=by decide +kernel
theorem c3:ewT f 24 8:=by decide +kernel
theorem c4:ewT f 32 8:=by decide +kernel
theorem c5:ewT f 40 8:=by decide +kernel
def verifiedGroup:zau:=zax d (forestTags d g) (forest6 c0 c1 c2 c3 c4 c5)
end TinyG16
namespace TinyG17
def proofBox0:ewK:=⟨16,0x823d1c2ce5e2ad30853897c9a3f178782000,0x3a5039943030562d7c708fcfb808003a600038d02f5020c22a18d69dc8080038e00028f01e53d030610ffb5e32697c0808002900001e501d37f03050287bf9104e1c0808001e60001e501d30197030516c6c3268c808001e60001d301c72b0309189c891ac0808001d40001c101a32b030902e3bfe703f190808001c20001a3019d2b030901e480eb0394f0808001a400019d01972b2504020482ed8503bdce8080019e0001977f4f03090fd8ceff09c08080800198007f67432b040401b7d59b02d48080800180006d1f1703050fb1a507d080807a00674f25031304d782b702d28080806800674f2b25040d01aef7b101be80808068004f491f030f20b3ed2580808050004f49251f1705113ecbf31980808050⟩
def proofBox16:ewK:=⟨16,0x69b116aa74d22cf86c2f14888361486c1c00,(jx 0xee010c1681ff22b4f6ff86e5ff3d020610c1ffedff11fcff89e6ffcc7fcb0d94ffb1ff0da0ff89d4ffcc83cb7aa3ff6a89d4ff86c7fff50918b3ff1089c8ffc8f50903c5ffa7ff02c8fff80085f50903abff99ff02bcff89b883b503cbcaff89ff02e9ff89e87f4f0209148affd9ff08a5c96d1f020f0290ff8fff58806e0067432b0304048fffe5ff02d4ff8068c0b5030d33cbfffbff17e0fffac025021309edffb1ff03e050df3d2b03041396ffd1ff16b3ff874adf1f020f05e6ff8fff02a8ff804adf251f17041101a6ff9dff28804a)⟩
def proofBox32:ewK:=⟨16,0x59aa93c92431e8da652b9247e34148701e00,0xd0b05030001d303f80e000d0b0703002f600e001f0b0703040002d310802000130d0b05040005bd0fe01400110d0b050400188b46f01200110d0b07040005bf0dc012002b1f0b0703050008f340802c002b01032f04802c00251f0b0703050051ff04e080260013110d0b0705005aed028e8014004301043e970ad0804400432b020314cd02908044003d2b020312b301f8803e004f4302041be09906d2808050004943020418eb8f0692a0804a0003994302050187fb02dcc080039a⟩
def tagBox0:ewK:=⟨16,0x31168ac4f24104743316094441b098281000,(jx 0x99291105821086c7ff11021711a182140035179810003517981400353598120061299812c0290201020fc013981bbc13021105048212d43d02cf16ed0d7fae16bc05018cff012503cf15e45801)⟩
def tagBox16:ewK:=⟨16,0x56a8126863c9b0be52228e85c230c0581600,(jx 0xef0ae0fce11039dffed8e820210fe050291ff8da9ae130035358eeba9ae0f00353501e8ff000a9901008b9086fdff00099aae11002929ba000891ae10c04f9a00078501cf0ebc13019fff848301901890869aff000479ae11eb0b7a00057fae10ce05018fff000267ae13bc057e9667ae13ed0d720002884fae11b6256b904fae11e45300)⟩
def tagBox32:ewK:=⟨16,0x4720cec6e3316ca6461f0dc54230e0501a00,(jx 0x2c132b110201020300070315bb11ae0596031300292b272502900bf72e86cb000703158204040007031301261301030306960314f70df72e012443233d029009f74400820cbc132882030800050302224f2149980bce055a00820bce11980ad71f0201020fce0561ae0cb611020fd5ae0d00291103c0ff00)⟩
def d:=#[proofBox0,proofBox16,proofBox32]
def g:=#[tagBox0,tagBox16,tagBox32]
def f:=forestCheck d g
theorem c0:ewT f 0 8:=by decide +kernel
theorem c1:ewT f 8 8:=by decide +kernel
theorem c2:ewT f 16 8:=by decide +kernel
theorem c3:ewT f 24 8:=by decide +kernel
theorem c4:ewT f 32 8:=by decide +kernel
theorem c5:ewT f 40 8:=by decide +kernel
def verifiedGroup:zau:=zax d (forestTags d g) (forest6 c0 c1 c2 c3 c4 c5)
end TinyG17
namespace TinyG18
def proofBox0:ewK:=⟨16,0x6f3458cba56279208139994ae4a1b8942600,0x2f2b02085bfb0b808030002b2517031101c4bd1bc0802c002513021536db05888026001f1d02150bf1fd79c080200017fb010a01eb9312b8808017fc0005c5011201b9c104a6a08005c6000595011206bf951485a08005960003cf43020506c9b10fb4808003d0007f6d020b06b3b3039080800180007f6d020902fb81018080800180004f4925030d28afb70bf0808050002b25130315019afb14a0802c0018a517fb020a1a97c4bf03bffcd0808018a60005dd05c502120480899d18d3abc08005de0005a1059502120e8cedb569c3d2c08005a20003e703cf43030509cd99b73adea0808003e8⟩
def proofBox16:ewK:=⟨16,0x4fa591a833c9b8ca5726908702e1205c1600,0x25011101a30a80260017010101f108801c0017011014bd6c80180049010445c50bc8804a0043010207f901888044002b2502112ce103b8802c002b010807df58802c002b25130b07030600078150802c002517021106b7508026001d17021061950588801e001d011540e303e6801e006d010b09cd0390806e006d010903ff0180806e004f4902041fadcb079d808050004943020203bc814ed0804a004925020d60991380804a⟩
def proofBox32:ewK:=⟨16,0x542792a8a409e0d8602a9247a311286c1a00,(jx 0x170d0303004b01e0ff18bc0b0303003101a0ff14bc070503b66014ce0b050300029fff0588ff12ce07030300275012eb05030396080cd70d07030486b9ff0880ff20bc0b05030486d5ff06c0ff1afe0d050304007f03c0ff1afe0b070504000f97ff3680ff18fe130705040005f3ff1280ff18bc110b05040007c1ff14a0ff14bc11070304000595ff0cc0ff14ed0b050304d7700eb61f0d07ca002dbdff02b0fffbb6130b07ca0002a1ff14fb)⟩
def tagBox0:ewK:=⟨16,0x421f0e2692e13c8234158883614078280800,(jx 0x820eeb0b37ae0deb053401042b0104040a96032ce40d960322010318a5ffae11003b0518b6ff00cbddffae0c00471f05deff8605a1ffae0c008a1f05b2ff9003e7ffae10001d110485ff00cf12e4018cff019015908683ffae12bc050204040c960302a83ba1d8471f0502d1ff8a1f053d1d1105)⟩
def tagBox16:ewK:=⟨16,0x4922d00753518cb050228f464260d0481600,(jx 0x1a2bae08e42df70af702161d0103030996031f8b4fae0ab60551ce49ae0ace114b00820aeb05020f2fae0aeb0b3500820be435010e2bae0be43a0004040a96031f010c1f01a10896032100077f01cf0be40188ff847f01900e908682ff86020eb60551ae0bb611cb4fae0ebc135300)⟩
def tagBox32:ewK:=⟨16,0x45a00ea6a2f95092411d0bc50210d0481600,(jx 0x2719ae050007071a002819ae05e41bb617ae05960318ac1301040403960314002313ae04e41400220d019003f71900212501900af72a008206ed0d1bae06000707021e1b0103030896031c00cf08960302040405960302cf06e498040007071bae0bbc1302182bae09e43300)⟩
def d:=#[proofBox0,proofBox16,proofBox32]
def g:=#[tagBox0,tagBox16,tagBox32]
def f:=forestCheck d g
theorem c0:ewT f 0 8:=by decide +kernel
theorem c1:ewT f 8 8:=by decide +kernel
theorem c2:ewT f 16 8:=by decide +kernel
theorem c3:ewT f 24 8:=by decide +kernel
theorem c4:ewT f 32 8:=by decide +kernel
theorem c5:ewT f 40 8:=by decide +kernel
def verifiedGroup:zau:=zax d (forestTags d g) (forest6 c0 c1 c2 c3 c4 c5)
end TinyG18
namespace TinyG19
def proofBox0:ewK:=⟨16,0x693156ca74c22cfa6f3094c8a37150701c00,0x2b1f170311169aa503b880802c0016a3010a58e10798808016a40014ef010a13c0fb01d0e0808014f00013fd010a129fe101c7ec808013fe0010f1010a0defe501a8f4808010f200078b010a02c746f88080078c0005a1011206d7a114b3e08005a2002b1f020507fe9713c8808004f20002cb011805d49f0bffc08002cc0001e5011707df8106ea808001e60001e5019702051bd117808001e60001c101171dd1e11ce6808001c200019d4f020b59df328080019e007f4302094bb8d922808080018000673d2b030403a79b02b680806800672b25030d0687ff02b0808068⟩
def proofBox16:ewK:=⟨16,0x52a6518823c9c0c85a2790c6e2c108501400,0x1d070503040001b706c01e0017130503040004890d801a002b130b0703050004d728802c004f01044cf30cc08050004f010201f9208050002f010802f1208030002b1702110194bb0de0802c002b010e0fb301d0802c001f011502dfe514a080200001c1010517d50c908001c200019701066dc7288080019800672b020411b705808068004f25020227fd09c08050003d1f1703110193ad1480803e003d010f31a507e0803e003d011407e90180803e⟩
def proofBox32:ewK:=⟨13,0x7436190b854248fc6a2b100541800,(jx 0xd0184070efe030200071018ce0502d73612ed0b02003b540eed0302002f460ed7070303868bff0480ff200007050303006d03a0ff1afe130303007502c0ff18bc0b05030041ef14ce0d05030002ddff05f4ff12ed0b03038695ff0298ff0eed050303eb1c0eb60b07030496a1ff13fb)⟩
def tagBox0:ewK:=⟨16,0x3e1ccd25f2e96ca2461e8d056220c8401000,(jx 0x8211eb053dae11fe0516a6ffae1386a7ff0514f3ffae1000be051480ff0104a306820c0002d1ff1f05a6ffae11008f8f04f6ffae0d00532502e7ffae0ffe1301f0ffae0efe17028dffae0f00611301c3ff01cf0fe401a2ffae16ce110192ffae0fd7057eae12bc137601)⟩
def tagBox16:ewK:=⟨16,0x3c9c8d4622d14894421d0c450200c0401000,(jx 0x8206ed0d1fae07ed0d980ae43101cf0de46701008df75501008df73aae0ceb052eae0bed0d3d0104040c960323ae0b00616101c8ffae11e40199ffae0ee47eae0dbc1365ae10e43fae0cd71f3f01900ef74301)⟩
def tagBox32:ewK:=⟨13,0x662f1589c461f0cc50200c0401000,(jx 0x829007070f019004f71901030301960313ae020007030f82820007050f019009f721011f1dae05ed0d1f9219ae06e41a00cf0496031582030200070313ae0300070510ae0200070717ae07bc132701)⟩
def d:=#[proofBox0,proofBox16,proofBox32]
def g:=#[tagBox0,tagBox16,tagBox32]
def f:=forestCheck d g
theorem c0:ewT f 0 8:=by decide +kernel
theorem c1:ewT f 8 8:=by decide +kernel
theorem c2:ewT f 16 8:=by decide +kernel
theorem c3:ewT f 24 8:=by decide +kernel
theorem c4:ewT f 32 8:=by decide +kernel
theorem c5:ewT f 40 8:=by decide +kernel
def verifiedGroup:zau:=zax d (forestTags d g) (forest6 c0 c1 c2 c3 c4 c5)
end TinyG19
namespace PacketRouter
def ze9:Array zau:=#[TinyG2.verifiedGroup,TinyG3.verifiedGroup,TinyG4.verifiedGroup,TinyG5.verifiedGroup,TinyG6.verifiedGroup,TinyG7.verifiedGroup,TinyG8.verifiedGroup,TinyG9.verifiedGroup,TinyG10.verifiedGroup,TinyG11.verifiedGroup,TinyG12.verifiedGroup,TinyG13.verifiedGroup,TinyG14.verifiedGroup,TinyG15.verifiedGroup,TinyG16.verifiedGroup,TinyG17.verifiedGroup,TinyG18.verifiedGroup,TinyG19.verifiedGroup]
def zjo (p:EW.zam) : zbV:=
  ⟨⟨4,p.row.x,p.row.a,p.row.b,p.row.old,[]⟩,
    fun xs h => False.elim (p.cover xs h)⟩
def zkv (j:Nat):Option zbV:=
  ((EW.ziX ++ EW.zki)[j]?).map zjo
theorem zkq:([3,7,11,13,19,31,67,163] : List Nat).toFinset=({3,7,11,13,19,31,67,163} : Finset Nat):=by decide +kernel
theorem zkp:([3,7,11,13,19,31,37,2713] : List Nat).toFinset=({3,7,11,13,19,31,37,2713} : Finset Nat):=by decide +kernel
theorem zko:([3,7,11,13,19,31,67,157] : List Nat).toFinset=({3,7,11,13,19,31,67,157} : Finset Nat):=by decide +kernel
theorem zkn:([3,7,11,13,19,37,79,109] : List Nat).toFinset=(zdb:Finset Nat):=by decide +kernel
theorem zkm:([3,7,11,13,19,31,37,919] : List Nat).toFinset=(zbt:Finset Nat):=by decide +kernel
def eTop0:zbV:=⟨⟨4,164,919843067,913571840,[3,7,11,13,19,31,67,163],[]⟩,fun xs h => False.elim (zg3 xs (by
    change zaa 4 164 919843067 913571840 ([3,7,11,13,19,31,67,163] : List Nat).toFinset xs at h
    rw [zkq] at h
    exact h))⟩
def eTop1:zbV:=⟨⟨4,2714,444988973,444661760,[3,7,11,13,19,31,37,2713],[]⟩,fun xs h => False.elim (zg2 xs (by
    change zaa 4 2714 444988973 444661760 ([3,7,11,13,19,31,37,2713] : List Nat).toFinset xs at h
    rw [zkp] at h
    exact h))⟩
def eTop2:zbV:=⟨⟨4,158,885983813,880148480,[3,7,11,13,19,31,67,157],[]⟩,fun xs h => False.elim (zg1 xs (by
    change zaa 4 158 885983813 880148480 ([3,7,11,13,19,31,67,157] : List Nat).toFinset xs at h
    rw [zko] at h
    exact h))⟩
def ziY:Array zbV:=#[eTop0,eTop1,eTop2,⟨⟨4,110,4141891,4096000,zdp,[8051261440000]⟩,fun xs h => zd5 xs (by
    change zaa 4 110 4141891 4096000 ([3,7,11,13,19,37,79,109] : List Nat).toFinset xs at h
    rw [zkn] at h
    exact h)⟩]
def zde:KeyAndOut:=⟨4,920,150735299,150732800,[3,7,11,13,19,31,37,919],[]⟩
theorem zjr:zb3 zde.proofView.1 zde.out:=by
  intro xs h
  exact False.elim (zkI xs (by
    change zaa 4 920 150735299 150732800 ([3,7,11,13,19,31,37,919] : List Nat).toFinset xs at h
    rw [zkm] at h
    exact h))
inductive zbk where
  | split:Nat→zbk
  | direct:Nat→Nat→zbk
  | mixed:Nat→zbk
  | capacity:Nat→zbk
  | special:Nat→zbk
  | heavy:zbk
def zkL:Array (Nat × Nat):=#[(16,0x16f60021660055e87755e75b053f5e664972805c01c612),(16,0x11400664b02808c1065750356d603b64a5e972b72a0180e1),(16,0x7777e10836d715b5ec72d0297e005804e00000301572c776),(16,0x7e401611106b6147e30db00704f03d08061303766f72e7e2),(16,0x5f04c05e7e583183001903200909b0ee0250980d50216d8),(16,0x6da08d05603304b02a3030266d90887e672f05200461500e),(16,0x4500c01464c0128327bd7617bc03e0627e7731042091730),(16,0x470c701f7bf04401d7be7e86db64d1160710600f10cd07c),(16,0x5112c30212410050e00f03464f0e07e905713614464e833),(16,0x67116712e30012b1126dc01b03902b7ea0651510b0121670),(16,0xa0430736167eb12910f8347c16dd0940d613a01a0777c0),(16,0x17483515414b0ef17114f7ed0900c81310130767ec6de7c3),(16,0x7670270920d17660507657c514d0bd7ee8366df05304d05d),(16,0x11d15206f10e16215f01700b0a011a58014c13f09f769768),(16,0x14915510a07f06911b08608912a14713201e0200ce14a5b6),(16,0x3f83767304a13c7061700381027c670502e117672139055),(16,0x17305a15008f5b706d09a1590700497ef02402c02d041617),(16,0x751486a104808b04016f13506714e0541387f007b03a169),(16,0x10c07a05b02212212712d08706c11080807810d02f16b160),(16,0x7c702301006370706e6a213706400815a06600d115079011),(16,0x10415315876a04610780a1688391268091330318380616a3),(16,0xe30e70ea0ed0ec0e90e80f040013483a12512012f14111f),(16,0x8a0e40930c409c0e50e60ab0b80be0cb0ca0eb0d90dc0df),(16,0xd80b50da0b20ae0cf0dd0a50a309e0bc0de0960950e20d3),(16,0xba0bf0c00c20d20c60a90c50c30d70c10d40bb0d00b90b7),(16,0xa10970a20a40a683b0a70a80aa0af0b10b30b40c90b60cc),(16,0x5908508e03003603c06808409917707408108209d0ac0ad),(16,0x11317215716a06a16c07230114610107d07e83d11c15d83c),(16,0x5b867423922c21611e80b11876b15e12810914283e7c8164),(16,0x5ef23154824e70a23f2447c924a22b22224725080d22422f),(16,0x13b22d70d7ca84223670c24884124f17584023e76c70b83f),(16,0x76e6a681010524b7cc23d16e14324322976d23223816d24c),(16,0x24522e81481324923484470e1302426a723584323024d23c),(16,0x23b81522022724670f21415c1198467ce76f8452416a813e),(16,0x84858f81923758e2236aa81722823a58d84722121b24021f),(16,0x23373b21084c84b16181c1451037f581b7857cf78484a849),(16,0x22614084d7f878f82081f67c73c2255bf21d21c22a81d219),(16,0x52f85010b7fd82979a16573f55b82652e21a79321579220e),(16,0x82c79d13d82b7ff85267f7fe79c61f2188512116af21e82a),(16,0x21785716385612310885582f79f79e55f82e85482d156853),(16,0x85b20417685a85985820020b20320520820221220720a20f),(7,0x20d85c20120620920c213)]
def zjh (v:Nat) : zbk:=
  if v<256 then .mixed v else
  if v<512 then .capacity (v-256) else
  if v<768 then .split (v-512) else
  if v<1024 then .special (v-768) else
  if v<1280 then .heavy else
  .direct ((v-1280)/48) ((v-1280)%48)
def zku (i:Nat) : Option zbk:=do
  let (n,w) ← zkL[i/16]?
  if i%16<n then some (zjh ((w >>> (12*(i%16))) % 4096)) else none
def zbn (raw:KeyAndOut) (i:Nat) : zbk→Bool
  | .split j => (UpperShort.zel[j]?).elim false (fun d => (d.i == i) && (raw.r == d.row.r+2))
  | .direct g j => (ze9[g]?).elim false (fun c =>
      (c.read j).elim false (zcA raw))
  | .mixed j => (zkv j).elim false (fun c => zcA raw c.row)
  | .capacity j => (za6[j]?).elim false (fun c => zcA raw (zoh c))
  | .special j => (ziY[j]?).elim false (fun c => zcA raw c.row)
  | .heavy => zcA raw zde
theorem zg0 {raw:KeyAndOut} {i:Nat} {tag:zbk}
    (hr:UpperShort.zaC i=some raw) (hh:zbn raw i tag=true) :
    zaR (za1 UpperShort.zaC) i raw.proofView.1 raw.out:=by
  cases tag with
  | split j =>
    cases ht:UpperShort.zel[j]? with
    | none => simp [zbn,ht] at hh
    | some t =>
      have h:((t.i == i) && (raw.r == t.row.r+2))=true:=by
        simpa only [zbn,ht,Option.elim] using hh
      obtain ⟨hi0,hrank0⟩:=Bool.and_eq_true_iff.mp h
      have hi:t.i=i:=beq_iff_eq.mp hi0
      have hrank:raw.proofView.1.r=(t.row.r+1)+1:=beq_iff_eq.mp hrank0
      obtain ⟨u0,hu,hhead,hl⟩:=UpperShort.zdG t (List.mem_of_getElem? ht)
      have hr' : UpperShort.zaC i=some raw:=hr
      rw [hi,hr'] at hu
      have he:=Option.some.inj hu
      subst u0
      rw [hi] at hl
      refine .split (t.row.r+1) t.edges hrank ?_ hl
      intro y xs hv
      exact hhead (by simpa only [hrank] using hv)
  | direct g j =>
    cases ht:ze9[g]? with
    | none => simp [zbn,ht] at hh
    | some c =>
      cases hrow:c.read j with
      | none => simp [zbn,ht,hrow] at hh
      | some row =>
        have hc:zcA raw row=true:=by simpa only [zbn,ht,hrow,Option.elim] using hh
        exact .leaf (zbZ hc (c.proof j row hrow))
  | mixed j =>
    cases ht:zkv j with
    | none => simp [zbn,ht] at hh
    | some c =>
      have hc:zcA raw c.row=true:=by simpa only [zbn,ht,Option.elim] using hh
      exact .leaf (zbZ hc c.proof)
  | capacity j =>
    cases ht:za6[j]? with
    | none => simp [zbn,ht] at hh
    | some c =>
      have hc:zcA raw (zoh c)=true:=by simpa only [zbn,ht,Option.elim] using hh
      exact .leaf (zbZ hc (asCap c (List.mem_of_getElem? ht)).proof)
  | special j =>
    cases ht:ziY[j]? with
    | none => simp [zbn,ht] at hh
    | some c =>
      have hc:zcA raw c.row=true:=by simpa only [zbn,ht,Option.elim] using hh
      exact .leaf (zbZ hc c.proof)
  | heavy =>
    have he:zcA raw zde=true:=by simpa only [zbn] using hh
    exact .leaf (zbZ he zjr)
def zad (i:Nat) : Bool:=
  match UpperShort.zaC i with
  | none => true
  | some raw => (zku i).elim false (zbn raw i)
theorem zao {i m n:Nat}
    (a:(List.range' i m).all zad=true)
    (b:(List.range' (i+m) n).all zad=true) :
    (List.range' i (m+n)).all zad=true:=by
  simp only [← List.range'_append_1,List.all_append,a,b,Bool.and_self]
theorem zjS:(List.range' 0 8).all zad=true:=by decide +kernel
theorem zjR:(List.range' 8 8).all zad=true:=by decide +kernel
theorem zjF:(List.range' 16 8).all zad=true:=by decide +kernel
theorem zjE:(List.range' 24 8).all zad=true:=by decide +kernel
theorem zjD:(List.range' 32 8).all zad=true:=by decide +kernel
theorem zjC:(List.range' 40 8).all zad=true:=by decide +kernel
theorem zjB:(List.range' 48 8).all zad=true:=by decide +kernel
theorem zjA:(List.range' 56 8).all zad=true:=by decide +kernel
theorem zjz:(List.range' 64 8).all zad=true:=by decide +kernel
theorem zjy:(List.range' 72 8).all zad=true:=by decide +kernel
theorem zjx:(List.range' 80 8).all zad=true:=by decide +kernel
theorem zjw:(List.range' 88 8).all zad=true:=by decide +kernel
theorem zjv:(List.range' 96 8).all zad=true:=by decide +kernel
theorem zis:(List.range' 104 8).all zad=true:=by decide +kernel
theorem zir:(List.range' 112 8).all zad=true:=by decide +kernel
theorem ziq:(List.range' 120 8).all zad=true:=by decide +kernel
theorem zip:(List.range' 128 8).all zad=true:=by decide +kernel
theorem zio:(List.range' 136 8).all zad=true:=by decide +kernel
theorem zin:(List.range' 144 8).all zad=true:=by decide +kernel
theorem zim:(List.range' 152 8).all zad=true:=by decide +kernel
theorem zil:(List.range' 160 8).all zad=true:=by decide +kernel
theorem zik:(List.range' 168 8).all zad=true:=by decide +kernel
theorem zij:(List.range' 176 8).all zad=true:=by decide +kernel
theorem zii:(List.range' 184 8).all zad=true:=by decide +kernel
theorem zih:(List.range' 192 8).all zad=true:=by decide +kernel
theorem zig:(List.range' 200 8).all zad=true:=by decide +kernel
theorem zif:(List.range' 208 8).all zad=true:=by decide +kernel
theorem zie:(List.range' 216 8).all zad=true:=by decide +kernel
theorem zid:(List.range' 224 8).all zad=true:=by decide +kernel
theorem zic:(List.range' 232 8).all zad=true:=by decide +kernel
theorem zib:(List.range' 240 8).all zad=true:=by decide +kernel
theorem zia:(List.range' 248 8).all zad=true:=by decide +kernel
theorem zh9:(List.range' 256 8).all zad=true:=by decide +kernel
theorem zh8:(List.range' 264 8).all zad=true:=by decide +kernel
theorem zh7:(List.range' 272 8).all zad=true:=by decide +kernel
theorem zh6:(List.range' 280 8).all zad=true:=by decide +kernel
theorem zh5:(List.range' 288 8).all zad=true:=by decide +kernel
theorem zh4:(List.range' 296 8).all zad=true:=by decide +kernel
theorem zh3:(List.range' 304 8).all zad=true:=by decide +kernel
theorem zh2:(List.range' 312 8).all zad=true:=by decide +kernel
theorem zh1:(List.range' 320 8).all zad=true:=by decide +kernel
theorem zh0:(List.range' 328 8).all zad=true:=by decide +kernel
theorem zhZ:(List.range' 336 8).all zad=true:=by decide +kernel
theorem zhY:(List.range' 344 8).all zad=true:=by decide +kernel
theorem zhX:(List.range' 352 8).all zad=true:=by decide +kernel
theorem zhW:(List.range' 360 8).all zad=true:=by decide +kernel
theorem zhV:(List.range' 368 8).all zad=true:=by decide +kernel
theorem zhU:(List.range' 376 8).all zad=true:=by decide +kernel
theorem zhT:(List.range' 384 8).all zad=true:=by decide +kernel
theorem zhS:(List.range' 392 8).all zad=true:=by decide +kernel
theorem zhR:(List.range' 400 8).all zad=true:=by decide +kernel
theorem zhQ:(List.range' 408 8).all zad=true:=by decide +kernel
theorem zhP:(List.range' 416 8).all zad=true:=by decide +kernel
theorem zhO:(List.range' 424 8).all zad=true:=by decide +kernel
theorem zhN:(List.range' 432 8).all zad=true:=by decide +kernel
theorem zhM:(List.range' 440 8).all zad=true:=by decide +kernel
theorem zhL:(List.range' 448 8).all zad=true:=by decide +kernel
theorem zhK:(List.range' 456 8).all zad=true:=by decide +kernel
theorem zhJ:(List.range' 464 8).all zad=true:=by decide +kernel
theorem zhI:(List.range' 472 8).all zad=true:=by decide +kernel
theorem zhH:(List.range' 480 8).all zad=true:=by decide +kernel
theorem zhG:(List.range' 488 8).all zad=true:=by decide +kernel
theorem zhF:(List.range' 496 8).all zad=true:=by decide +kernel
theorem zhE:(List.range' 504 8).all zad=true:=by decide +kernel
theorem zhD:(List.range' 512 8).all zad=true:=by decide +kernel
theorem zhC:(List.range' 520 8).all zad=true:=by decide +kernel
theorem zhB:(List.range' 528 8).all zad=true:=by decide +kernel
theorem zhA:(List.range' 536 8).all zad=true:=by decide +kernel
theorem zhz:(List.range' 544 8).all zad=true:=by decide +kernel
theorem zhy:(List.range' 552 8).all zad=true:=by decide +kernel
theorem zhx:(List.range' 560 8).all zad=true:=by decide +kernel
theorem zhw:(List.range' 568 8).all zad=true:=by decide +kernel
theorem zhv:(List.range' 576 8).all zad=true:=by decide +kernel
theorem zhu:(List.range' 584 8).all zad=true:=by decide +kernel
theorem zht:(List.range' 592 8).all zad=true:=by decide +kernel
theorem zhs:(List.range' 600 8).all zad=true:=by decide +kernel
theorem zhr:(List.range' 608 8).all zad=true:=by decide +kernel
theorem zhq:(List.range' 616 8).all zad=true:=by decide +kernel
theorem zhp:(List.range' 624 8).all zad=true:=by decide +kernel
theorem zho:(List.range' 632 8).all zad=true:=by decide +kernel
theorem zhn:(List.range' 640 8).all zad=true:=by decide +kernel
theorem zhm:(List.range' 648 8).all zad=true:=by decide +kernel
theorem zhl:(List.range' 656 8).all zad=true:=by decide +kernel
theorem zhk:(List.range' 664 8).all zad=true:=by decide +kernel
theorem zep:(List.range (UpperShort.zjq.size*16)).all zad=true:=by
  rw [List.range_eq_range']
  exact (zao (i:=0) (m:=336) (n:=336) (zao (i:=0) (m:=168) (n:=168) (zao (i:=0) (m:=80) (n:=88) (zao (i:=0) (m:=40) (n:=40) (zao (i:=0) (m:=16) (n:=24) (zao (i:=0) (m:=8) (n:=8) zjS zjR) (zao (i:=16) (m:=8) (n:=16) zjF (zao (i:=24) (m:=8) (n:=8) zjE zjD))) (zao (i:=40) (m:=16) (n:=24) (zao (i:=40) (m:=8) (n:=8) zjC zjB) (zao (i:=56) (m:=8) (n:=16) zjA (zao (i:=64) (m:=8) (n:=8) zjz zjy)))) (zao (i:=80) (m:=40) (n:=48) (zao (i:=80) (m:=16) (n:=24) (zao (i:=80) (m:=8) (n:=8) zjx zjw) (zao (i:=96) (m:=8) (n:=16) zjv (zao (i:=104) (m:=8) (n:=8) zis zir))) (zao (i:=120) (m:=24) (n:=24) (zao (i:=120) (m:=8) (n:=16) ziq (zao (i:=128) (m:=8) (n:=8) zip zio)) (zao (i:=144) (m:=8) (n:=16) zin (zao (i:=152) (m:=8) (n:=8) zim zil))))) (zao (i:=168) (m:=80) (n:=88) (zao (i:=168) (m:=40) (n:=40) (zao (i:=168) (m:=16) (n:=24) (zao (i:=168) (m:=8) (n:=8) zik zij) (zao (i:=184) (m:=8) (n:=16) zii (zao (i:=192) (m:=8) (n:=8) zih zig))) (zao (i:=208) (m:=16) (n:=24) (zao (i:=208) (m:=8) (n:=8) zif zie) (zao (i:=224) (m:=8) (n:=16) zid (zao (i:=232) (m:=8) (n:=8) zic zib)))) (zao (i:=248) (m:=40) (n:=48) (zao (i:=248) (m:=16) (n:=24) (zao (i:=248) (m:=8) (n:=8) zia zh9) (zao (i:=264) (m:=8) (n:=16) zh8 (zao (i:=272) (m:=8) (n:=8) zh7 zh6))) (zao (i:=288) (m:=24) (n:=24) (zao (i:=288) (m:=8) (n:=16) zh5 (zao (i:=296) (m:=8) (n:=8) zh4 zh3)) (zao (i:=312) (m:=8) (n:=16) zh2 (zao (i:=320) (m:=8) (n:=8) zh1 zh0)))))) (zao (i:=336) (m:=168) (n:=168) (zao (i:=336) (m:=80) (n:=88) (zao (i:=336) (m:=40) (n:=40) (zao (i:=336) (m:=16) (n:=24) (zao (i:=336) (m:=8) (n:=8) zhZ zhY) (zao (i:=352) (m:=8) (n:=16) zhX (zao (i:=360) (m:=8) (n:=8) zhW zhV))) (zao (i:=376) (m:=16) (n:=24) (zao (i:=376) (m:=8) (n:=8) zhU zhT) (zao (i:=392) (m:=8) (n:=16) zhS (zao (i:=400) (m:=8) (n:=8) zhR zhQ)))) (zao (i:=416) (m:=40) (n:=48) (zao (i:=416) (m:=16) (n:=24) (zao (i:=416) (m:=8) (n:=8) zhP zhO) (zao (i:=432) (m:=8) (n:=16) zhN (zao (i:=440) (m:=8) (n:=8) zhM zhL))) (zao (i:=456) (m:=24) (n:=24) (zao (i:=456) (m:=8) (n:=16) zhK (zao (i:=464) (m:=8) (n:=8) zhJ zhI)) (zao (i:=480) (m:=8) (n:=16) zhH (zao (i:=488) (m:=8) (n:=8) zhG zhF))))) (zao (i:=504) (m:=80) (n:=88) (zao (i:=504) (m:=40) (n:=40) (zao (i:=504) (m:=16) (n:=24) (zao (i:=504) (m:=8) (n:=8) zhE zhD) (zao (i:=520) (m:=8) (n:=16) zhC (zao (i:=528) (m:=8) (n:=8) zhB zhA))) (zao (i:=544) (m:=16) (n:=24) (zao (i:=544) (m:=8) (n:=8) zhz zhy) (zao (i:=560) (m:=8) (n:=16) zhx (zao (i:=568) (m:=8) (n:=8) zhw zhv)))) (zao (i:=584) (m:=40) (n:=48) (zao (i:=584) (m:=16) (n:=24) (zao (i:=584) (m:=8) (n:=8) zhu zht) (zao (i:=600) (m:=8) (n:=16) zhs (zao (i:=608) (m:=8) (n:=8) zhr zhq))) (zao (i:=624) (m:=24) (n:=24) (zao (i:=624) (m:=8) (n:=16) zhp (zao (i:=632) (m:=8) (n:=8) zho zhn)) (zao (i:=648) (m:=8) (n:=16) zhm (zao (i:=656) (m:=8) (n:=8) zhl zhk)))))))
theorem zmb
    (i:Nat) (k:CoverageKey) (v:List Nat)
    (hi:za1 UpperShort.zaC i=some (k,v)) : zaR (za1 UpperShort.zaC) i k v:=by
  unfold za1 at hi
  cases hr:UpperShort.zaC i with
  | none => simp [hr] at hi
  | some raw =>
    rw [hr] at hi
    have e:=Option.some.inj hi
    have hb:i<UpperShort.zjq.size*16:=zdt hr
    have hc:=List.all_eq_true.mp zep i (List.mem_range.mpr hb)
    cases ht:zku i with
    | none => simp [zad,hr,ht] at hc
    | some t =>
      have h:zbn raw i t=true:=by simpa only [zad,hr,ht,Option.elim] using hc
      have cert:=zg0 hr h
      change zaR (za1 UpperShort.zaC) i raw.proofView.1 raw.proofView.2 at cert
      rw [e] at cert
      exact cert
theorem zjj :
    za1 UpperShort.zaC 662=some (⟨12,3,2,1,∅⟩,[146361946186458562560000]):=rfl
theorem packetRouterRootCoverage:zda 12 3 2 1 ∅ [146361946186458562560000]:=
  zcZ (za1 UpperShort.zaC) zmb _ _ _ zjj
end PacketRouter

namespace Balance
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem zeh {n d:ℕ} :
    d∈Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors↔d∣n∧n≠0∧d.Coprime (n / d):=by
  simp [and_assoc]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem zd8 {n:ℕ} (hn:n≠0) :
    n∈Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors:=by
  rw [zeh,Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl,hn,Nat.coprime_one_right n⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem zfZ (n:ℕ) :
    Erdos1052.properUnitaryDivisors n=(Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n:=by
  ext d
  simp only [Erdos1052.properUnitaryDivisors,Finset.mem_filter,Finset.mem_Ico,Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1,h2⟩,hd,hc⟩
    exact ⟨h2.ne,⟨hd,by omega⟩,hc⟩
  · rintro ⟨hne,⟨hd,hn⟩,hc⟩
    have hd0:d≠0:=by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩,hd,hc⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem zcI {n:ℕ} (hn:n≠0) :
    ∑ d∈Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors,d =
      (∑ i∈Erdos1052.properUnitaryDivisors n,i)+n:=by
  rw [zfZ,Finset.sum_erase_add _ _ (zd8 hn)]

-- A unitary perfect number is positive and its unitary divisor sum equals 2*n.
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem zct {n:ℕ} (h:Erdos1052.IsUnitaryPerfect n) :
    0<n∧∑ d∈Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors,d=2*n:=by
  obtain ⟨hs,hpos⟩:=h
  refine ⟨hpos,?_⟩
  rw [zcI hpos.ne',hs]
  ring

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem zcS {n d:ℕ}
    (h:d∈Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p:ℕ) :
    d.factorization p=if p∈d.primeFactors then n.factorization p else 0:=by
  obtain ⟨hd,hn,hc⟩:=zeh.mp h
  have hd0:d≠0:=by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq:n / d≠0:=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul:n=d*(n / d):=(Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp:=Nat.prime_of_mem_primeFactors hp
    have hpd:=Nat.dvd_of_mem_primeFactors hp
    have hnd:¬ p∣n / d:=by
      intro h'
      have:=Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd,add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem zec {n:ℕ} {S:Finset ℕ} (hS:S ⊆ n.primeFactors) :
    ∏ p∈S,p ^ n.factorization p≠0:=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem zbc {n:ℕ} {S:Finset ℕ} (hS:S ⊆ n.primeFactors) (q:ℕ) :
    (∏ p∈S,p ^ n.factorization p).factorization q=if q∈S then n.factorization q else 0:=by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero),Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow,Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem zeb {n:ℕ} {S:Finset ℕ} (hS:S ⊆ n.primeFactors) :
    (∏ p∈S,p ^ n.factorization p).primeFactors=S:=by
  ext q
  rw [← Nat.support_factorization,Finsupp.mem_support_iff,zbc hS]
  split_ifs with h
  · simp only [h,iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem zhg {n:ℕ} (hn:n≠0) {S:Finset ℕ} (hS:S ⊆ n.primeFactors) :
    (∏ p∈S,p ^ n.factorization p)∈Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors:=by
  have h0:=zec hS
  have hdvd:(∏ p∈S,p ^ n.factorization p)∣n:=by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [zbc hS]
    split_ifs <;> simp
  refine zeh.mpr ⟨hdvd,hn,Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq:n / (∏ p∈S,p ^ n.factorization p)≠0:=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1:=(hp.dvd_iff_one_le_factorization h0).mp h1
  have e2:=(hp.dvd_iff_one_le_factorization hq).mp h2
  rw [zbc hS] at e1
  rw [Nat.factorization_div hdvd,Finsupp.tsub_apply,zbc hS] at e2
  split_ifs at e1 e2 <;> omega

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem zbN {n d:ℕ}
    (h:d∈Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d=∏ p∈d.primeFactors,p ^ n.factorization p:=by
  obtain ⟨hd,hn,-⟩:=zeh.mp h
  have hd0:d≠0:=by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub:=Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (zec hsub) fun q => by
    rw [zcS h,zbc hsub]

-- Product formula: the unitary divisor sum of n is the product of (1+p^a) over p^a || n.
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem zfF {n:ℕ} (hn:n≠0) :
    ∑ d∈Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors,d =
      ∏ p∈n.primeFactors,(1+p ^ n.factorization p):=by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p∈S,p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (zeh.mp hd).1 hn))
    (fun S hS => zhg hn (Finset.mem_powerset.mp hS))
    (fun d hd => (zbN hd).symm)
    (fun S hS => zeb (Finset.mem_powerset.mp hS))
    (fun d hd => zbN hd)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem zcJ {n:ℕ} (hn:n≠0) :
    ∏ p∈n.primeFactors,p ^ n.factorization p=n:=
  (zbN (zd8 hn)).symm

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem zdw {n:ℕ} (h:Erdos1052.IsUnitaryPerfect n) :
    ∏ p∈n.primeFactors,(1+p ^ n.factorization p)=2*n:=by
  obtain ⟨hpos,hs⟩:=zct h
  rw [← zfF hpos.ne']
  exact hs

-- A unitary perfect n has at most v_2(n)+1 odd prime factors.
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem zc4 {n:ℕ} (h:Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter (fun p => p≠2)).card≤padicValNat 2 n+1:=by
  have hpos:0<n:=h.2
  have h1:=zdw h
  have hev:∀ p∈n.primeFactors.filter (fun p => p≠2),2∣1+p ^ n.factorization p:=by
    intro p hp
    obtain ⟨hp1,hp2⟩:=Finset.mem_filter.mp hp
    have hpo:Odd p:=(Nat.prime_of_mem_primeFactors hp1).odd_of_ne_two hp2
    rw [add_comm,← even_iff_two_dvd]
    exact (hpo.pow).add_one
  have hdvd:2 ^ (n.primeFactors.filter (fun p => p≠2)).card∣2*n:=by
    rw [← h1,← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ hev).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have:Fact (Nat.Prime 2):=⟨Nat.prime_two⟩
  have hle:=(padicValNat_dvd_iff_le (by omega:2*n≠0)).mp hdvd
  rw [padicValNat.mul (by norm_num) hpos.ne',padicValNat_self] at hle
  omega

-- Subbarao-Warren 1966,from Lemma 1 (3.2): a unitary perfect n has at most v_2(n)+2
-- distinct prime factors.
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem zdR {n:ℕ} (h:Erdos1052.IsUnitaryPerfect n) :
    n.primeFactors.card≤padicValNat 2 n+2:=by
  have hT:=zc4 h
  have hsub:n.primeFactors ⊆ insert 2 (n.primeFactors.filter (fun p => p≠2)):=by
    intro p hp
    by_cases h2:p=2
    · simp [h2]
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp,h2⟩)
  calc n.primeFactors.card
     ≤(insert 2 (n.primeFactors.filter (fun p => p≠2))).card:=Finset.card_le_card hsub
    _≤(n.primeFactors.filter (fun p => p≠2)).card+1:=Finset.card_insert_le _ _
    _≤padicValNat 2 n+2:=by omega

end Balance


private def zaU (n:ℕ) : List ℕ:=
  (n.primeFactors.image (fun p => p ^ n.factorization p)).sort (·≤·)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
private theorem zbD {n:ℕ}
    (hn:Erdos1052.IsUnitaryPerfect n) (hcard:n.primeFactors.card=12) :
    (zaU n).prod=n∧zaa 12 3 2 1 ∅ (zaU n):=by
  have hn0:n≠0:=hn.2.ne'
  have hexp:∀ p∈n.primeFactors,0<n.factorization p:=fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors hp)
  have hinj:Set.InjOn (fun p => p ^ n.factorization p) n.primeFactors:=by
    intro p hp q hq heq
    have hp':=Nat.prime_of_mem_primeFactors hp
    have hq':=Nat.prime_of_mem_primeFactors hq
    have h1:=hp'.pow_minFac (hexp p hp).ne'
    have h2:=hq'.pow_minFac (hexp q hq).ne'
    change p ^ n.factorization p=q ^ n.factorization q at heq
    rw [heq] at h1
    exact h1.symm.trans h2
  have hmem_iff:∀ y,y∈zaU n↔∃ p∈n.primeFactors,p ^ n.factorization p=y:=by
    intro y
    simp only [zaU,Finset.mem_sort,Finset.mem_image]
  have hlen:(zaU n).length=12:=by
    rw [zaU,Finset.length_sort,Finset.card_image_of_injOn hinj,hcard]
  have hsorted:(zaU n).Pairwise (·<·):=
    (Finset.sortedLT_sort _).pairwise
  have hpp:∀ y∈zaU n,IsPrimePow y:=by
    intro y hy
    obtain ⟨p,hp,rfl⟩:=(hmem_iff y).mp hy
    exact (Nat.prime_of_mem_primeFactors hp).isPrimePow.pow (hexp p hp).ne'
  have hcop:(zaU n).Pairwise Nat.Coprime:=by
    refine hsorted.imp_of_mem fun {a b} ha hb hlt => ?_
    obtain ⟨p,hp,rfl⟩:=(hmem_iff a).mp ha
    obtain ⟨q,hq,rfl⟩:=(hmem_iff b).mp hb
    have hpq:p≠q:=by
      rintro rfl
      exact hlt.ne rfl
    exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq) hpq
  have hv2:10≤padicValNat 2 n:=by
    have hle:=Balance.zdR hn
    omega
  have hf2:10≤n.factorization 2:=by
    rw [Nat.factorization_def n Nat.prime_two]
    exact hv2
  have h2dvd:2∣n:=
    (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr (by omega)
  have h2mem:2∈n.primeFactors:=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2dvd,hn0⟩
  have h2comp:∃ y∈zaU n,y.minFac=2∧1024≤y:=by
    refine ⟨2 ^ n.factorization 2,(hmem_iff _).mpr ⟨2,h2mem,rfl⟩,
      Nat.prime_two.pow_minFac (hexp 2 h2mem).ne',?_⟩
    exact by simpa using Nat.pow_le_pow_right (by decide:1≤(2:ℕ)) hf2
  have hlower:∀ y∈zaU n,3≤y:=by
    intro y hy
    obtain ⟨p,hp,rfl⟩:=(hmem_iff y).mp hy
    by_cases hp2:p=2
    · subst p
      have:1024≤2 ^ n.factorization 2:=
        by simpa using Nat.pow_le_pow_right (by decide:1≤(2:ℕ)) hf2
      omega
    · have hp_ge3:3≤p:=by
        have:=(Nat.prime_of_mem_primeFactors hp).two_le
        omega
      calc
        3≤p ^ 1:=by simp [hp_ge3]
        _≤p ^ n.factorization p:=Nat.pow_le_pow_right (by omega) (hexp p hp)
  have hnodup:(zaU n).Nodup:=Finset.sort_nodup _ _
  have hprod (g:ℕ→ℕ) :
      ((zaU n).map g).prod=∏ p∈n.primeFactors,g (p ^ n.factorization p):=by
    rw [← List.prod_toFinset g hnodup,zaU,Finset.sort_toFinset,Finset.prod_image hinj]
  have hmass:(zaU n).prod=n:=by
    simpa using (hprod id).trans (Balance.zcJ hn0)
  have hbal:2*(zaU n).prod=1*((zaU n).map (·+1)).prod:=by
    rw [hmass,one_mul,hprod]
    have h1:=Balance.zdw hn
    simpa only [add_comm] using h1.symm
  refine ⟨hmass,⟨hlen,by norm_num,hlower,hpp,hsorted,hcop,
    fun y _ => Finset.notMem_empty y.minFac,Or.inr h2comp,by norm_num,by norm_num,hbal⟩⟩



theorem target_from_semantic_coverage
    (zbq:zda 12 3 2 1 ∅ [146361946186458562560000]) :
    ∀ n:ℕ,Erdos1052.IsUnitaryPerfect n→n.primeFactors.card=12 →
      n=146361946186458562560000:=by
  intro n hn hc
  obtain ⟨hmass,hs⟩:=zbD hn hc
  have hm:=zbq (zaU n) hs
  rw [hmass] at hm
  simpa using hm



end E1052C

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  E1052C.target_from_semantic_coverage E1052C.PacketRouter.packetRouterRootCoverage
