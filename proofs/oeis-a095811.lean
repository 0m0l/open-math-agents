import OMAStatements.S_oeis_a095811
import Mathlib

namespace OMA.R_oeis_a095811_R1
open OMA.S_oeis_a095811
def H1:Prop :=
  ∀ n:ℕ,1 ≤ n → n ≤ 30 → (vals.getD (n-1) 0) ∈ {m:ℕ | ¬ 4∣m∧r m=n}
def H2:Prop :=
  ∀ n:ℕ,1 ≤ n → n ≤ 30 → ∀ m ∈ {m:ℕ | ¬ 4∣m∧r m=n},m ≤ (vals.getD (n-1) 0)
theorem main:H1 → H2 → type_of% @OMA.S_oeis_a095811.main:=by
  intro h1 h2 n hn hn2
  exact ⟨h1 n hn hn2,fun m hm => h2 n hn hn2 m hm⟩
end OMA.R_oeis_a095811_R1

namespace OMA.R_oeis_a095811_R1_H2_R1
open Finset OMA.S_oeis_a095811
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem exceptions_exclude {n m:ℕ} :
    let exceptions:List (ℕ × ℕ) :=
      [(3,4075),(4,7987),(6,17803),(6,19723),
       (7,23083),(7,27547),(7,30067),(8,35275),
       (10,58507),(10,58843),(12,111763),
       (14,106723),(14,107083),(14,111763),(14,113107),(14,126043),
       (16,156643),(16,159307),(16,164803),(16,166147),
       (18,217627),(18,222643),(20,260947),(20,274003),(20,289963),
       (21,301387),(24,462883),(25,462883),
       (27,510547),(27,517147),(27,532123),(27,546067),(28,546067),
       (30,598123),(30,606523),(30,615883),(30,662803)]
    (n,m)∈exceptions → OMA.S_oeis_a095811.r m ≠ n:=by
  intro exceptions h
  have odd_coordinates {m a b c:ℕ} (hm:m % 8=3)
      (hs:a^2+b^2+c^2=m):a % 2=1∧b % 2=1∧c % 2=1:=by
    have table:∀ i j k:Fin 8,(i.val^2+j.val^2+k.val^2) % 8=3 →
        i.val % 2=1∧j.val % 2=1∧k.val % 2=1:=by decide
    have h:=(((Nat.mod_modEq a 8).pow 2).add ((Nat.mod_modEq b 8).pow 2)).add
      ((Nat.mod_modEq c 8).pow 2)
    rw [Nat.ModEq,hs,hm] at h
    simpa only [Nat.mod_mod_of_dvd _ (by decide:2∣8)] using
      table ⟨a % 8,Nat.mod_lt _ (by decide)⟩ ⟨b % 8,Nat.mod_lt _ (by decide)⟩
        ⟨c % 8,Nat.mod_lt _ (by decide)⟩ h
  let oddValue (i:ℕ):ℕ:=2*i+1
  let boundA (m:ℕ):ℕ:=((m/3).sqrt+1)/2
  let boundB (m i:ℕ):ℕ:=(((m-oddValue i^2)/2).sqrt+1)/2
  let remaining (m i j:ℕ):ℕ:=m-oddValue i^2-oddValue j^2
  let possibleSquare (n:ℕ):Bool :=
    (288872697407275667:ℕ).testBit (n % 63) && (0x1218a019866014613:ℕ).testBit (n % 65)
  have possibleSquare_sq (c:ℕ):possibleSquare (c^2)=true:=by
    have h63:∀ u:Fin 63,(288872697407275667:ℕ).testBit (u.val^2 % 63)=true:=by decide
    have h65:∀ u:Fin 65,(0x1218a019866014613:ℕ).testBit (u.val^2 % 65)=true:=by decide
    simp only [possibleSquare,Bool.and_eq_true]
    exact ⟨by rw [Nat.pow_mod]; exact h63 ⟨c % 63,Nat.mod_lt _ (by decide)⟩,
      by rw [Nat.pow_mod]; exact h65 ⟨c % 65,Nat.mod_lt _ (by decide)⟩⟩
  let checkPair (m i j:ℕ):Bool :=
    let t:=remaining m i j
    decide (i ≤ j) && possibleSquare t && decide (t.sqrt^2=t)
  let pairSet (m:ℕ):Finset (Σ _:ℕ,ℕ) :=
    (range (boundA m)).sigma fun i => (range (boundB m i)).filter fun j => checkPair m i j=true
  let countFast (m:ℕ):ℕ :=
    ∑ i∈range (boundA m),Nat.count (fun j => checkPair m i j=true) (boundB m i)
  have countFast_eq_card (m:ℕ):countFast m=(pairSet m).card:=by
    simp only [countFast,pairSet,card_sigma,Nat.count_eq_card_filter_range]
  have encode_mem {m a b c:ℕ} (hm:m % 8=3) (hab:a ≤ b) (hbc:b ≤ c)
      (hs:a^2+b^2+c^2=m):(Sigma.mk (a/2) (b/2):Σ _:ℕ,ℕ)∈pairSet m:=by
    obtain ⟨haodd,hbodd,_⟩:=odd_coordinates hm hs
    have ha:oddValue (a/2)=a:=by dsimp only [oddValue]; omega
    have hb:oddValue (b/2)=b:=by dsimp only [oddValue]; omega
    have hab2:=Nat.pow_le_pow_left hab 2
    have hbc2:=Nat.pow_le_pow_left hbc 2
    have ha2:a ≤ (m/3).sqrt:=Nat.le_sqrt'.mpr (by omega)
    have hb2:b ≤ ((m-a^2)/2).sqrt:=Nat.le_sqrt'.mpr (by omega)
    have hrem:remaining m (a/2) (b/2)=c^2:=by dsimp only [remaining]; rw [ha,hb]; omega
    simp only [pairSet,mem_sigma,mem_range,mem_filter,boundA,boundB,ha]
    refine ⟨by omega,by omega,?_⟩
    simp [checkPair,hrem,possibleSquare_sq,Nat.sqrt_eq',Nat.div_le_div_right hab]
  let decode (m:ℕ) (p:Σ _:ℕ,ℕ):ℕ × ℕ × ℕ :=
    (oddValue p.1,oddValue p.2,(remaining m p.1 p.2).sqrt)
  have decode_valid {m:ℕ} {p:Σ _:ℕ,ℕ} (hp:p∈pairSet m) :
      (decode m p).1 ≤ (decode m p).2.1∧(decode m p).2.1 ≤ (decode m p).2.2 ∧
      (decode m p).1^2+(decode m p).2.1^2+(decode m p).2.2^2=m:=by
    simp only [pairSet,mem_sigma,mem_range,mem_filter] at hp
    obtain ⟨hA,hB,hpair⟩:=hp
    have ha:oddValue p.1^2 ≤ m/3:=Nat.le_sqrt'.mp (by
      dsimp only [boundA] at hA
      dsimp only [oddValue]
      omega)
    have hb:oddValue p.2^2 ≤ (m-oddValue p.1^2)/2 :=
      Nat.le_sqrt'.mp (by
        dsimp only [boundB] at hB
        change 2*p.2+1 ≤ ((m-oddValue p.1^2)/2).sqrt
        omega)
    simp only [checkPair,Bool.and_eq_true,decide_eq_true_eq] at hpair
    obtain ⟨⟨hle,_⟩,hsq⟩:=hpair
    have hab:oddValue p.1 ≤ oddValue p.2:=by dsimp only [oddValue]; omega
    have hbc:oddValue p.2 ≤ (remaining m p.1 p.2).sqrt :=
      Nat.le_sqrt'.mpr (by dsimp only [remaining]; omega)
    refine ⟨hab,hbc,?_⟩
    change oddValue p.1^2+oddValue p.2^2+(remaining m p.1 p.2).sqrt^2=m
    rw [hsq]
    dsimp only [remaining]
    omega
  have count_eq_fast {m:ℕ} (hm:m % 8=3):r m=countFast m:=by
    rw [countFast_eq_card]
    unfold r
    refine card_bij' (fun (t:ℕ × ℕ × ℕ) _ => (⟨t.1/2,t.2.1/2⟩:Σ _:ℕ,ℕ))
      (fun p _ => decode m p) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [mem_filter] at ht
      exact encode_mem hm ht.2.1 ht.2.2.1 ht.2.2.2
    · intro p hp
      obtain ⟨hab,hbc,hs⟩:=decode_valid hp
      have root_bound (z:ℕ) (hz:z^2 ≤ m):z < m+1 :=
        Nat.lt_succ_of_le ((Nat.le_sqrt'.mpr hz).trans (Nat.sqrt_le_self _))
      simp only [mem_filter,mem_product,mem_range]
      exact ⟨⟨root_bound _ (by omega),root_bound _ (by omega),root_bound _ (by omega)⟩,
        hab,hbc,hs⟩
    · rintro ⟨a,b,c⟩ ht
      simp only [mem_filter] at ht
      have hs:=ht.2.2.2
      obtain ⟨haodd,hbodd,_⟩:=odd_coordinates hm hs
      have ha:oddValue (a/2)=a:=by dsimp only [oddValue]; omega
      have hb:oddValue (b/2)=b:=by dsimp only [oddValue]; omega
      have hrem:remaining m (a/2) (b/2)=c^2:=by dsimp only [remaining]; rw [ha,hb]; omega
      simp [decode,ha,hb,hrem,Nat.sqrt_eq']
    · rintro ⟨i,j⟩ _
      have h (k:ℕ):oddValue k/2=k:=by dsimp only [oddValue]; omega
      simp [decode,h]
  have counted_exceptions (i:Fin 37) :
      let p:=exceptions.get ⟨i.val,i.isLt⟩
      p.2 % 8=3∧countFast p.2 ≠ p.1:=by
    fin_cases i <;> decide +kernel +zetaReduce
  obtain ⟨i,hi⟩:=List.mem_iff_get.mp h
  have hc:=counted_exceptions ⟨i.val,i.isLt⟩
  change (exceptions.get i).2 % 8=3 ∧
    countFast (exceptions.get i).2 ≠ (exceptions.get i).1 at hc
  rw [hi] at hc
  rw [count_eq_fast hc.1]
  exact hc.2
open Finset
private theorem sign_choice (a:ℤ) :
    ∃ s:Bool,(if s then -(a.natAbs:ℤ) else (a.natAbs:ℤ))=a:=by
  rcases Int.natAbs_eq a with h | h
  · exact ⟨false,h.symm⟩
  · exact ⟨true,h.symm⟩
private theorem abs_square (a:ℤ):(a.natAbs:ℤ)^2=a^2:=by
  rcases Int.natAbs_eq a with h | h
  · exact congrArg (fun z:ℤ => z^2) h.symm
  · simpa using congrArg (fun z:ℤ => z^2) h.symm
theorem signed_le (m:ℕ) :
    ({t : ℤ × ℤ × ℤ | t.1^2+t.2.1^2+t.2.2^2=(m:ℤ) ∧
      Nat.gcd t.1.natAbs (Nat.gcd t.2.1.natAbs t.2.2.natAbs)=1}:Set _).ncard ≤
        48*OMA.S_oeis_a095811.r m:=by
  let orderedReps:Finset (ℕ × ℕ × ℕ) :=
    (range (m+1) ×ˢ range (m+1) ×ˢ range (m+1)).filter fun t =>
      t.1 ≤ t.2.1∧t.2.1 ≤ t.2.2∧t.1^2+t.2.1^2+t.2.2^2=m
  let permuteThree (i:Fin 6) (t:ℕ × ℕ × ℕ):ℕ × ℕ × ℕ :=
    match i.val with
    | 0 => t
    | 1 => (t.1,t.2.2,t.2.1)
    | 2 => (t.2.1,t.1,t.2.2)
    | 3 => (t.2.1,t.2.2,t.1)
    | 4 => (t.2.2,t.1,t.2.1)
    | _ => (t.2.2,t.2.1,t.1)
  have sort_three (a b c:ℕ) :
      ∃ t:ℕ × ℕ × ℕ,∃ i:Fin 6,
        t.1 ≤ t.2.1∧t.2.1 ≤ t.2.2 ∧
        t.1^2+t.2.1^2+t.2.2^2=a^2+b^2+c^2 ∧
        permuteThree i t=(a,b,c):=by
    by_cases hab:a ≤ b
    · by_cases hbc:b ≤ c
      · exact ⟨(a,b,c),0,hab,hbc,rfl,rfl⟩
      · by_cases hac:a ≤ c
        · exact ⟨(a,c,b),1,hac,(lt_of_not_ge hbc).le,by ring,rfl⟩
        · exact ⟨(c,a,b),3,(lt_of_not_ge hac).le,hab,by ring,rfl⟩
    · by_cases hac:a ≤ c
      · exact ⟨(b,a,c),2,(lt_of_not_ge hab).le,hac,by ring,rfl⟩
      · by_cases hbc:b ≤ c
        · exact ⟨(b,c,a),4,hbc,(lt_of_not_ge hac).le,by ring,rfl⟩
        · exact ⟨(c,b,a),5,(lt_of_not_ge hbc).le,(lt_of_not_ge hab).le,by ring,rfl⟩
  let signedPermutation (k:Fin 6 × Bool × Bool × Bool)
      (t:ℕ × ℕ × ℕ):ℤ × ℤ × ℤ :=
    let p:=permuteThree k.1 t
    (if k.2.1 then -(p.1:ℤ) else (p.1:ℤ),
     if k.2.2.1 then -(p.2.1:ℤ) else (p.2.1:ℤ),
     if k.2.2.2 then -(p.2.2:ℤ) else (p.2.2:ℤ))
  let tags:Finset (Fin 6 × Bool × Bool × Bool):=univ
  let inputs:=tags ×ˢ orderedReps
  let orbit:=inputs.image fun v => signedPermutation v.1 v.2
  have tags_card:tags.card=48:=by
    change (Finset.univ:Finset (Fin 6 × Bool × Bool × Bool)).card=48
    rw [Finset.card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_bool]
  have sub:{t:ℤ × ℤ × ℤ | t.1^2+t.2.1^2+t.2.2^2=(m:ℤ) ∧
        Nat.gcd t.1.natAbs (Nat.gcd t.2.1.natAbs t.2.2.natAbs)=1} ⊆
      (orbit:Set (ℤ × ℤ × ℤ)):=by
    rintro ⟨x,y,z⟩ hxyz
    have hcast:(x.natAbs:ℤ)^2+(y.natAbs:ℤ)^2+(z.natAbs:ℤ)^2=(m:ℤ):=by
      rw [abs_square,abs_square,abs_square]
      exact hxyz.1
    have hs:x.natAbs^2+y.natAbs^2+z.natAbs^2=m:=by exact_mod_cast hcast
    obtain ⟨t,i,hab,hbc,hsum,hperm⟩:=sort_three x.natAbs y.natAbs z.natAbs
    rw [hs] at hsum
    have root_bound (u:ℕ) (hu:u^2 ≤ m):u < m+1 :=
      Nat.lt_succ_of_le ((Nat.le_sqrt'.mpr hu).trans (Nat.sqrt_le_self _))
    have ht:t∈orderedReps:=by
      simp only [orderedReps,mem_filter,mem_product,mem_range]
      exact ⟨⟨root_bound _ (by omega),root_bound _ (by omega),root_bound _ (by omega)⟩,
        hab,hbc,hsum⟩
    obtain ⟨sx,hsx⟩:=sign_choice x
    obtain ⟨sy,hsy⟩:=sign_choice y
    obtain ⟨sz,hsz⟩:=sign_choice z
    change (x,y,z)∈orbit
    refine Finset.mem_image.mpr ⟨((i,sx,sy,sz),t),?_,?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_univ _,ht⟩
    · change signedPermutation (i,sx,sy,sz) t=(x,y,z)
      simp only [signedPermutation,hperm,Prod.fst,Prod.snd]
      rw [hsx,hsy,hsz]
  calc
    _ ≤ orbit.card:=by
      rw [← Set.ncard_coe_finset orbit]
      exact Set.ncard_le_ncard sub orbit.finite_toSet
    _ ≤ inputs.card:=Finset.card_image_le
    _ = 48*OMA.S_oeis_a095811.r m:=by
      change (tags ×ˢ orderedReps).card=48*orderedReps.card
      rw [Finset.card_product,tags_card]
open OMA.S_oeis_a095811
private theorem residue_ne_seven {m:ℕ} (h:0 < r m):m % 8 ≠ 7:=by
  intro hseven
  obtain ⟨t,ht⟩:=Finset.card_pos.mp h
  have hs:=(Finset.mem_filter.mp ht).2.2.2
  have hmod:=(((Nat.mod_modEq t.1 8).pow 2).add ((Nat.mod_modEq t.2.1 8).pow 2)).add
    ((Nat.mod_modEq t.2.2 8).pow 2)
  rw [Nat.ModEq,hs,hseven] at hmod
  have table:∀ i j k:Fin 8,(i.val^2+j.val^2+k.val^2) % 8 ≠ 7:=by decide
  exact table ⟨t.1 % 8,Nat.mod_lt _ (by decide)⟩
    ⟨t.2.1 % 8,Nat.mod_lt _ (by decide)⟩ ⟨t.2.2 % 8,Nat.mod_lt _ (by decide)⟩ hmod
def H1:Prop :=
  let reducedForms (D:ℕ):Set (ℕ × ℤ × ℕ) :=
    {q | 0 < q.1∧q.1 ≤ q.2.2∧q.2.1.natAbs ≤ q.1 ∧
      ((q.2.1.natAbs=q.1∨q.1=q.2.2) → 0 ≤ q.2.1) ∧
      (4:ℤ)*(q.1:ℤ)*(q.2.2:ℤ)-q.2.1^2=(D:ℤ) ∧
      Nat.gcd q.1 (Nat.gcd q.2.1.natAbs q.2.2)=1}
  let signedReps (n:ℕ):Set (ℤ × ℤ × ℤ) :=
    {t | t.1^2+t.2.1^2+t.2.2^2=(n:ℤ) ∧
      Nat.gcd t.1.natAbs (Nat.gcd t.2.1.natAbs t.2.2.natAbs)=1}
  ∀ m : ℕ,3 < m → ¬ 4∣m → m % 8 ≠ 7 →
    (if m % 8=3 then 24 else 12) *
      (reducedForms (if m % 8=3 then m else 4*m)).ncard ≤ (signedReps m).ncard
def H2:Prop :=
  let reducedForms (D:ℕ):Set (ℕ × ℤ × ℕ) :=
    {q | 0 < q.1∧q.1 ≤ q.2.2∧q.2.1.natAbs ≤ q.1 ∧
      ((q.2.1.natAbs=q.1∨q.1=q.2.2) → 0 ≤ q.2.1) ∧
      (4:ℤ)*(q.1:ℤ)*(q.2.2:ℤ)-q.2.1^2=(D:ℤ) ∧
      Nat.gcd q.1 (Nat.gcd q.2.1.natAbs q.2.2)=1}
  let exceptions:List (ℕ × ℕ) :=
    [(3,4075),(4,7987),(6,17803),(6,19723),
     (7,23083),(7,27547),(7,30067),(8,35275),
     (10,58507),(10,58843),(12,111763),
     (14,106723),(14,107083),(14,111763),(14,113107),(14,126043),
     (16,156643),(16,159307),(16,164803),(16,166147),
     (18,217627),(18,222643),(20,260947),(20,274003),(20,289963),
     (21,301387),(24,462883),(25,462883),
     (27,510547),(27,517147),(27,532123),(27,546067),(28,546067),
     (30,598123),(30,606523),(30,615883),(30,662803)]
  ∀ n m:ℕ,1 ≤ n → n ≤ 30 → vals.getD (n-1) 0 < m → ¬ 4∣m → m % 8 ≠ 7 →
    (reducedForms (if m % 8=3 then m else 4*m)).ncard ≤
      (if m % 8=3 then 2 else 4)*n → (n,m)∈exceptions
theorem main:H1 → H2 → OMA.R_oeis_a095811_R1.H2:=by
  intro hgauss hcensus n hn hn30 m hm
  obtain ⟨hfour,hr⟩:=hm
  by_contra! hlarge
  have lower:∀ i:Fin 30,3 ≤ vals.getD i.val 0:=by decide
  have hmin:=lower ⟨n-1,by omega⟩
  change 3 ≤ vals.getD (n-1) 0 at hmin
  have hseven:=residue_ne_seven (m:=m) (by omega)
  have hg:=hgauss m (by omega) hfour hseven
  have horbit:=signed_le m
  rw [hr] at horbit
  apply exceptions_exclude (hcensus n m hn hn30 hlarge hfour hseven ?_) hr
  by_cases h:m % 8=3 <;> simp only [h,if_true,if_false] at hg ⊢ <;> omega
end OMA.R_oeis_a095811_R1_H2_R1

section
open Finset OMA.S_oeis_a095811
private theorem odd_coordinates {m a b c:ℕ} (hm:m % 8=3)
    (hs:a^2+b^2+c^2=m):a % 2=1∧b % 2=1∧c % 2=1:=by
  have table:∀ i j k:Fin 8,(i.val^2+j.val^2+k.val^2) % 8=3 →
      i.val % 2=1∧j.val % 2=1∧k.val % 2=1:=by decide
  have h:=(((Nat.mod_modEq a 8).pow 2).add ((Nat.mod_modEq b 8).pow 2)).add
    ((Nat.mod_modEq c 8).pow 2)
  rw [Nat.ModEq,hs,hm] at h
  simpa only [Nat.mod_mod_of_dvd _ (by decide:2∣8)] using
    table ⟨a % 8,Nat.mod_lt _ (by decide)⟩ ⟨b % 8,Nat.mod_lt _ (by decide)⟩
      ⟨c % 8,Nat.mod_lt _ (by decide)⟩ h
private def oddValue (i:ℕ):ℕ:=2*i+1
private def boundA (m:ℕ):ℕ:=((m/3).sqrt+1)/2
private def boundB (m i:ℕ):ℕ:=(((m-oddValue i^2)/2).sqrt+1)/2
private def remaining (m i j:ℕ):ℕ:=m-oddValue i^2-oddValue j^2
private def possibleSquare (n:ℕ):Bool :=
  (288872697407275667:ℕ).testBit (n % 63) && (0x1218a019866014613:ℕ).testBit (n % 65)
private theorem possibleSquare_sq (c:ℕ):possibleSquare (c^2)=true:=by
  have h63:∀ u:Fin 63,(288872697407275667:ℕ).testBit (u.val^2 % 63)=true:=by decide
  have h65:∀ u:Fin 65,(0x1218a019866014613:ℕ).testBit (u.val^2 % 65)=true:=by decide
  simp only [possibleSquare,Bool.and_eq_true]
  exact ⟨by rw [Nat.pow_mod]; exact h63 ⟨c % 63,Nat.mod_lt _ (by decide)⟩,
    by rw [Nat.pow_mod]; exact h65 ⟨c % 65,Nat.mod_lt _ (by decide)⟩⟩
private def checkPair (m i j:ℕ):Bool :=
  let t:=remaining m i j
  decide (i ≤ j) && possibleSquare t && decide (t.sqrt^2=t)
private def pairSet (m:ℕ):Finset (Σ _:ℕ,ℕ) :=
  (range (boundA m)).sigma fun i => (range (boundB m i)).filter fun j => checkPair m i j=true
private def countFast (m:ℕ):ℕ :=
  ∑ i∈range (boundA m),Nat.count (fun j => checkPair m i j=true) (boundB m i)
private theorem countFast_eq_card (m:ℕ):countFast m=(pairSet m).card:=by
  simp only [countFast,pairSet,card_sigma,Nat.count_eq_card_filter_range]
private theorem encode_mem {m a b c:ℕ} (hm:m % 8=3) (hab:a ≤ b) (hbc:b ≤ c)
    (hs:a^2+b^2+c^2=m):(Sigma.mk (a/2) (b/2):Σ _:ℕ,ℕ)∈pairSet m:=by
  obtain ⟨haodd,hbodd,_⟩:=odd_coordinates hm hs
  have ha:oddValue (a/2)=a:=by unfold oddValue; omega
  have hb:oddValue (b/2)=b:=by unfold oddValue; omega
  have hab2:=Nat.pow_le_pow_left hab 2
  have hbc2:=Nat.pow_le_pow_left hbc 2
  have ha2:a ≤ (m/3).sqrt:=Nat.le_sqrt'.mpr (by omega)
  have hb2:b ≤ ((m-a^2)/2).sqrt:=Nat.le_sqrt'.mpr (by omega)
  have hrem:remaining m (a/2) (b/2)=c^2:=by unfold remaining; rw [ha,hb]; omega
  simp only [pairSet,mem_sigma,mem_range,mem_filter,boundA,boundB,ha]
  refine ⟨by omega,by omega,?_⟩
  simp [checkPair,hrem,possibleSquare_sq,Nat.sqrt_eq',Nat.div_le_div_right hab]
private def decode (m:ℕ) (p:Σ _:ℕ,ℕ):ℕ × ℕ × ℕ :=
  (oddValue p.1,oddValue p.2,(remaining m p.1 p.2).sqrt)
private theorem decode_valid {m:ℕ} {p:Σ _:ℕ,ℕ} (hp:p∈pairSet m) :
    (decode m p).1 ≤ (decode m p).2.1∧(decode m p).2.1 ≤ (decode m p).2.2 ∧
    (decode m p).1^2+(decode m p).2.1^2+(decode m p).2.2^2=m:=by
  simp only [pairSet,mem_sigma,mem_range,mem_filter] at hp
  obtain ⟨hA,hB,hpair⟩:=hp
  have ha:oddValue p.1^2 ≤ m/3:=Nat.le_sqrt'.mp (by
    unfold boundA at hA
    unfold oddValue
    omega)
  have hb:oddValue p.2^2 ≤ (m-oddValue p.1^2)/2 :=
    Nat.le_sqrt'.mp (by
      unfold boundB at hB
      change 2*p.2+1 ≤ ((m-oddValue p.1^2)/2).sqrt
      omega)
  simp only [checkPair,Bool.and_eq_true,decide_eq_true_eq] at hpair
  obtain ⟨⟨hle,_⟩,hsq⟩:=hpair
  have hab:oddValue p.1 ≤ oddValue p.2:=by unfold oddValue; omega
  have hbc:oddValue p.2 ≤ (remaining m p.1 p.2).sqrt :=
    Nat.le_sqrt'.mpr (by unfold remaining; omega)
  refine ⟨hab,hbc,?_⟩
  change oddValue p.1^2+oddValue p.2^2+(remaining m p.1 p.2).sqrt^2=m
  rw [hsq]
  unfold remaining
  omega
private theorem count_eq_fast {m:ℕ} (hm:m % 8=3):r m=countFast m:=by
  rw [countFast_eq_card]
  unfold r
  refine card_bij' (fun (t:ℕ × ℕ × ℕ) _ => (⟨t.1/2,t.2.1/2⟩:Σ _:ℕ,ℕ))
    (fun p _ => decode m p) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [mem_filter] at ht
    exact encode_mem hm ht.2.1 ht.2.2.1 ht.2.2.2
  · intro p hp
    obtain ⟨hab,hbc,hs⟩:=decode_valid hp
    have root_bound (z:ℕ) (hz:z^2 ≤ m):z < m+1 :=
      Nat.lt_succ_of_le ((Nat.le_sqrt'.mpr hz).trans (Nat.sqrt_le_self _))
    simp only [mem_filter,mem_product,mem_range]
    exact ⟨⟨root_bound _ (by omega),root_bound _ (by omega),root_bound _ (by omega)⟩,
      hab,hbc,hs⟩
  · rintro ⟨a,b,c⟩ ht
    simp only [mem_filter] at ht
    have hs:=ht.2.2.2
    obtain ⟨haodd,hbodd,_⟩:=odd_coordinates hm hs
    have ha:oddValue (a/2)=a:=by unfold oddValue; omega
    have hb:oddValue (b/2)=b:=by unfold oddValue; omega
    have hrem:remaining m (a/2) (b/2)=c^2:=by unfold remaining; rw [ha,hb]; omega
    simp [decode,ha,hb,hrem,Nat.sqrt_eq']
  · rintro ⟨i,j⟩ _
    have h (k:ℕ):oddValue k/2=k:=by unfold oddValue; omega
    simp [decode,h]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem certificate:∀ i:Fin 30,
    let m:=vals.getD i.val 0
    m % 8=3∧countFast m=i.val+1:=by
  intro i
  fin_cases i <;> decide +kernel
theorem A95asm.h1:OMA.R_oeis_a095811_R1.H1:=by
  intro n hlo hhi
  have h:=certificate ⟨n-1,by omega⟩
  change (vals.getD (n-1) 0) % 8=3∧countFast (vals.getD (n-1) 0)=n-1+1 at h
  refine ⟨?_,?_⟩
  · rw [Nat.dvd_iff_mod_eq_zero]
    omega
  · rw [count_eq_fast h.1,h.2]
    omega

end
section
namespace GaussLowerBound
open scoped NumberTheorySymbols
open Quaternion Finset ZMod
private lemma gcd2_shear (a b k:ℤ) :
    Nat.gcd a.natAbs b.natAbs=Nat.gcd b.natAbs (a-k*b).natAbs:=by
  refine Nat.dvd_antisymm ?_ ?_
  · apply Nat.dvd_gcd (Nat.gcd_dvd_right _ _)
    rw [← Int.natCast_dvd]
    have ha:((Nat.gcd a.natAbs b.natAbs:ℕ):ℤ)∣a :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hb:((Nat.gcd a.natAbs b.natAbs:ℕ):ℤ)∣b :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    exact dvd_sub ha (dvd_mul_of_dvd_right hb k)
  · apply Nat.dvd_gcd _ (Nat.gcd_dvd_left _ _)
    rw [← Int.natCast_dvd]
    have hb:((Nat.gcd b.natAbs (a-k*b).natAbs:ℕ):ℤ)∣b :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hab:((Nat.gcd b.natAbs (a-k*b).natAbs:ℕ):ℤ)∣a-k*b :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    simpa using dvd_add hab (dvd_mul_of_dvd_right hb k)
private lemma gcd3_swap_xy (x y z k:ℤ) :
    Nat.gcd y.natAbs (Nat.gcd (x-k*y).natAbs z.natAbs) =
      Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs):=by
  rw [← Nat.gcd_assoc,← gcd2_shear x y k,Nat.gcd_assoc]
private lemma gcd3_swap_yz (x y z k:ℤ) :
    Nat.gcd x.natAbs (Nat.gcd z.natAbs (y-k*z).natAbs) =
      Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs):=by
  rw [← gcd2_shear y z k]
private lemma gcd3_shear (x y z f e d:ℤ) :
    Nat.gcd (x+f*y+e*z).natAbs (Nat.gcd (y+(d-e*f)*z).natAbs z.natAbs) =
      Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs):=by
  refine Nat.dvd_antisymm ?_ ?_
  · set g:=Nat.gcd (x+f*y+e*z).natAbs (Nat.gcd (y+(d-e*f)*z).natAbs z.natAbs)
    have h1:(g:ℤ)∣x+f*y+e*z:=Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have h2:(g:ℤ)∣y+(d-e*f)*z :=
      Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
    have h3:(g:ℤ)∣z :=
      Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
    have hy:(g:ℤ)∣y:=by
      have:=dvd_sub h2 (dvd_mul_of_dvd_right h3 (d-e*f))
      simpa using this
    have hx:(g:ℤ)∣x:=by
      have:=dvd_sub (dvd_sub h1 (dvd_mul_of_dvd_right hy f)) (dvd_mul_of_dvd_right h3 e)
      simpa [add_sub_assoc] using this
    exact Nat.dvd_gcd (Int.natCast_dvd.mp hx)
      (Nat.dvd_gcd (Int.natCast_dvd.mp hy) (Int.natCast_dvd.mp h3))
  · set g:=Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs)
    have hx:(g:ℤ)∣x:=Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hy:(g:ℤ)∣y :=
      Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
    have hz:(g:ℤ)∣z :=
      Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
    have h1:(g:ℤ)∣x+f*y+e*z :=
      dvd_add (dvd_add hx (dvd_mul_of_dvd_right hy f)) (dvd_mul_of_dvd_right hz e)
    have h2:(g:ℤ)∣y+(d-e*f)*z :=
      dvd_add hy (dvd_mul_of_dvd_right hz (d-e*f))
    exact Nat.dvd_gcd (Int.natCast_dvd.mp h1)
      (Nat.dvd_gcd (Int.natCast_dvd.mp h2) (Int.natCast_dvd.mp hz))
private theorem round_ex (f a:ℤ) (ha:0 < a) :
    ∃ k:ℤ,-a ≤ 2*(f+k*a)∧2*(f+k*a) ≤ a:=by
  have h1:=Int.emod_add_mul_ediv (2*f+a) (2*a)
  have h2:=Int.emod_nonneg (2*f+a) (by omega:(2*a) ≠ 0)
  have h3:=Int.emod_lt_of_pos (2*f+a) (by omega:0 < 2*a)
  refine ⟨-((2*f+a)/(2*a)),?_,?_⟩ <;> linarith
private theorem red_prim:∀ n:ℕ,∀ a b c d e f:ℤ,0 < a → 0 < a*b-f^2 →
    a*b*c+2*d*e*f-a*d^2-b*e^2-c*f^2=1 →
    (a+(a*b-f^2)).toNat ≤ n →
    ∀ x y z:ℤ,Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs)=1 →
    ∃ u v w:ℤ,u^2+v^2+w^2 =
      a*x^2+b*y^2+c*z^2+2*d*y*z+2*e*x*z+2*f*x*y ∧
      Nat.gcd u.natAbs (Nat.gcd v.natAbs w.natAbs)=1:=by
  intro n
  induction n with
  | zero => intro a b c d e f ha hA _ hn; omega
  | succ n ih =>
    intro a b c d e f ha hA hdet hn
    by_cases h1:4*(a*b-f^2) < 3*a^2
    · obtain ⟨k,_,_⟩:=round_ex f a ha
      have hf2:4*(f+k*a)^2 ≤ a^2:=by nlinarith
      have hab:a*(b+2*k*f+k^2*a)=(a*b-f^2)+(f+k*a)^2:=by ring
      have hb':0 < b+2*k*f+k^2*a:=by
        have:0 < a*(b+2*k*f+k^2*a):=by nlinarith [sq_nonneg (f+k*a)]
        exact (mul_pos_iff_of_pos_left ha).mp this
      have hlt:b+2*k*f+k^2*a < a:=by
        by_contra hc
        have:a*a ≤ a*(b+2*k*f+k^2*a):=by nlinarith
        nlinarith
      have key:=ih (b+2*k*f+k^2*a) a c e (d+k*e) (f+k*a) hb'
        (by nlinarith) (by linear_combination hdet) (by
          have:(b+2*k*f+k^2*a)*a-(f+k*a)^2=a*b-f^2:=by ring
          rw [this]; omega)
      intro x y z hgcd
      obtain ⟨u,v,w,h,hg⟩:=key y (x-k*y) z (by rw [gcd3_swap_xy,hgcd])
      exact ⟨u,v,w,by rw [h]; ring,hg⟩
    · by_cases h2:4*a < 3*(a*b-f^2)^2
      · obtain ⟨k,_,_⟩:=round_ex (a*d-e*f) (a*b-f^2) hA
        have hH2:4*(a*d-e*f+k*(a*b-f^2))^2 ≤ (a*b-f^2)^2:=by
          nlinarith
        have hid:(a*b-f^2)*(a*(c+2*k*d+k^2*b)-(e+k*f)^2)
            = a+(a*d-e*f+k*(a*b-f^2))^2:=by
          linear_combination a*hdet
        have hpos:0 < a*(c+2*k*d+k^2*b)-(e+k*f)^2:=by
          have:0 < (a*b-f^2)*(a*(c+2*k*d+k^2*b)-(e+k*f)^2):=by
            nlinarith [sq_nonneg (a*d-e*f+k*(a*b-f^2))]
          exact (mul_pos_iff_of_pos_left hA).mp this
        have hlt:a*(c+2*k*d+k^2*b)-(e+k*f)^2 < a*b-f^2:=by
          by_contra hc
          have : (a*b-f^2)*(a*b-f^2)
              ≤ (a*b-f^2)*(a*(c+2*k*d+k^2*b)-(e+k*f)^2):=by
            nlinarith
          nlinarith
        have key:=ih a (c+2*k*d+k^2*b) b (d+k*b) f (e+k*f) ha hpos
          (by linear_combination hdet) (by omega)
        intro x y z hgcd
        obtain ⟨u,v,w,h,hg⟩:=key x z (y-k*z) (by rw [gcd3_swap_yz,hgcd])
        exact ⟨u,v,w,by rw [h]; ring,hg⟩
      · have ha1:a=1:=by
          by_contra hne
          have h2a:2 ≤ a:=by omega
          have h3:3 ≤ a*b-f^2:=by nlinarith
          nlinarith
        subst ha1
        have hA1:1*b-f^2=1:=by nlinarith
        have hb:b=1+f^2:=by linarith
        subst hb
        intro x y z hgcd
        exact ⟨x+f*y+e*z,y+(d-e*f)*z,z,
          by linear_combination (-(z^2))*hdet,by rw [gcd3_shear,hgcd]⟩
private theorem of_sqrt_prim (m δ t s:ℤ) (hδ:0 < δ) (hb:0 < δ*m-1)
    (h:t^2+δ=(δ*m-1)*s) :
    ∃ u v w:ℤ,u^2+v^2+w^2=m ∧
      Nat.gcd u.natAbs (Nat.gcd v.natAbs w.natAbs)=1:=by
  have hs:0 < s:=by
    have:0 < (δ*m-1)*s:=by nlinarith [sq_nonneg t]
    exact (mul_pos_iff_of_pos_left hb).mp this
  have hA:s*(δ*m-1)-t^2=δ:=by linarith
  have key:=red_prim _ s (δ*m-1) m 0 1 t hs (by rw [hA]; exact hδ)
    (by linear_combination m*hA) le_rfl 0 0 1 (by decide)
  obtain ⟨u,v,w,h,hg⟩:=key
  exact ⟨u,v,w,by rw [h]; ring,hg⟩
private theorem sqrt_of_jac (δ p:ℕ) (hp:p.Prime) (h:J(-(δ:ℤ) | p)=1) :
    ∃ t s:ℤ,t^2+δ=p*s:=by
  have:=Fact.mk hp
  obtain ⟨r,hr⟩:=ZMod.isSquare_of_jacobiSym_eq_one h
  obtain ⟨t,rfl⟩:=ZMod.intCast_surjective r
  have:((t^2+δ:ℤ):ZMod p)=0:=by
    push_cast at hr ⊢
    rw [sq,← hr]; ring
  obtain ⟨s,hs⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
  exact ⟨t,s,hs⟩
private theorem jacE (δ p:ℕ) (hδ:δ % 4=1) (hp:p % 4=1) (hd:δ∣p+1) :
    J(-(δ:ℤ) | p)=1:=by
  have hpo:Odd p:=Nat.odd_iff.mpr (by omega)
  have hδo:Odd δ:=Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.neg _ hpo,χ₄_nat_one_mod_four hp,one_mul,
    jacobiSym.quadratic_reciprocity_one_mod_four hδ hpo]
  have:J((p:ℤ) | δ)=J(-1 | δ):=by
    apply jacobiSym.mod_left'
    exact Int.ModEq.eq ((Int.modEq_iff_dvd).mpr (by
      have:(δ:ℤ)∣((p+1:ℕ):ℤ):=Int.natCast_dvd_natCast.mpr hd
      have h2:(-1-(p:ℤ)) = -((p+1:ℕ):ℤ):=by push_cast; ring
      rw [h2]; exact (dvd_neg).mpr this))
  rw [this,jacobiSym.at_neg_one hδo,χ₄_nat_one_mod_four hδ]
private theorem jacO (δ p:ℕ) (hδ:δ % 8=1∨δ % 8=3) (hd:δ∣2*p+1)
    (h4:p % 4=1∨(δ % 4=3∧p % 4=3)):J(-(δ:ℤ) | p)=1:=by
  have hpo:Odd p:=Nat.odd_iff.mpr (by omega)
  have hδo:Odd δ:=Nat.odd_iff.mpr (by omega)
  have h1:J((p:ℤ) | δ)=1:=by
    have e1:J(-2*(p:ℤ) | δ)=J(1 | δ):=by
      apply jacobiSym.mod_left'
      exact Int.ModEq.eq ((Int.modEq_iff_dvd).mpr (by
        have:(δ:ℤ)∣((2*p+1:ℕ):ℤ):=Int.natCast_dvd_natCast.mpr hd
        have h2:(1-(-2*(p:ℤ)))=((2*p+1:ℕ):ℤ):=by push_cast; ring
        rw [h2]; exact this))
    rw [jacobiSym.mul_left,jacobiSym.at_neg_two hδo,jacobiSym.one_left,
      χ₈'_nat_eq_if_mod_eight] at e1
    have h2:δ % 2 ≠ 0:=by omega
    rcases hδ with h | h <;> simpa [h,h2] using e1
  have h2:=jacobiSym.quadratic_reciprocity_if (a:=δ) (b:=p) (by omega) (by omega)
  rw [jacobiSym.neg _ hpo,← h2,h1]
  rcases h4 with h | ⟨h,h'⟩
  · rw [χ₄_nat_one_mod_four h]
    have:¬ (δ % 4=3∧p % 4=3):=by omega
    simp [this]
  · rw [χ₄_nat_three_mod_four h']
    simp [h,h']
private theorem cop4 (r:ℕ) (h:r % 2=1):Nat.Coprime r 4:=by
  have e:=Nat.gcd_rec 4 r
  show Nat.gcd r 4=1
  rw [Nat.gcd_comm,e]
  rcases (by omega:r % 4=1∨r % 4=3) with h | h <;> rw [h] <;> norm_num
private theorem caseE_prim (m:ℕ) (hm:m % 4=2) :
    ∃ u v w:ℤ,u^2+v^2+w^2=m ∧
      Nat.gcd u.natAbs (Nat.gcd v.natAbs w.natAbs)=1:=by
  have hc:Nat.Coprime (m-1) (4*m):=by
    apply Nat.Coprime.mul_right (cop4 _ (by omega))
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-1,1,?_⟩
    have:((m-1:ℕ):ℤ)=(m:ℤ)-1:=by omega
    rw [this]; ring
  obtain ⟨p,-,hp,hmod⟩:=Nat.forall_exists_prime_gt_and_modEq 0 (q:=4*m) (by omega) hc
  have h1:p % (4*m)=m-1:=by
    rw [hmod,Nat.mod_eq_of_lt (by omega)]
  have h2:=Nat.div_add_mod p (4*m)
  rw [h1] at h2
  set j:=p/(4*m) with hj
  obtain ⟨x,hx⟩:∃ x,x=m*j:=⟨_,rfl⟩
  have h3:p=4*x+(m-1):=by rw [hx]; linarith
  have hδm:(4*j+1)*m=p+1:=by
    have:(4*j+1)*m=4*x+m:=by rw [hx]; ring
    omega
  have hJ:=jacE (4*j+1) p (by omega) (by omega) ⟨m,hδm.symm⟩
  obtain ⟨t,s,hts⟩:=sqrt_of_jac _ p hp hJ
  have hz:((4*j+1:ℕ):ℤ)*m-1=p:=by
    have:(((4*j+1)*m:ℕ):ℤ)=((p+1:ℕ):ℤ):=by rw [hδm]
    push_cast at this ⊢; linarith
  exact of_sqrt_prim m ((4*j+1:ℕ):ℤ) t s (by positivity)
    (by rw [hz]; exact_mod_cast hp.pos) (by rw [hz]; exact hts)
private theorem caseO_prim (m c r:ℕ) (hcm:c*m=2*r+1) (hc:c=1∨c=3) (hr:r % 2=1)
    (h4:r % 4=1∨(c=3∧r % 4=3)) :
    ∃ u v w:ℤ,u^2+v^2+w^2=m ∧
      Nat.gcd u.natAbs (Nat.gcd v.natAbs w.natAbs)=1:=by
  have hm0:0 < m:=by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hcm; omega
    · exact h
  have hcop:Nat.Coprime r (4*m):=by
    apply Nat.Coprime.mul_right (cop4 _ hr)
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-2,c,?_⟩
    have:((c*m:ℕ):ℤ)=((2*r+1:ℕ):ℤ):=by rw [hcm]
    push_cast at this; linarith
  obtain ⟨p,-,hp,hmod⟩:=Nat.forall_exists_prime_gt_and_modEq 0 (q:=4*m) (by omega) hcop
  have h1:p % (4*m)=r:=by
    rw [hmod,Nat.mod_eq_of_lt (by rcases hc with h | h <;> subst h <;> omega)]
  have h2:=Nat.div_add_mod p (4*m)
  rw [h1] at h2
  set j:=p/(4*m) with hj
  obtain ⟨x,hx⟩:∃ x,x=m*j:=⟨_,rfl⟩
  have h3:p=4*x+r:=by rw [hx]; linarith
  have hδm:(8*j+c)*m=2*p+1:=by
    have:(8*j+c)*m=8*x+c*m:=by rw [hx]; ring
    omega
  have hJ:=jacO (8*j+c) p (by omega) ⟨m,hδm.symm⟩ (by omega)
  obtain ⟨t,s,hts⟩:=sqrt_of_jac _ p hp hJ
  have hz:((8*j+c:ℕ):ℤ)*m-1=2*p:=by
    have:(((8*j+c)*m:ℕ):ℤ)=((2*p+1:ℕ):ℤ):=by rw [hδm]
    push_cast at this ⊢; linarith
  have hδ0:(0:ℤ) < ((8*j+c:ℕ):ℤ):=by
    have:0 < 8*j+c:=by omega
    exact_mod_cast this
  have hb:(0:ℤ) < ((8*j+c:ℕ):ℤ)*m-1:=by
    rw [hz]; have:=hp.pos; positivity
  obtain ⟨l,hl⟩:∃ l:ℤ,(p:ℤ)=2*l+1:=⟨(x:ℤ)*2+(r/2:ℕ),by omega⟩
  rcases Int.even_or_odd' s with ⟨k,rfl | rfl⟩
  · exact of_sqrt_prim m _ t k hδ0 hb (by rw [hz,hts]; ring)
  · exact of_sqrt_prim m _ (t+p) (k+t+l+1) hδ0 hb (by
      rw [hz]; linear_combination hts+(p:ℤ)*hl)
private theorem primitive_three_squares {m:ℕ} (hm:3 < m) (h4:¬ 4∣m) (h7:m % 8 ≠ 7) :
    ∃ x y z:ℤ,x^2+y^2+z^2=m ∧
      Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs)=1:=by
  by_cases he:m % 4=2
  · exact caseE_prim m he
  · by_cases h3:m % 8=3
    · exact caseO_prim m 1 ((m-1)/2) (by omega) (Or.inl rfl) (by omega) (by omega)
    · exact caseO_prim m 3 ((3*m-1)/2) (by omega) (Or.inr rfl) (by omega) (by omega)
private abbrev qmk (a b c d:ℚ):ℍ[ℚ]:=⟨a,b,c,d⟩
private lemma q_ext {a b:ℍ[ℚ]} (h0:a.re=b.re) (h1:a.imI=b.imI)
    (h2:a.imJ=b.imJ) (h3:a.imK=b.imK):a=b :=
  QuaternionAlgebra.ext h0 h1 h2 h3
private lemma q_re_add (a b:ℍ[ℚ]):(a+b).re=a.re+b.re:=rfl
private lemma q_imI_add (a b:ℍ[ℚ]):(a+b).imI=a.imI+b.imI:=rfl
private lemma q_imJ_add (a b:ℍ[ℚ]):(a+b).imJ=a.imJ+b.imJ:=rfl
private lemma q_imK_add (a b:ℍ[ℚ]):(a+b).imK=a.imK+b.imK:=rfl
private lemma q_re_neg (a:ℍ[ℚ]):(-a).re = -a.re:=rfl
private lemma q_imI_neg (a:ℍ[ℚ]):(-a).imI = -a.imI:=rfl
private lemma q_imJ_neg (a:ℍ[ℚ]):(-a).imJ = -a.imJ:=rfl
private lemma q_imK_neg (a:ℍ[ℚ]):(-a).imK = -a.imK:=rfl
private lemma q_re_mul (a b:ℍ[ℚ]) :
    (a*b).re=a.re*b.re-a.imI*b.imI-a.imJ*b.imJ-a.imK*b.imK:=by
  change a.re*b.re+(-1)*a.imI*b.imI+(-1)*a.imJ*b.imJ +
    0*(-1)*a.imJ*b.imK-(-1)*(-1)*a.imK*b.imK = _
  ring
private lemma q_imI_mul (a b:ℍ[ℚ]) :
    (a*b).imI=a.re*b.imI+a.imI*b.re+a.imJ*b.imK-a.imK*b.imJ:=by
  change a.re*b.imI+a.imI*b.re+0*a.imI*b.imI -
    (-1)*a.imJ*b.imK+(-1)*a.imK*b.imJ = _
  ring
private lemma q_imJ_mul (a b:ℍ[ℚ]) :
    (a*b).imJ=a.re*b.imJ-a.imI*b.imK+a.imJ*b.re+a.imK*b.imI:=by
  change a.re*b.imJ+(-1)*a.imI*b.imK+a.imJ*b.re +
    0*a.imJ*b.imI-(-1)*a.imK*b.imI = _
  ring
private lemma q_imK_mul (a b:ℍ[ℚ]) :
    (a*b).imK=a.re*b.imK+a.imI*b.imJ-a.imJ*b.imI+a.imK*b.re:=by
  change a.re*b.imK+a.imI*b.imJ+0*a.imI*b.imK -
    a.imJ*b.imI+a.imK*b.re = _
  ring
private lemma q_re_coe (r:ℚ):(r:ℍ[ℚ]).re=r:=rfl
private lemma q_imI_coe (r:ℚ):(r:ℍ[ℚ]).imI=0:=rfl
private lemma q_imJ_coe (r:ℚ):(r:ℍ[ℚ]).imJ=0:=rfl
private lemma q_imK_coe (r:ℚ):(r:ℍ[ℚ]).imK=0:=rfl
private lemma q_re_smul (r:ℚ) (a:ℍ[ℚ]):(r • a).re=r*a.re:=rfl
private lemma q_imI_smul (r:ℚ) (a:ℍ[ℚ]):(r • a).imI=r*a.imI:=rfl
private lemma q_imJ_smul (r:ℚ) (a:ℍ[ℚ]):(r • a).imJ=r*a.imJ:=rfl
private lemma q_imK_smul (r:ℚ) (a:ℍ[ℚ]):(r • a).imK=r*a.imK:=rfl
private lemma coe_natCast_comm (n:ℕ) (a:ℍ[ℚ]):(n:ℍ[ℚ])*a=a*(n:ℍ[ℚ]):=by
  rw [show (n:ℍ[ℚ])=((n:ℚ):ℍ[ℚ]) by push_cast; rfl]
  exact Quaternion.coe_commutes _ _
private lemma coe_intCast_comm (n:ℤ) (a:ℍ[ℚ]):(n:ℍ[ℚ])*a=a*(n:ℍ[ℚ]):=by
  rw [show (n:ℍ[ℚ])=((n:ℚ):ℍ[ℚ]) by push_cast; rfl]
  exact Quaternion.coe_commutes _ _
private lemma natCast_q_ne_zero {n:ℕ} (hn:n ≠ 0):(n:ℍ[ℚ]) ≠ 0:=by
  intro h
  have hr:((n:ℍ[ℚ]).re)=(0:ℍ[ℚ]).re:=congrArg (fun t:ℍ[ℚ] => t.re) h
  simp only [Quaternion.re_natCast,Quaternion.re_zero] at hr
  exact hn (by exact_mod_cast hr)
private lemma natCast_q_normSq (n:ℕ):(n:ℍ[ℚ]).normSq=(n:ℚ)^2:=by
  rw [Quaternion.normSq_def']; simp
private lemma intCast_q_normSq (n:ℤ):(n:ℍ[ℚ]).normSq=(n:ℚ)^2:=by
  rw [Quaternion.normSq_def']; simp
private lemma star_intCast_q (n:ℤ):star (n:ℍ[ℚ])=(n:ℍ[ℚ]):=by
  rw [← Quaternion.coe_intCast,Quaternion.star_coe]
private lemma star_natCast_q (n:ℕ):star (n:ℍ[ℚ])=(n:ℍ[ℚ]):=by
  rw [← Quaternion.coe_natCast,Quaternion.star_coe]
private lemma coe_int_q (n:ℤ):((n:ℚ):ℍ[ℚ])=(n:ℍ[ℚ]):=by push_cast; rfl
private lemma mul_natCast_comm (a:ℍ[ℚ]) (n:ℕ):a*(n:ℍ[ℚ])=(n:ℍ[ℚ])*a :=
  (coe_natCast_comm n a).symm
private lemma mul_intCast_comm (a:ℍ[ℚ]) (n:ℤ):a*(n:ℍ[ℚ])=(n:ℍ[ℚ])*a :=
  (coe_intCast_comm n a).symm
private lemma mul_coe_comm (a:ℍ[ℚ]) (r:ℚ):a*(r:ℍ[ℚ])=(r:ℍ[ℚ])*a :=
  (Quaternion.coe_commutes r a).symm
private lemma q_smul_eq (r:ℚ) (x:ℍ[ℚ]):r • x=qmk r 0 0 0*x:=by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
private lemma q_mul_qmk_comm (a:ℍ[ℚ]) (r:ℚ):a*qmk r 0 0 0=qmk r 0 0 0*a:=by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp <;> ring
private lemma q_smul_conj (r:ℚ) (g v:ℍ[ℚ]) :
    g*(r • v)*star g=r • (g*v*star g):=by
  rw [q_smul_eq,q_smul_eq,← mul_assoc g,q_mul_qmk_comm g r]; noncomm_ring
private lemma q_smul_nat_comm (n:ℕ) (r:ℚ) (x:ℍ[ℚ]) :
    (n:ℍ[ℚ])*(r • x)=(r*n) • x:=by
  rw [q_smul_eq,q_smul_eq,← mul_assoc]
  have h1:(n:ℍ[ℚ])*qmk r 0 0 0=qmk (r*n) 0 0 0 :=
    QuaternionAlgebra.ext (by simp; ring) (by simp) (by simp) (by simp)
  rw [h1]
private lemma qfield_add_mul_int (p q:ℤ) (a:ℕ) (b f:ℚ) (v₀:ℍ[ℚ]) :
    (p:ℍ[ℚ])*(a:ℍ[ℚ])+(q:ℍ[ℚ])*((b:ℍ[ℚ])+f • v₀) =
    (((p:ℚ)*a+q*b:ℚ):ℍ[ℚ])+(q*f) • v₀:=by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp <;> ring
private lemma sq_mod8 (t:ℤ):t^2 % 8=0∨t^2 % 8=1∨t^2 % 8=4:=by
  obtain ⟨k,hk⟩:∃ k:ℤ,t=4*k+t % 4:=⟨t/4,by omega⟩
  set r:=t % 4
  have hsq:t^2=8*(2*k^2+k*r)+r^2:=by rw [hk]; ring
  rcases (by omega:r=0∨r=1∨r=2∨r=3) with hr | hr | hr | hr <;>
    rw [hsq,hr] <;> omega
private lemma q_int_smul (k:ℤ) (z:ℍ[ℚ]):(k:ℚ) • z=k • z:=by
  rw [← Quaternion.coe_mul_eq_smul,zsmul_eq_mul]; push_cast; rfl
private def IsHurwitz (q:ℍ[ℚ]):Prop :=
  ∃ x y z w:ℤ,
    q=qmk ((x:ℚ)+(w:ℚ)/2) ((y:ℚ)+(w:ℚ)/2) ((z:ℚ)+(w:ℚ)/2) ((w:ℚ)/2)
private lemma isHurwitz_zero:IsHurwitz 0 :=
  ⟨0,0,0,0,q_ext (by simp) (by simp) (by simp) (by simp)⟩
private lemma isHurwitz_one:IsHurwitz 1 :=
  ⟨1,0,0,0,q_ext (by simp) (by simp) (by simp) (by simp)⟩
private lemma isHurwitz_intCast (n:ℤ):IsHurwitz (n:ℍ[ℚ]) :=
  ⟨n,0,0,0,q_ext (by simp) (by simp) (by simp) (by simp)⟩
private lemma isHurwitz_natCast (n:ℕ):IsHurwitz (n:ℍ[ℚ]) :=
  ⟨n,0,0,0,q_ext (by simp) (by simp) (by simp) (by simp)⟩
private lemma isHurwitz_of_int_coords (a b c d:ℤ) :
    IsHurwitz (qmk a b c d) :=
  ⟨a - d,b-d,c-d,2*d,
    q_ext (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)⟩
private lemma isHurwitz_add {a b:ℍ[ℚ]} (ha:IsHurwitz a) (hb:IsHurwitz b) :
    IsHurwitz (a+b):=by
  rcases ha with ⟨x₁,y₁,z₁,w₁,rfl⟩
  rcases hb with ⟨x₂,y₂,z₂,w₂,rfl⟩
  refine ⟨x₁+x₂,y₁+y₂,z₁+z₂,w₁+w₂,?_⟩
  refine q_ext ?_ ?_ ?_ ?_ <;>
    simp only [q_re_add,q_imI_add,q_imJ_add,q_imK_add] <;> push_cast <;> ring
private lemma isHurwitz_neg {a:ℍ[ℚ]} (ha:IsHurwitz a) :
    IsHurwitz (-a):=by
  rcases ha with ⟨x,y,z,w,rfl⟩
  refine ⟨-x,-y,-z,-w,?_⟩
  refine q_ext ?_ ?_ ?_ ?_ <;>
    simp only [q_re_neg,q_imI_neg,q_imJ_neg,q_imK_neg] <;> push_cast <;> ring
private lemma isHurwitz_sub {a b:ℍ[ℚ]} (ha:IsHurwitz a) (hb:IsHurwitz b) :
    IsHurwitz (a-b):=by
  rw [sub_eq_add_neg]
  exact isHurwitz_add ha (isHurwitz_neg hb)
private lemma isHurwitz_star {a:ℍ[ℚ]} (ha:IsHurwitz a) :
    IsHurwitz (star a):=by
  rcases ha with ⟨x,y,z,w,rfl⟩
  refine ⟨x+w,-y,-z,-w,?_⟩
  refine q_ext ?_ ?_ ?_ ?_ <;>
    simp only [Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star] <;>
    push_cast <;> ring
private lemma isHurwitz_mul {a b:ℍ[ℚ]} (ha:IsHurwitz a) (hb:IsHurwitz b) :
    IsHurwitz (a*b):=by
  rcases ha with ⟨x₁,y₁,z₁,w₁,rfl⟩
  rcases hb with ⟨x₂,y₂,z₂,w₂,rfl⟩
  refine ⟨
    x₁*x₂-y₁*y₂-y₁*z₂-y₁*w₂+z₁*y₂-z₁*z₂-w₁*z₂-w₁*w₂,
    x₁*y₂+y₁*x₂-y₁*z₂+z₁*y₂+z₁*w₂+w₁*y₂-w₁*z₂,
    x₁*z₂-y₁*z₂-y₁*w₂+z₁*x₂+z₁*y₂+z₁*w₂+w₁*y₂,
    x₁*w₂+2*y₁*z₂+y₁*w₂-2*z₁*y₂-z₁*w₂+w₁*x₂-w₁*y₂+w₁*z₂+w₁*w₂,
    ?_⟩
  refine q_ext ?_ ?_ ?_ ?_ <;>
    simp only [q_re_mul,q_imI_mul,q_imJ_mul,q_imK_mul] <;> push_cast <;> ring
private lemma isHurwitz_normSq_nat {a:ℍ[ℚ]} (ha:IsHurwitz a) :
    ∃ n:ℕ,a.normSq=(n:ℚ):=by
  rcases ha with ⟨x,y,z,w,rfl⟩
  have hnn:0 ≤ x^2+x*w+y^2+y*w+z^2+z*w+w^2:=by
    have h4:(0:ℤ) ≤ (2*x+w)^2+(2*y+w)^2+(2*z+w)^2+w^2:=by positivity
    linarith
  refine ⟨(x^2+x*w+y^2+y*w+z^2+z*w+w^2).toNat,?_⟩
  rw [Quaternion.normSq_def']
  have hcast:((x^2+x*w+y^2+y*w+z^2+z*w+w^2).toNat:ℤ) =
      x^2+x*w+y^2+y*w+z^2+z*w+w^2:=Int.toNat_of_nonneg hnn
  have hq:(((x^2+x*w+y^2+y*w+z^2+z*w+w^2).toNat:ℤ):ℚ) =
      ((x^2+x*w+y^2+y*w+z^2+z*w+w^2:ℤ):ℚ):=by rw [hcast]
  push_cast at hq ⊢
  linarith
private lemma isHurwitz_round_approx (u:ℍ[ℚ]) :
    ∃ q:ℍ[ℚ],IsHurwitz q∧(u-q).normSq < 1:=by
  let t₀:ℤ:=⌊u.re+1/2⌋
  let t₁:ℤ:=⌊u.imI+1/2⌋
  let t₂:ℤ:=⌊u.imJ+1/2⌋
  let t₃:ℤ:=⌊u.imK+1/2⌋
  have hbd:∀ r:ℚ,-(1/2:ℚ) ≤ r-(⌊r+1/2⌋:ℚ)∧r-(⌊r+1/2⌋:ℚ) < 1/2:=by
    intro r
    have h1:=Int.floor_le (r+1/2)
    have h2:=Int.lt_floor_add_one (r+1/2)
    constructor <;> linarith
  have hsq:∀ r:ℚ,(r-(⌊r+1/2⌋:ℚ))^2 ≤ 1/4:=by
    intro r
    obtain ⟨hlo,hhi⟩:=hbd r
    nlinarith
  let t:ℍ[ℚ]:=qmk t₀ t₁ t₂ t₃
  by_cases hlt:(u-t).normSq < 1
  · exact ⟨t,isHurwitz_of_int_coords t₀ t₁ t₂ t₃,hlt⟩
  · have hge:1 ≤ (u-t).normSq:=le_of_not_gt hlt
    have hnorm:(u-t).normSq =
        (u.re-t₀)^2+(u.imI-t₁)^2+(u.imJ-t₂)^2+(u.imK-t₃)^2:=by
      rw [Quaternion.normSq_def']; rfl
    have he0:(u.re-t₀)^2=1/4:=by
      have:=hsq u.re; have:=hsq u.imI; have:=hsq u.imJ; have:=hsq u.imK; linarith
    have he1:(u.imI-t₁)^2=1/4:=by
      have:=hsq u.re; have:=hsq u.imI; have:=hsq u.imJ; have:=hsq u.imK; linarith
    have he2:(u.imJ-t₂)^2=1/4:=by
      have:=hsq u.re; have:=hsq u.imI; have:=hsq u.imJ; have:=hsq u.imK; linarith
    have he3:(u.imK-t₃)^2=1/4:=by
      have:=hsq u.re; have:=hsq u.imI; have:=hsq u.imJ; have:=hsq u.imK; linarith
    have hhalf:∀ r:ℚ,(r-(⌊r+1/2⌋:ℚ))^2=1/4 → r=(⌊r+1/2⌋:ℚ)-1/2:=by
      intro r hr
      obtain ⟨hlo,hhi⟩:=hbd r
      have hf:(r - ⌊r+1/2⌋ - 1/2)*(r - ⌊r+1/2⌋ + 1/2)=0:=by linarith
      rcases mul_eq_zero.mp hf with h | h <;> linarith
    have hu0:=hhalf u.re he0
    have hu1:=hhalf u.imI he1
    have hu2:=hhalf u.imJ he2
    have hu3:=hhalf u.imK he3
    refine ⟨u,⟨t₀-t₃,t₁-t₃,t₂-t₃,2*t₃-1,?_⟩,?_⟩
    · refine q_ext ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
    · simp
private lemma hurwitz_div {a b:ℍ[ℚ]} (ha:IsHurwitz a) (hb:IsHurwitz b) (hb0:b ≠ 0) :
    ∃ q r:ℍ[ℚ],IsHurwitz q∧IsHurwitz r∧a=q*b+r∧r.normSq < b.normSq:=by
  have hbn:0 < b.normSq:=lt_of_le_of_ne Quaternion.normSq_nonneg
    (Ne.symm (Quaternion.normSq_ne_zero.mpr hb0))
  let u:ℍ[ℚ]:=(b.normSq⁻¹:ℚ) • (a*star b)
  obtain ⟨q,hqH,hlt⟩:=isHurwitz_round_approx u
  refine ⟨q,a-q*b,hqH,isHurwitz_sub ha (isHurwitz_mul hqH hb),by noncomm_ring,?_⟩
  have hmul:a-q*b=(u-q)*b:=by
    have hub:u*b=a:=by
      dsimp [u]
      rw [← Quaternion.coe_mul_eq_smul,mul_assoc,mul_assoc a (star b) b,Quaternion.star_mul_self b,
        ← Quaternion.coe_commutes (b.normSq:ℚ) a,← mul_assoc,
        ← Quaternion.coe_mul,inv_mul_cancel₀ hbn.ne',Quaternion.coe_one,one_mul]
    rw [sub_mul,hub]
  rw [hmul,map_mul]
  exact (mul_lt_iff_lt_one_left hbn).mpr hlt
private lemma hurwitz_rightGCD_aux:∀ n:ℕ,∀ a b:ℍ[ℚ],IsHurwitz a → IsHurwitz b →
    b.normSq ≤ (n:ℚ) →
    ∃ g u v x y:ℍ[ℚ],IsHurwitz g∧IsHurwitz u∧IsHurwitz v∧IsHurwitz x∧IsHurwitz y ∧
      g=u*a+v*b∧a=x*g∧b=y*g:=by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b ha hb hbn
    by_cases hb0:b=0
    · subst hb0
      exact ⟨a,1,0,1,0,ha,isHurwitz_one,isHurwitz_zero,isHurwitz_one,isHurwitz_zero,
        by simp,by simp,by simp⟩
    · obtain ⟨q,r,hqH,hrH,hdiv,hrlt⟩:=hurwitz_div ha hb hb0
      obtain ⟨nr,hnr⟩:=isHurwitz_normSq_nat hrH
      obtain ⟨nb,hnb⟩:=isHurwitz_normSq_nat hb
      have hrnb:nr < nb:=by
        have:(nr:ℚ) < (nb:ℚ):=by rw [← hnr,← hnb]; exact hrlt
        exact_mod_cast this
      have hnbn:nb ≤ n:=by
        have:(nb:ℚ) ≤ (n:ℚ):=by rw [← hnb]; exact hbn
        exact_mod_cast this
      obtain ⟨g,u,v,x,y,hgH,huH,hvH,hxH,hyH,hlin,hx,hy⟩ :=
        ih nr (lt_of_lt_of_le hrnb hnbn) b r hb hrH hnr.le
      refine ⟨g,v,u-v*q,q*x+y,x,hgH,hvH,
        isHurwitz_sub huH (isHurwitz_mul hvH hqH),
        isHurwitz_add (isHurwitz_mul hqH hxH) hyH,hxH,?_,?_,hx⟩
      · rw [hlin]
        have hr_eq:r=a-q*b:=eq_sub_of_add_eq' hdiv.symm
        rw [hr_eq]
        noncomm_ring
      · rw [hdiv,hx,hy]
        noncomm_ring
private lemma hurwitz_rightGCD {a b:ℍ[ℚ]} (ha:IsHurwitz a) (hb:IsHurwitz b) :
    ∃ g u v x y:ℍ[ℚ],IsHurwitz g∧IsHurwitz u∧IsHurwitz v∧IsHurwitz x∧IsHurwitz y ∧
      g=u*a+v*b∧a=x*g∧b=y*g:=by
  obtain ⟨nb,hnb⟩:=isHurwitz_normSq_nat hb
  exact hurwitz_rightGCD_aux nb a b ha hb hnb.le
private def u12Int (i:Fin 12):ℤ × ℤ × ℤ × ℤ :=
  match i.val with
  | 0 => (2,0,0,0)
  | 1 => (0,2,0,0)
  | 2 => (0,0,2,0)
  | 3 => (0,0,0,2)
  | 4 => (1,1,1,1)
  | 5 => (1,1,1,-1)
  | 6 => (1,1,-1,1)
  | 7 => (1,1,-1,-1)
  | 8 => (1,-1,1,1)
  | 9 => (1,-1,1,-1)
  | 10 => (1,-1,-1,1)
  | _ => (1,-1,-1,-1)
private def u12Q (i:Fin 12):ℍ[ℚ] :=
  let t:=u12Int i
  qmk ((t.1:ℚ)/2) ((t.2.1:ℚ)/2) ((t.2.2.1:ℚ)/2) ((t.2.2.2:ℚ)/2)
private lemma u12Q_isHurwitz (i:Fin 12):IsHurwitz (u12Q i):=by
  fin_cases i
  · exact ⟨1,0,0,0,by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q,u12Int] <;> norm_num⟩
  · exact ⟨0,1,0,0,by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q,u12Int] <;> norm_num⟩
  · exact ⟨0,0,1,0,by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q,u12Int] <;> norm_num⟩
  · exact ⟨-1,-1,-1,2,by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q,u12Int] <;> norm_num⟩
  · exact ⟨0,0,0,1,by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q,u12Int] <;> norm_num⟩
  · exact ⟨1,1,1,-1,by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q,u12Int] <;> norm_num⟩
  · exact ⟨0,0,-1,1,by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q,u12Int] <;> norm_num⟩
  · exact ⟨1,1,0,-1,by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q,u12Int] <;> norm_num⟩
  · exact ⟨0,-1,0,1,by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q,u12Int] <;> norm_num⟩
  · exact ⟨1,0,1,-1,by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q,u12Int] <;> norm_num⟩
  · exact ⟨0,-1,-1,1,by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q,u12Int] <;> norm_num⟩
  · exact ⟨1,0,0,-1,by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q,u12Int] <;> norm_num⟩
private lemma u12Q_normSq (i:Fin 12):(u12Q i).normSq=1:=by
  rw [Quaternion.normSq_def']
  fin_cases i <;> simp [u12Q,u12Int] <;> norm_num
private lemma u12Int_inj {i j:Fin 12} (h:u12Int i=u12Int j):i=j:=by
  revert i j h; decide
private lemma u12Int_ne_neg (i j:Fin 12) :
    u12Int i ≠ (- (u12Int j).1,- (u12Int j).2.1,- (u12Int j).2.2.1,- (u12Int j).2.2.2):=by
  revert i j; decide
private lemma u12Q_inj {i j:Fin 12} (h:u12Q i=u12Q j):i=j:=by
  apply u12Int_inj
  have h0:=congrArg (fun q:ℍ[ℚ] => q.re) h
  have h1:=congrArg (fun q:ℍ[ℚ] => q.imI) h
  have h2:=congrArg (fun q:ℍ[ℚ] => q.imJ) h
  have h3:=congrArg (fun q:ℍ[ℚ] => q.imK) h
  simp only [u12Q] at h0 h1 h2 h3
  have e0:(u12Int i).1=(u12Int j).1:=by exact_mod_cast show ((u12Int i).1:ℚ)=(u12Int j).1 by linarith
  have e1:(u12Int i).2.1=(u12Int j).2.1:=by exact_mod_cast show ((u12Int i).2.1:ℚ)=(u12Int j).2.1 by linarith
  have e2:(u12Int i).2.2.1=(u12Int j).2.2.1:=by exact_mod_cast show ((u12Int i).2.2.1:ℚ)=(u12Int j).2.2.1 by linarith
  have e3:(u12Int i).2.2.2=(u12Int j).2.2.2:=by exact_mod_cast show ((u12Int i).2.2.2:ℚ)=(u12Int j).2.2.2 by linarith
  ext <;> assumption
private lemma u12Q_ne_neg (i j:Fin 12):u12Q i ≠ -u12Q j:=by
  intro h
  apply u12Int_ne_neg i j
  have h0:=congrArg (fun q:ℍ[ℚ] => q.re) h
  have h1:=congrArg (fun q:ℍ[ℚ] => q.imI) h
  have h2:=congrArg (fun q:ℍ[ℚ] => q.imJ) h
  have h3:=congrArg (fun q:ℍ[ℚ] => q.imK) h
  simp only [u12Q,q_re_neg,q_imI_neg,q_imJ_neg,q_imK_neg] at h0 h1 h2 h3
  have e0:(u12Int i).1 = -(u12Int j).1:=by exact_mod_cast show ((u12Int i).1:ℚ) = -((u12Int j).1:ℚ) by linarith
  have e1:(u12Int i).2.1 = -(u12Int j).2.1:=by exact_mod_cast show ((u12Int i).2.1:ℚ) = -((u12Int j).2.1:ℚ) by linarith
  have e2:(u12Int i).2.2.1 = -(u12Int j).2.2.1:=by exact_mod_cast show ((u12Int i).2.2.1:ℚ) = -((u12Int j).2.2.1:ℚ) by linarith
  have e3:(u12Int i).2.2.2 = -(u12Int j).2.2.2:=by exact_mod_cast show ((u12Int i).2.2.2:ℚ) = -((u12Int j).2.2.2:ℚ) by linarith
  ext <;> assumption
private lemma sq_sum_eq_four_of_two {a b c d:ℤ}
    (h:a^2+b^2+c^2+d^2=4) (ha:a^2=4) :
    b=0∧c=0∧d=0:=by
  have hb0:b^2=0:=by nlinarith [sq_nonneg c,sq_nonneg d]
  have hc0:c^2=0:=by nlinarith [sq_nonneg b,sq_nonneg d]
  have hd0:d^2=0:=by nlinarith [sq_nonneg b,sq_nonneg c]
  exact ⟨sq_eq_zero_iff.mp hb0,sq_eq_zero_iff.mp hc0,sq_eq_zero_iff.mp hd0⟩
private lemma orbit_z_impossible {m:ℕ} (hm:3 < m) {x y z a b c d:ℤ}
    (hsum:x^2+y^2+z^2=m)
    (hgcd:Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs)=1)
    (hnorm4:a^2+b^2+c^2+d^2=4)
    (hpar:a % 2=d % 2∧b % 2=d % 2∧c % 2=d % 2)
    (e1:c*z=d*y) (e2:d*x=b*z) (e3:b*y=c*x)
    (ha_ne:a.natAbs ≠ 2):False:=by
  have ha_le:a.natAbs ≤ 2:=by
    have hsq:a^2 ≤ 4:=by nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg d]
    have hsq':(a.natAbs:ℤ)^2 ≤ 4:=by simpa [Int.natAbs_sq] using hsq
    by_contra! h
    have:(3:ℤ) ≤ a.natAbs:=by exact_mod_cast h
    nlinarith
  have ha1:a.natAbs=0∨a.natAbs=1:=by omega
  rcases ha1 with ha0' | ha1'
  · have ha0'':a=0:=Int.natAbs_eq_zero.mp ha0'
    have hb_even:2∣b:=by omega
    have hc_even:2∣c:=by omega
    have hd_even:2∣d:=by omega
    have hcases:(b=0∧c=0)∨(b=0∧d=0)∨(c=0∧d=0):=by
      rcases hb_even with ⟨b',rfl⟩
      rcases hc_even with ⟨c',rfl⟩
      rcases hd_even with ⟨d',rfl⟩
      rw [ha0''] at hnorm4
      have h1:b'^2+c'^2+d'^2=1:=by linarith
      have hbd1:∀ t:ℤ,t^2 ≤ 1 → t = -1∨t=0∨t=1:=fun t ht => by
        have hta:t.natAbs ≤ 1:=by
          by_contra! h
          have:(2:ℤ) ≤ t.natAbs:=by exact_mod_cast h
          rw [← Int.natAbs_sq] at ht; nlinarith
        rcases Int.natAbs_eq t with h | h <;> omega
      have hb'1:=hbd1 b' (by nlinarith [sq_nonneg c',sq_nonneg d'])
      have hc'1:=hbd1 c' (by nlinarith [sq_nonneg b',sq_nonneg d'])
      have hd'1:=hbd1 d' (by nlinarith [sq_nonneg b',sq_nonneg c'])
      rcases hb'1 with rfl | rfl | rfl <;> rcases hc'1 with rfl | rfl | rfl <;>
        rcases hd'1 with rfl | rfl | rfl <;> omega
    rcases hcases with ⟨hb0,hc0⟩ | ⟨hb0,hd0⟩ | ⟨hc0,hd0⟩
    · have hdne:d ≠ 0:=by intro hd0; rw [ha0'',hb0,hc0,hd0] at hnorm4; norm_num at hnorm4
      have hx0:x=0:=(mul_eq_zero.mp (show d*x=0 by rw [e2,hb0,zero_mul])).resolve_left hdne
      have hy0:y=0:=(mul_eq_zero.mp (show d*y=0 by rw [← e1,hc0,zero_mul])).resolve_left hdne
      rw [hx0,hy0] at hsum hgcd
      simp only [Int.natAbs_zero,Nat.gcd_zero_left] at hgcd
      have hz2:z^2=1:=by rw [← Int.natAbs_sq,hgcd]; norm_num
      have hmZ:(3:ℤ) < m:=by exact_mod_cast hm
      linarith
    · have hcne:c ≠ 0:=by intro hc0; rw [ha0'',hb0,hc0,hd0] at hnorm4; norm_num at hnorm4
      have hx0:x=0:=(mul_eq_zero.mp (show c*x=0 by rw [← e3,hb0,zero_mul])).resolve_left hcne
      have hz0:z=0:=(mul_eq_zero.mp (show c*z=0 by rw [e1,hd0,zero_mul])).resolve_left hcne
      rw [hx0,hz0] at hsum hgcd
      simp only [Int.natAbs_zero,Nat.gcd_zero_left,Nat.gcd_zero_right] at hgcd
      have hy2:y^2=1:=by rw [← Int.natAbs_sq,hgcd]; norm_num
      have hmZ:(3:ℤ) < m:=by exact_mod_cast hm
      linarith
    · have hbne:b ≠ 0:=by intro hb0; rw [ha0'',hb0,hc0,hd0] at hnorm4; norm_num at hnorm4
      have hy0:y=0:=(mul_eq_zero.mp (show b*y=0 by rw [e3,hc0,zero_mul])).resolve_left hbne
      have hz0:z=0:=(mul_eq_zero.mp (show b*z=0 by rw [← e2,hd0,zero_mul])).resolve_left hbne
      rw [hy0,hz0] at hsum hgcd
      simp only [Int.natAbs_zero,Nat.gcd_zero_right] at hgcd
      have hx2:x^2=1:=by rw [← Int.natAbs_sq,hgcd]; norm_num
      have hmZ:(3:ℤ) < m:=by exact_mod_cast hm
      linarith
  · have ha1sq:a^2=1:=by
      have:(a.natAbs:ℤ)^2=1:=by rw [ha1']; norm_num
      rwa [Int.natAbs_sq] at this
    have hb_odd:b % 2=1:=by
      have ha_odd:a % 2=1:=by rcases Int.natAbs_eq a with h | h <;> omega
      omega
    have hc_odd:c % 2=1:=by omega
    have hd_odd:d % 2=1:=by omega
    have hsq_ge1:∀ t:ℤ,t % 2=1 → 1 ≤ t^2:=fun t ht => by
      rcases (by omega:t ≤ -1∨1 ≤ t) with h | h <;> nlinarith
    have hb1ge:1 ≤ b^2:=hsq_ge1 b hb_odd
    have hc1ge:1 ≤ c^2:=hsq_ge1 c hc_odd
    have hd1ge:1 ≤ d^2:=hsq_ge1 d hd_odd
    have hb1:b^2=1:=by linarith
    have hc1:c^2=1:=by linarith
    have hd1:d^2=1:=by linarith
    have hxy:x.natAbs=y.natAbs:=by
      have hsq1:(b*y)^2=(c*x)^2:=by rw [e3]
      have hsq2:b^2*y^2=c^2*x^2:=by linear_combination hsq1
      rw [hb1,hc1,one_mul,one_mul] at hsq2
      have hsq3:(x.natAbs:ℤ)^2=(y.natAbs:ℤ)^2:=by
        rw [Int.natAbs_sq,Int.natAbs_sq]; exact hsq2.symm
      exact_mod_cast (sq_eq_sq₀ (Int.natCast_nonneg _) (Int.natCast_nonneg _)).mp hsq3
    have hyz:y.natAbs=z.natAbs:=by
      have hsq1:(c*z)^2=(d*y)^2:=by rw [e1]
      have hsq2:c^2*z^2=d^2*y^2:=by linear_combination hsq1
      rw [hc1,hd1,one_mul,one_mul] at hsq2
      have hsq3:(y.natAbs:ℤ)^2=(z.natAbs:ℤ)^2:=by
        rw [Int.natAbs_sq,Int.natAbs_sq]; exact hsq2.symm
      exact_mod_cast (sq_eq_sq₀ (Int.natCast_nonneg _) (Int.natCast_nonneg _)).mp hsq3
    rw [hxy,hyz,Nat.gcd_self,Nat.gcd_self] at hgcd
    have hz2:z^2=1:=by rw [← Int.natAbs_sq,hgcd]; norm_num
    have hx2:x^2=1:=by rw [← Int.natAbs_sq,hxy,hyz,hgcd]; norm_num
    have hy2:y^2=1:=by rw [← Int.natAbs_sq,hyz,hgcd]; norm_num
    have hmZ:(3:ℤ) < m:=by exact_mod_cast hm
    linarith
private lemma orbit_inj_of_gt_three {m:ℕ} (hm:3 < m) {x y z:ℤ}
    (hsum:x^2+y^2+z^2=m)
    (hgcd:Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs)=1)
    {i j:Fin 12}
    (heq:u12Q i*qmk 0 x y z*star (u12Q i)=u12Q j*qmk 0 x y z*star (u12Q j)) :
    i=j:=by
  let v:ℍ[ℚ]:=qmk 0 x y z
  let wi:=u12Q i
  let wj:=u12Q j
  have hwj:star wj*wj=1:=by rw [Quaternion.star_mul_self,u12Q_normSq]; rfl
  have hwi':star wi*wi=1:=by rw [Quaternion.star_mul_self,u12Q_normSq]; rfl
  have hwj':wj*star wj=1:=by rw [Quaternion.self_mul_star,u12Q_normSq]; rfl
  let w:=star wj*wi
  have hwH:IsHurwitz w:=isHurwitz_mul (isHurwitz_star (u12Q_isHurwitz j)) (u12Q_isHurwitz i)
  have hwn:w.normSq=1:=by
    dsimp [w]; rw [map_mul,Quaternion.normSq_star,u12Q_normSq,u12Q_normSq,mul_one]
  have hcomm:w*v=v*w:=by
    calc w*v=star wj*(wi*v*(star wi*wi)):=by dsimp [w]; rw [hwi']; noncomm_ring
      _ = star wj*((wi*v*star wi)*wi):=by noncomm_ring
      _ = star wj*((wj*v*star wj)*wi):=by rw [heq]
      _ = (star wj*wj)*v*(star wj*wi):=by noncomm_ring
      _ = v*w:=by rw [hwj,one_mul]
  rcases hwH with ⟨hx,hy,hz,hw,hweq⟩
  obtain ⟨a,ha_def⟩:∃ a:ℤ,a=2*hx+hw:=⟨_,rfl⟩
  obtain ⟨b,hb_def⟩:∃ b:ℤ,b=2*hy+hw:=⟨_,rfl⟩
  obtain ⟨c,hc_def⟩:∃ c:ℤ,c=2*hz+hw:=⟨_,rfl⟩
  obtain ⟨d,hd_def⟩:∃ d:ℤ,d=hw:=⟨_,rfl⟩
  have ha:(w.re:ℚ)=(a:ℚ)/2:=by rw [hweq,ha_def]; push_cast; ring
  have hb:(w.imI:ℚ)=(b:ℚ)/2:=by rw [hweq,hb_def]; push_cast; ring
  have hc:(w.imJ:ℚ)=(c:ℚ)/2:=by rw [hweq,hc_def]; push_cast; ring
  have hd:(w.imK:ℚ)=(d:ℚ)/2:=by rw [hweq,hd_def]
  have hnorm4:a^2+b^2+c^2+d^2=4:=by
    have hn:=hwn
    rw [Quaternion.normSq_def',ha,hb,hc,hd] at hn
    exact_mod_cast show (a:ℚ)^2+b^2+c^2+d^2=4 by linear_combination 4*hn
  have hci:=congrArg (fun q:ℍ[ℚ] => q.imI) hcomm
  have hcj:=congrArg (fun q:ℍ[ℚ] => q.imJ) hcomm
  have hck:=congrArg (fun q:ℍ[ℚ] => q.imK) hcomm
  simp only [q_imI_mul,q_imJ_mul,q_imK_mul,ha,hb,hc,hd] at hci hcj hck
  dsimp [v] at hci hcj hck
  have e1:c*z=d*y:=by
    exact_mod_cast show (c:ℚ)*z=d*y by linear_combination hci
  have e2:d*x=b*z:=by
    exact_mod_cast show (d:ℚ)*x=b*z by linear_combination hcj
  have e3:b*y=c*x:=by
    exact_mod_cast show (b:ℚ)*y=c*x by linear_combination hck
  have hpar:a % 2=d % 2∧b % 2=d % 2∧c % 2=d % 2:=by omega
  by_cases ha0:a.natAbs=2
  · have ha2_sq:a^2=4:=by
      have:(a.natAbs:ℤ)^2=4:=by rw [ha0]; norm_num
      rwa [Int.natAbs_sq] at this
    obtain ⟨hb0,hc0,hd0⟩:=sq_sum_eq_four_of_two hnorm4 ha2_sq
    have hw_pm:w=1∨w = -1:=by
      rcases Int.natAbs_eq a with ha2 | ha2
      · left; rw [show (1:ℍ[ℚ])=qmk 1 0 0 0 from rfl]
        exact q_ext (by rw [ha,ha2,ha0]; norm_num) (by rw [hb,hb0]; norm_num)
          (by rw [hc,hc0]; norm_num) (by rw [hd,hd0]; norm_num)
      · right; rw [show (-1:ℍ[ℚ])=qmk (-1) 0 0 0 from rfl]
        exact q_ext (by rw [ha,ha2,ha0]; norm_num) (by rw [hb,hb0]; norm_num)
          (by rw [hc,hc0]; norm_num) (by rw [hd,hd0]; norm_num)
    rcases hw_pm with hw1 | hwm1
    · apply u12Q_inj
      show wi=wj
      calc wi=wj*w:=by dsimp [w]; rw [← mul_assoc,hwj',one_mul]
        _ = wj:=by rw [hw1,mul_one]
    · exfalso
      apply u12Q_ne_neg i j
      show wi = -wj
      calc wi=wj*w:=by dsimp [w]; rw [← mul_assoc,hwj',one_mul]
        _ = -wj:=by rw [hwm1,mul_neg_one]
  · exact (orbit_z_impossible hm hsum hgcd hnorm4 hpar e1 e2 e3 ha0).elim
private lemma mod4_sum_inv {g:ℍ[ℚ]} (hg:IsHurwitz g) {A:ℕ} (hng:g.normSq=A) (hAodd:A % 2=1)
    {x₀ y₀ z₀ x y z:ℤ} (hx₀:x₀ % 2=1) (hy₀:y₀ % 2=1) (hz₀:z₀ % 2=1)
    (heq:g*qmk 0 x₀ y₀ z₀*star g=(A:ℚ) • qmk 0 x y z) :
    (x+y+z) % 4=(x₀+y₀+z₀) % 4:=by
  rcases hg with ⟨hx,hy,hz,hw,rfl⟩
  let g0:=qmk ((hx:ℚ)+(hw:ℚ)/2) ((hy:ℚ)+(hw:ℚ)/2)
    ((hz:ℚ)+(hw:ℚ)/2) ((hw:ℚ)/2)
  have h1:=congrArg (fun q:ℍ[ℚ] => q.imI) heq
  have h2:=congrArg (fun q:ℍ[ℚ] => q.imJ) heq
  have h3:=congrArg (fun q:ℍ[ℚ] => q.imK) heq
  have hsumQ:(g0*qmk 0 x₀ y₀ z₀*star g0).imI +
      (g0*qmk 0 x₀ y₀ z₀*star g0).imJ+(g0*qmk 0 x₀ y₀ z₀*star g0).imK =
      (A:ℚ)*((x+y+z:ℤ):ℚ):=by
    dsimp only [g0] at ⊢
    rw [h1,h2,h3]
    simp only [q_imI_smul,q_imJ_smul,q_imK_smul]
    push_cast; ring
  have hngZ:hx^2+hx*hw+hy^2+hy*hw+hz^2+hz*hw+hw^2=(A:ℤ):=by
    have hn:=hng
    rw [Quaternion.normSq_def'] at hn
    dsimp [g0] at hn
    exact_mod_cast show ((hx^2+hx*hw+hy^2+hy*hw+hz^2+hz*hw+hw^2:ℤ):ℚ)=A by
      push_cast; linarith
  obtain ⟨ax,hax⟩:∃ ax:ℤ,x₀=2*ax+1:=⟨(x₀-1)/2,by omega⟩
  obtain ⟨ay,hay⟩:∃ ay:ℤ,y₀=2*ay+1:=⟨(y₀-1)/2,by omega⟩
  obtain ⟨az,haz⟩:∃ az:ℤ,z₀=2*az+1:=⟨(z₀-1)/2,by omega⟩
  let Q:ℤ :=
    (-hy^2+hy*hz-hz^2)
    + ax*(-hx*hz+hy*hz+hy*hw-hz^2-hz*hw)
    + ay*(hx*hy-hy^2+hy*hz+hz*hw)
    + az*(-hx*hy+hx*hz-hy^2-hy*hw-hz^2)
  have hpolyQ:(g0*qmk 0 x₀ y₀ z₀*star g0).imI +
      (g0*qmk 0 x₀ y₀ z₀*star g0).imJ+(g0*qmk 0 x₀ y₀ z₀*star g0).imK =
      ((A:ℤ)*(x₀+y₀+z₀)+4*Q:ℤ):=by
    rw [← hngZ,hax,hay,haz]
    dsimp only [g0,Q]
    simp only [q_imI_mul,q_imJ_mul,q_imK_mul,q_re_mul,
      Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star]
    push_cast
    ring
  have hZ:(A:ℤ)*(x+y+z)=(A:ℤ)*(x₀+y₀+z₀)+4*Q:=by
    exact_mod_cast hsumQ.symm.trans hpolyQ
  have hdiff:(A:ℤ)*((x+y+z)-(x₀+y₀+z₀))=4*Q:=by linarith
  have h4:(4:ℤ)∣(x+y+z)-(x₀+y₀+z₀):=by
    have hcop:IsCoprime (A:ℤ) 4:=by
      have hA2:(A:ℤ)^2 % 4=1:=by
        rcases (by omega:(A:ℤ) % 4=1∨(A:ℤ) % 4=3) with h | h
        · rw [sq,Int.mul_emod,h]; norm_num
        · rw [sq,Int.mul_emod,h]; norm_num
      have h4dvd:(4:ℤ)∣1-(A:ℤ)^2:=Int.dvd_of_emod_eq_zero (by omega)
      refine ⟨(A:ℤ),(1-(A:ℤ)^2)/4,?_⟩
      have:=Int.mul_ediv_cancel' h4dvd
      linarith
    exact hcop.symm.dvd_of_dvd_mul_left ⟨Q,hdiff⟩
  omega
private def reducedFormsSet (D:ℕ):Set (ℕ × ℤ × ℕ) :=
  {q | 0 < q.1∧q.1 ≤ q.2.2∧q.2.1.natAbs ≤ q.1 ∧
    ((q.2.1.natAbs=q.1∨q.1=q.2.2) → 0 ≤ q.2.1) ∧
    (4:ℤ)*(q.1:ℤ)*(q.2.2:ℤ)-q.2.1^2=(D:ℤ) ∧
    Nat.gcd q.1 (Nat.gcd q.2.1.natAbs q.2.2)=1}
private def signedRepsSet (n:ℕ):Set (ℤ × ℤ × ℤ) :=
  {t | t.1^2+t.2.1^2+t.2.2^2=(n:ℤ) ∧
    Nat.gcd t.1.natAbs (Nat.gcd t.2.1.natAbs t.2.2.natAbs)=1}
private def alphaOf (m:ℕ) (v₀:ℍ[ℚ]) (q:ℕ × ℤ × ℕ):ℍ[ℚ] :=
  if m % 8=3 then (((q.2.1:ℚ)/2:ℚ):ℍ[ℚ])+(1/2:ℚ) • v₀
  else (((q.2.1/2:ℤ):ℚ):ℍ[ℚ])+v₀
private lemma mod8_3_odd_coords {m:ℕ} {x y z:ℤ} (hm:m % 8=3)
    (h:x^2+y^2+z^2=(m:ℤ)) :
    x % 2=1∧y % 2=1∧z % 2=1:=by
  have tab:∀ a b c:Fin 8,(a.val^2+b.val^2+c.val^2) % 8=3 →
      a.val % 2=1∧b.val % 2=1∧c.val % 2=1:=by decide
  have hx:x.natAbs^2+y.natAbs^2+z.natAbs^2=m:=by
    exact_mod_cast show (x.natAbs:ℤ)^2+y.natAbs^2+z.natAbs^2=m by
      simpa [Int.natCast_natAbs,sq_abs] using h
  have hm8:((x.natAbs % 8)^2+(y.natAbs % 8)^2+(z.natAbs % 8)^2) % 8=3:=by
    have h1:=Nat.mod_modEq x.natAbs 8
    have h2:=Nat.mod_modEq y.natAbs 8
    have h3:=Nat.mod_modEq z.natAbs 8
    have hsum:=((h1.pow 2).add (h2.pow 2)).add (h3.pow 2)
    rw [Nat.ModEq,hx,hm] at hsum
    exact hsum
  obtain ⟨h1,h2,h3⟩:=tab ⟨x.natAbs % 8,Nat.mod_lt _ (by decide)⟩
    ⟨y.natAbs % 8,Nat.mod_lt _ (by decide)⟩ ⟨z.natAbs % 8,Nat.mod_lt _ (by decide)⟩ hm8
  have ha:∀ t:ℤ,t.natAbs % 8 % 2=1 → t % 2=1:=by
    intro t ht
    rcases Int.natAbs_eq t with he | he <;> omega
  exact ⟨ha x h1,ha y h2,ha z h3⟩
private lemma alphaOf_isHurwitz {m D:ℕ} {x₀ y₀ z₀:ℤ}
    (hv₀:x₀^2+y₀^2+z₀^2=(m:ℤ))
    (hD:D=if m % 8=3 then m else 4*m)
    {q:ℕ × ℤ × ℕ} (hq:q∈reducedFormsSet D) :
    IsHurwitz (alphaOf m (qmk 0 x₀ y₀ z₀) q):=by
  have hdisc:=hq.2.2.2.2.1
  rw [hD] at hdisc
  by_cases h3:m % 8=3
  · rw [if_pos h3] at hdisc
    obtain ⟨hx,hy,hz⟩:=mod8_3_odd_coords h3 hv₀
    have hB:q.2.1 % 2=1:=by
      rcases Int.emod_two_eq_zero_or_one q.2.1 with h | h
      · obtain ⟨k,hk⟩:=Int.dvd_of_emod_eq_zero h
        have:4*((q.1:ℤ)*q.2.2-k^2)=m:=by rw [hk] at hdisc; linarith
        omega
      · exact h
    obtain ⟨kb,hkb⟩:∃ kb:ℤ,q.2.1=2*kb+1:=⟨(q.2.1-1)/2,by omega⟩
    obtain ⟨kx,hkx⟩:∃ kx:ℤ,x₀=2*kx+1:=⟨(x₀-1)/2,by omega⟩
    obtain ⟨ky,hky⟩:∃ ky:ℤ,y₀=2*ky+1:=⟨(y₀-1)/2,by omega⟩
    obtain ⟨kz,hkz⟩:∃ kz:ℤ,z₀=2*kz+1:=⟨(z₀-1)/2,by omega⟩
    refine ⟨kb-kz,kx-kz,ky-kz,2*kz+1,?_⟩
    simp only [alphaOf,h3,if_true]
    refine q_ext ?_ ?_ ?_ ?_ <;>
      simp only [q_re_add,q_imI_add,q_imJ_add,q_imK_add,
        q_re_coe,q_imI_coe,q_imJ_coe,q_imK_coe,
        q_re_smul,q_imI_smul,q_imJ_smul,q_imK_smul] <;>
      push_cast [hkb,hkx,hky,hkz] <;> ring
  · rw [if_neg h3] at hdisc
    simp only [alphaOf,h3,if_false]
    refine isHurwitz_add (isHurwitz_intCast _) (isHurwitz_of_int_coords 0 x₀ y₀ z₀)
private lemma alphaOf_norm_and_sq {m D:ℕ} {x₀ y₀ z₀:ℤ}
    (hv₀:x₀^2+y₀^2+z₀^2=(m:ℤ))
    (hD:D=if m % 8=3 then m else 4*m)
    {q:ℕ × ℤ × ℕ} (hq:q∈reducedFormsSet D) :
    let α:=alphaOf m (qmk 0 x₀ y₀ z₀) q
    α.normSq=(q.1:ℚ)*(q.2.2:ℚ) ∧
    α^2=(q.2.1:ℚ) • α-((q.1*q.2.2:ℕ):ℍ[ℚ]) ∧
    α+star α=(q.2.1:ℍ[ℚ]):=by
  have hdisc:=hq.2.2.2.2.1
  rw [hD] at hdisc
  have hv₀q:(x₀:ℚ)^2+y₀^2+z₀^2=m:=by exact_mod_cast hv₀
  by_cases h3:m % 8=3
  · rw [if_pos h3] at hdisc
    have hdiscQ:(4:ℚ)*q.1*q.2.2-q.2.1^2=m:=by exact_mod_cast hdisc
    simp only [alphaOf,h3,if_true]
    refine ⟨?_,?_,?_⟩
    · rw [Quaternion.normSq_def']
      simp only [q_re_add,q_imI_add,q_imJ_add,q_imK_add,q_re_coe,q_imI_coe,q_imJ_coe,q_imK_coe,
        q_re_smul,q_imI_smul,q_imJ_smul,q_imK_smul]; linarith
    · rw [sq]
      refine q_ext ?_ ?_ ?_ ?_
      · simp; linarith
      · simp; ring
      · simp; ring
      · simp; ring
    · refine q_ext ?_ ?_ ?_ ?_ <;> simp
  · rw [if_neg h3] at hdisc
    have hBeven:(2:ℤ)∣q.2.1:=by
      rcases Int.emod_two_eq_zero_or_one q.2.1 with h | h
      · exact Int.dvd_of_emod_eq_zero h
      · obtain ⟨k,hk⟩:∃ k:ℤ,q.2.1=2*k+1:=⟨(q.2.1-1)/2,by omega⟩
        rw [hk] at hdisc; push_cast at hdisc
        have:4*((q.1:ℤ)*q.2.2-k*(k+1)-m)=1:=by linarith
        omega
    have hBdiv:((q.2.1/2:ℤ):ℚ)=(q.2.1:ℚ)/2:=by
      obtain ⟨k,hk⟩:=hBeven
      rw [hk,Int.mul_ediv_cancel_left _ (by decide)]; push_cast; ring
    have hdiscQ:(4:ℚ)*q.1*q.2.2-q.2.1^2=4*m:=by exact_mod_cast hdisc
    simp only [alphaOf,h3,if_false]
    refine ⟨?_,?_,?_⟩
    · rw [Quaternion.normSq_def']
      simp [hBdiv]; linarith
    · rw [sq]
      refine q_ext ?_ ?_ ?_ ?_
      · simp [hBdiv]; nlinarith [hdiscQ,hv₀q]
      · simp [hBdiv]; ring
      · simp [hBdiv]; ring
      · simp [hBdiv]; ring
    · refine q_ext ?_ ?_ ?_ ?_
      · simp [hBdiv]
      · simp
      · simp
      · simp
private lemma not_four_dvd_AC {m D:ℕ} (h4:¬ 4∣m) (h7:m % 8 ≠ 7)
    (hD:D=if m % 8=3 then m else 4*m)
    {q:ℕ × ℤ × ℕ} (hq:q∈reducedFormsSet D) :
    ¬ 4∣q.1*q.2.2:=by
  have hdisc:=hq.2.2.2.2.1
  rw [hD] at hdisc
  by_cases h3:m % 8=3
  · rw [if_pos h3] at hdisc
    have hB:q.2.1 % 2=1:=by
      rcases Int.emod_two_eq_zero_or_one q.2.1 with h | h
      · obtain ⟨k,hk⟩:=Int.dvd_of_emod_eq_zero h
        have:4*((q.1:ℤ)*q.2.2-k^2)=m:=by rw [hk] at hdisc; linarith
        omega
      · exact h
    obtain ⟨k,hk⟩:∃ k:ℤ,q.2.1=2*k+1:=⟨(q.2.1-1)/2,by omega⟩
    have hsq:q.2.1^2=8*(k*(k+1)/2)+1:=by
      have hev:Even (k*(k+1)):=Int.even_mul_succ_self k
      obtain ⟨t,ht⟩:=hev
      have ht2:k*(k+1)/2=t:=by omega
      rw [hk,ht2,show (2*k+1)^2=4*(k*(k+1))+1 by ring,ht]; ring
    intro hdv
    obtain ⟨s,hs⟩:=hdv
    have:(4:ℤ)*(q.1:ℤ)*(q.2.2:ℤ)=16*(s:ℤ):=by
      have:(q.1:ℤ)*q.2.2=4*s:=by exact_mod_cast hs
      linarith
    omega
  · rw [if_neg h3] at hdisc
    intro hdv
    obtain ⟨k,hk⟩:∃ k:ℤ,q.2.1=2*k:=by
      rcases Int.emod_two_eq_zero_or_one q.2.1 with h | h
      · exact Int.dvd_of_emod_eq_zero h
      · obtain ⟨t,ht⟩:∃ t:ℤ,q.2.1=2*t+1:=⟨(q.2.1-1)/2,by omega⟩
        rw [ht] at hdisc; push_cast at hdisc
        have:4*((q.1:ℤ)*q.2.2-t*(t+1)-m)=1:=by linarith
        omega
    obtain ⟨s,hs⟩:=hdv
    have h1:4*(s:ℤ)-k^2=(m:ℤ):=by
      have hsZ:(q.1:ℤ)*q.2.2=4*s:=by exact_mod_cast hs
      rw [hk] at hdisc; push_cast at hdisc
      linarith
    have hk2:k^2 % 4=0∨k^2 % 4=1:=by
      rcases Int.emod_two_eq_zero_or_one k with h | h
      · obtain ⟨t,ht⟩:=Int.dvd_of_emod_eq_zero h
        rw [ht]; left; ring_nf; omega
      · obtain ⟨t,ht⟩:=show ∃ t:ℤ,k=2*t+1 from ⟨(k-1)/2,by omega⟩
        rw [ht]; right; ring_nf; omega
    omega
private lemma ideal_inter_int {m D:ℕ} (h4:¬ 4∣m) (_h7:m % 8 ≠ 7)
    (hD:D=if m % 8=3 then m else 4*m)
    {x₀ y₀ z₀:ℤ} (hv₀:x₀^2+y₀^2+z₀^2=(m:ℤ))
    (hgcd:Nat.gcd x₀.natAbs (Nat.gcd y₀.natAbs z₀.natAbs)=1)
    {q:ℕ × ℤ × ℕ} (hq:q∈reducedFormsSet D)
    {u v:ℍ[ℚ]} (hu:IsHurwitz u) (hv:IsHurwitz v)
    {k:ℤ} (hk:u*(q.1:ℍ[ℚ])+v*alphaOf m (qmk 0 x₀ y₀ z₀) q=(k:ℍ[ℚ])) :
    (q.1:ℤ)∣k:=by
  let v₀:=qmk 0 x₀ y₀ z₀
  let α:=alphaOf m v₀ q
  obtain ⟨hαnorm,_,hαtr⟩:=alphaOf_norm_and_sq hv₀ hD hq
  have hαH:=alphaOf_isHurwitz hv₀ hD hq
  have hApos:0 < q.1:=hq.1
  by_contra hnot
  let d:ℕ:=Nat.gcd k.natAbs q.1
  have hd_dvd_A:d∣q.1:=Nat.gcd_dvd_right _ _
  have hd_dvd_k:(d:ℤ)∣k:=Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hd_lt:d < q.1:=lt_of_le_of_ne (Nat.le_of_dvd hApos hd_dvd_A) (fun h => by
    apply hnot; rw [← h]; exact hd_dvd_k)
  let s_a:=Nat.gcdA k.natAbs q.1
  let s_b:=Nat.gcdB k.natAbs q.1
  have hbezN:(d:ℤ)=k.natAbs*s_a+q.1*s_b:=Nat.gcd_eq_gcd_ab k.natAbs q.1
  let sgn:ℤ:=if 0 ≤ k then 1 else -1
  have hsgn:(k.natAbs:ℤ)=sgn*k:=by
    dsimp [sgn]; rcases Int.natAbs_eq k with h | h <;> split_ifs <;> omega
  let u':ℍ[ℚ]:=((sgn*s_a:ℤ):ℍ[ℚ])*u+(s_b:ℍ[ℚ])
  let v':ℍ[ℚ]:=((sgn*s_a:ℤ):ℍ[ℚ])*v
  have hu':IsHurwitz u':=isHurwitz_add (isHurwitz_mul (isHurwitz_intCast _) hu) (isHurwitz_intCast _)
  have hv':IsHurwitz v':=isHurwitz_mul (isHurwitz_intCast _) hv
  have hd_eq:u'*(q.1:ℍ[ℚ])+v'*α=(d:ℍ[ℚ]):=by
    have hs1:((sgn*s_a:ℤ):ℍ[ℚ])*(k:ℍ[ℚ])=((k.natAbs*s_a:ℤ):ℍ[ℚ]):=by
      rw [← Int.cast_mul,hsgn]; congr 1; ring
    calc u' * (q.1:ℍ[ℚ])+v'*α
        = ((sgn*s_a:ℤ):ℍ[ℚ])*(u*(q.1:ℍ[ℚ])+v*α)+(s_b:ℍ[ℚ])*(q.1:ℍ[ℚ]):=by
          dsimp [u',v']; noncomm_ring
      _ = ((sgn*s_a:ℤ):ℍ[ℚ])*(k:ℍ[ℚ])+(s_b:ℍ[ℚ])*(q.1:ℍ[ℚ]):=by rw [hk]
      _ = ((k.natAbs*s_a+q.1*s_b:ℤ):ℍ[ℚ]):=by
        rw [hs1]; push_cast; rw [coe_intCast_comm s_b (q.1:ℍ[ℚ])]
      _ = (d:ℍ[ℚ]):=by rw [← hbezN]; norm_cast
  have hmul:(d:ℍ[ℚ])*star α=(q.1:ℍ[ℚ])*(u'*star α+v'*(q.2.2:ℍ[ℚ])):=by
    have hαstar:α*star α=(q.1:ℍ[ℚ])*(q.2.2:ℍ[ℚ]):=by
      rw [Quaternion.self_mul_star,hαnorm]; push_cast; rfl
    calc (d:ℍ[ℚ])*star α=(u'*(q.1:ℍ[ℚ])+v'*α)*star α:=by rw [hd_eq]
      _ = u'*((q.1:ℍ[ℚ])*star α)+v'*(α*star α):=by noncomm_ring
      _ = u'*(star α*(q.1:ℍ[ℚ]))+v'*((q.2.2:ℍ[ℚ])*(q.1:ℍ[ℚ])):=by
        rw [hαstar,coe_natCast_comm q.1,coe_natCast_comm q.1 (q.2.2:ℍ[ℚ])]
      _ = (q.1:ℍ[ℚ])*(u'*star α+v'*(q.2.2:ℍ[ℚ])):=by
        rw [coe_natCast_comm q.1 (u'*star α+v'*(q.2.2:ℍ[ℚ]))]
        noncomm_ring
  let w0:ℍ[ℚ]:=u'*star α+v'*(q.2.2:ℍ[ℚ])
  have hw0H:IsHurwitz w0 :=
    isHurwitz_add (isHurwitz_mul hu' (isHurwitz_star hαH)) (isHurwitz_mul hv' (isHurwitz_natCast _))
  have hd_pos:0 < d:=Nat.gcd_pos_of_pos_right _ hApos
  obtain ⟨r,hr⟩:=hd_dvd_A
  have hr_gt1:1 < r:=by
    by_contra! hle
    interval_cases r <;> simp at hr <;> omega
  obtain ⟨p,hp,hpr⟩:=Nat.exists_prime_and_dvd hr_gt1.ne'
  obtain ⟨t,ht⟩:=hpr
  have hApdt:q.1=d*p*t:=by rw [hr,ht]; ring
  let w:ℍ[ℚ]:=(t:ℍ[ℚ])*w0
  have hwH:IsHurwitz w:=isHurwitz_mul (isHurwitz_natCast t) hw0H
  have hstar_eq:star α=(p:ℍ[ℚ])*w:=by
    have h1:(d:ℍ[ℚ])*star α=(d:ℍ[ℚ])*((p:ℍ[ℚ])*w):=by
      rw [hmul,hApdt]
      dsimp [w,w0]
      rw [Nat.cast_mul,Nat.cast_mul]
      noncomm_ring
    exact mul_left_cancel₀ (natCast_q_ne_zero hd_pos.ne') h1
  have hstar_val:star α=(q.2.1:ℍ[ℚ])-α:=by
    rw [eq_sub_iff_add_eq',hαtr]
  by_cases hp2:p=2
  · subst hp2
    have hAeven:2∣q.1:=⟨d*t,by rw [hApdt]; ring⟩
    have hm3:m % 8 ≠ 3:=by
      intro h3
      have hdisc:=hq.2.2.2.2.1
      rw [hD,if_pos h3] at hdisc
      obtain ⟨uA,huA⟩:=hAeven
      have hq1_2:(q.1:ℤ)=2*uA:=by exact_mod_cast huA
      have:q.2.1^2=8*(uA*q.2.2)-m:=by
        rw [hq1_2] at hdisc; linarith
      have hB_mod8:=sq_mod8 q.2.1
      set P:ℤ:=uA*q.2.2
      set Bsq:ℤ:=q.2.1^2
      have hP_eq:Bsq=8*P-(m:ℤ):=this
      have hm8:(m:ℤ) % 8=3:=by exact_mod_cast h3
      rcases hB_mod8 with h0 | h1 | h4' <;> omega
    have hBeven:(2:ℤ)∣q.2.1:=by
      have hdisc:=hq.2.2.2.2.1
      rw [hD,if_neg hm3] at hdisc
      rcases Int.emod_two_eq_zero_or_one q.2.1 with h | h
      · exact Int.dvd_of_emod_eq_zero h
      · obtain ⟨k,hk⟩:=show ∃ k:ℤ,q.2.1=2*k+1 from ⟨(q.2.1-1)/2,by omega⟩
        rw [hk] at hdisc; ring_nf at hdisc; omega
    obtain ⟨kb,hkb⟩:=hBeven
    have hstar_c:star α=qmk (kb:ℚ) (-x₀) (-y₀) (-z₀):=by
      rw [hstar_val]
      simp only [α,alphaOf,hm3,if_false,v₀]
      have hkb_div:((q.2.1/2:ℤ):ℚ)=(kb:ℚ):=by
        rw [hkb,Int.mul_ediv_cancel_left _ (by decide:(2:ℤ) ≠ 0)]
      have hB_q:(q.2.1:ℚ)=2*kb:=by exact_mod_cast hkb
      refine q_ext ?_ ?_ ?_ ?_
      · simp; rw [hkb_div,hB_q]; ring
      · simp
      · simp
      · simp
    rcases hwH with ⟨wx,wy,wz,ww,hweq⟩
    have h0:(kb:ℚ)=2*((wx:ℚ)+(ww:ℚ)/2):=by
      have:=congrArg (fun q:ℍ[ℚ] => q.re) hstar_eq
      rw [hstar_c,hweq] at this
      simp only [q_re_mul,Quaternion.re_natCast,Quaternion.imI_natCast,Quaternion.imJ_natCast,
        Quaternion.imK_natCast] at this
      push_cast at this; linarith
    have h1:-(x₀:ℚ)=2*((wy:ℚ)+(ww:ℚ)/2):=by
      have:=congrArg (fun q:ℍ[ℚ] => q.imI) hstar_eq
      rw [hstar_c,hweq] at this
      simp only [q_imI_mul,Quaternion.re_natCast,Quaternion.imI_natCast,Quaternion.imJ_natCast,
        Quaternion.imK_natCast,zero_mul,add_zero,sub_zero] at this
      push_cast at this; linarith
    have h2:-(y₀:ℚ)=2*((wz:ℚ)+(ww:ℚ)/2):=by
      have:=congrArg (fun q:ℍ[ℚ] => q.imJ) hstar_eq
      rw [hstar_c,hweq] at this
      simp only [q_imJ_mul,Quaternion.re_natCast,Quaternion.imI_natCast,Quaternion.imJ_natCast,
        Quaternion.imK_natCast,zero_mul,add_zero,sub_zero] at this
      push_cast at this; linarith
    have h3:-(z₀:ℚ)=2*((ww:ℚ)/2):=by
      have:=congrArg (fun q:ℍ[ℚ] => q.imK) hstar_eq
      rw [hstar_c,hweq] at this
      simp only [q_imK_mul,Quaternion.re_natCast,Quaternion.imI_natCast,Quaternion.imJ_natCast,
        Quaternion.imK_natCast,zero_mul,add_zero,sub_zero] at this
      push_cast at this; linarith
    have hkbe:kb=2*wx+ww:=by exact_mod_cast (by linarith:(kb:ℚ)=2*wx+ww)
    have hxe:-x₀=2*wy+ww:=by exact_mod_cast (by linarith:(-x₀:ℚ)=2*wy+ww)
    have hye:-y₀=2*wz+ww:=by exact_mod_cast (by linarith:(-y₀:ℚ)=2*wz+ww)
    have hze:-z₀=ww:=by exact_mod_cast (by linarith:(-z₀:ℚ)=ww)
    rcases Int.emod_two_eq_zero_or_one ww with hww | hww
    · have:(4:ℤ)∣x₀^2+y₀^2+z₀^2:=by
        obtain ⟨k,rfl⟩:=Int.dvd_of_emod_eq_zero hww
        have:x₀=2*(-wy-k):=by omega
        have:y₀=2*(-wz-k):=by omega
        have:z₀=2*(-k):=by omega
        rw [‹x₀ = _›,‹y₀ = _›,‹z₀ = _›]; ring_nf; omega
      rw [hv₀] at this
      exact h4 (Int.natCast_dvd.mp this)
    · have:(x₀^2+y₀^2+z₀^2) % 8=3:=by
        have hx8:x₀ % 2=1:=by omega
        have hy8:y₀ % 2=1:=by omega
        have hz8:z₀ % 2=1:=by omega
        have sq8:∀ t:ℤ,t % 2=1 → t^2 % 8=1:=by
          intro t ht; obtain ⟨k,rfl⟩:∃ k,t=2*k+1:=⟨(t-1)/2,by omega⟩
          obtain ⟨s,hs⟩:=Int.even_mul_succ_self k
          have:(2*k+1)^2=8*s+1:=by linarith
          omega
        have:=sq8 x₀ hx8; have:=sq8 y₀ hy8; have:=sq8 z₀ hz8
        omega
      rw [hv₀] at this
      exact hm3 (by omega)
  · rcases hwH with ⟨wx,wy,wz,ww,hweq⟩
    have hp_odd:(p:ℤ) ≠ 2:=by exact_mod_cast hp2
    have h1:=congrArg (fun q:ℍ[ℚ] => 2*q.imI) hstar_eq
    have h2:=congrArg (fun q:ℍ[ℚ] => 2*q.imJ) hstar_eq
    have h3:=congrArg (fun q:ℍ[ℚ] => 2*q.imK) hstar_eq
    rw [hweq] at h1 h2 h3
    simp only [q_imI_mul,q_imJ_mul,q_imK_mul,Quaternion.re_natCast,Quaternion.imI_natCast,
      Quaternion.imJ_natCast,Quaternion.imK_natCast] at h1 h2 h3
    by_cases hm3:m % 8=3
    · have hst:(star α).imI = -x₀/2∧(star α).imJ = -y₀/2∧(star α).imK = -z₀/2:=by
        rw [hstar_val]; simp [α,alphaOf,hm3,v₀]; refine ⟨by ring,by ring,by ring⟩
      rw [hst.1] at h1; rw [hst.2.1] at h2; rw [hst.2.2] at h3
      have hx_dvd:(p:ℤ)∣x₀:=⟨-(2*wy+ww),by exact_mod_cast (by push_cast; linarith:(x₀:ℚ)=(p:ℚ)*(-(2*wy+ww:ℤ):ℤ))⟩
      have hy_dvd:(p:ℤ)∣y₀:=⟨-(2*wz+ww),by exact_mod_cast (by push_cast; linarith:(y₀:ℚ)=(p:ℚ)*(-(2*wz+ww:ℤ):ℤ))⟩
      have hz_dvd:(p:ℤ)∣z₀:=⟨-ww,by exact_mod_cast (by push_cast; linarith:(z₀:ℚ)=(p:ℚ)*(-ww:ℤ))⟩
      have hpg:=Nat.dvd_gcd (Int.natCast_dvd.mp hx_dvd)
        (Nat.dvd_gcd (Int.natCast_dvd.mp hy_dvd) (Int.natCast_dvd.mp hz_dvd))
      rw [hgcd] at hpg
      exact hp.ne_one (Nat.dvd_one.mp hpg)
    · have hst:(star α).imI = -x₀∧(star α).imJ = -y₀∧(star α).imK = -z₀:=by
        rw [hstar_val]; simp [α,alphaOf,hm3,v₀]
      rw [hst.1] at h1; rw [hst.2.1] at h2; rw [hst.2.2] at h3
      have hx2_dvd:(p:ℤ)∣2*x₀:=⟨-(2*wy+ww),by exact_mod_cast (by push_cast; linarith:2*(x₀:ℚ)=(p:ℚ)*(-(2*wy+ww:ℤ):ℤ))⟩
      have hy2_dvd:(p:ℤ)∣2*y₀:=⟨-(2*wz+ww),by exact_mod_cast (by push_cast; linarith:2*(y₀:ℚ)=(p:ℚ)*(-(2*wz+ww:ℤ):ℤ))⟩
      have hz2_dvd:(p:ℤ)∣2*z₀:=⟨-ww,by exact_mod_cast (by push_cast; linarith:2*(z₀:ℚ)=(p:ℚ)*(-ww:ℤ))⟩
      have hpcop:Nat.Coprime p 2:=(Nat.coprime_primes hp Nat.prime_two).mpr hp2
      have hx_dvd:p∣x₀.natAbs:=hpcop.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hx2_dvd)
      have hy_dvd:p∣y₀.natAbs:=hpcop.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hy2_dvd)
      have hz_dvd:p∣z₀.natAbs:=hpcop.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hz2_dvd)
      have hpg:=Nat.dvd_gcd hx_dvd (Nat.dvd_gcd hy_dvd hz_dvd)
      rw [hgcd] at hpg
      exact hp.ne_one (Nat.dvd_one.mp hpg)
private lemma alpha_ne_prime_mul {m D:ℕ} (h4:¬ 4∣m) (h7:m % 8 ≠ 7)
    (hD:D=if m % 8=3 then m else 4*m)
    {x₀ y₀ z₀:ℤ} (hv₀:x₀^2+y₀^2+z₀^2=(m:ℤ))
    (hgcd:Nat.gcd x₀.natAbs (Nat.gcd y₀.natAbs z₀.natAbs)=1)
    {q:ℕ × ℤ × ℕ} (hq:q∈reducedFormsSet D)
    {p:ℕ} (hp:p.Prime) {w:ℍ[ℚ]} (hwH:IsHurwitz w) :
    alphaOf m (qmk 0 x₀ y₀ z₀) q ≠ (p:ℍ[ℚ])*w:=by
  intro heq
  let v₀:=qmk 0 x₀ y₀ z₀
  let α:=alphaOf m v₀ q
  obtain ⟨hαnorm,_,_⟩:=alphaOf_norm_and_sq hv₀ hD hq
  by_cases hp2:p=2
  · subst hp2
    have h4dvd:4∣q.1*q.2.2:=by
      obtain ⟨nw,hnw⟩:=isHurwitz_normSq_nat hwH
      have hmul:α.normSq=4*(nw:ℚ):=by
        calc α.normSq=(((2:ℕ):ℍ[ℚ])*w).normSq:=congrArg Quaternion.normSq (by dsimp [α,v₀]; exact heq)
          _ = ((2:ℕ):ℍ[ℚ]).normSq*w.normSq:=map_mul _ _ _
          _ = 4*nw:=by rw [natCast_q_normSq 2,hnw]; norm_num
      rw [hαnorm] at hmul
      have hZ:q.1*q.2.2=4*nw:=by exact_mod_cast hmul
      exact ⟨nw,hZ⟩
    exact not_four_dvd_AC h4 h7 hD hq h4dvd
  · rcases hwH with ⟨wx,wy,wz,ww,hweq⟩
    have h1:=congrArg (fun z:ℍ[ℚ] => 2*z.imI) heq
    have h2:=congrArg (fun z:ℍ[ℚ] => 2*z.imJ) heq
    have h3:=congrArg (fun z:ℍ[ℚ] => 2*z.imK) heq
    rw [hweq] at h1 h2 h3
    simp only [q_imI_mul,q_imJ_mul,q_imK_mul,Quaternion.re_natCast,Quaternion.imI_natCast,
      Quaternion.imJ_natCast,Quaternion.imK_natCast] at h1 h2 h3
    by_cases hm3:m % 8=3
    · have hst:α.imI=x₀/2∧α.imJ=y₀/2∧α.imK=z₀/2:=by
        simp [α,alphaOf,hm3,v₀]; refine ⟨by ring,by ring,by ring⟩
      rw [hst.1] at h1; rw [hst.2.1] at h2; rw [hst.2.2] at h3
      have hx_dvd:(p:ℤ)∣x₀:=⟨2*wy+ww,by exact_mod_cast show (x₀:ℚ)=p*(2*wy+ww) by linarith⟩
      have hy_dvd:(p:ℤ)∣y₀:=⟨2*wz+ww,by exact_mod_cast show (y₀:ℚ)=p*(2*wz+ww) by linarith⟩
      have hz_dvd:(p:ℤ)∣z₀:=⟨ww,by exact_mod_cast show (z₀:ℚ)=p*ww by linarith⟩
      have hpg:=Nat.dvd_gcd (Int.natCast_dvd.mp hx_dvd)
        (Nat.dvd_gcd (Int.natCast_dvd.mp hy_dvd) (Int.natCast_dvd.mp hz_dvd))
      rw [hgcd] at hpg
      exact hp.ne_one (Nat.dvd_one.mp hpg)
    · have hst:α.imI=x₀∧α.imJ=y₀∧α.imK=z₀:=by
        simp [α,alphaOf,hm3,v₀]
      rw [hst.1] at h1; rw [hst.2.1] at h2; rw [hst.2.2] at h3
      have hx2_dvd:(p:ℤ)∣2*x₀:=⟨2*wy+ww,by exact_mod_cast show 2*(x₀:ℚ)=p*(2*wy+ww) by linarith⟩
      have hy2_dvd:(p:ℤ)∣2*y₀:=⟨2*wz+ww,by exact_mod_cast show 2*(y₀:ℚ)=p*(2*wz+ww) by linarith⟩
      have hz2_dvd:(p:ℤ)∣2*z₀:=⟨ww,by exact_mod_cast show 2*(z₀:ℚ)=p*ww by linarith⟩
      have hpcop:Nat.Coprime p 2:=(Nat.coprime_primes hp Nat.prime_two).mpr hp2
      have hx_dvd:p∣x₀.natAbs:=hpcop.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hx2_dvd)
      have hy_dvd:p∣y₀.natAbs:=hpcop.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hy2_dvd)
      have hz_dvd:p∣z₀.natAbs:=hpcop.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hz2_dvd)
      have hpg:=Nat.dvd_gcd hx_dvd (Nat.dvd_gcd hy_dvd hz_dvd)
      rw [hgcd] at hpg
      exact hp.ne_one (Nat.dvd_one.mp hpg)
private structure IdealRep (m:ℕ) (v₀:ℍ[ℚ]) (q:ℕ × ℤ × ℕ) where
  g:ℍ[ℚ]
  u:ℍ[ℚ]
  v:ℍ[ℚ]
  y:ℍ[ℚ]
  gH:IsHurwitz g
  uH:IsHurwitz u
  vH:IsHurwitz v
  yH:IsHurwitz y
  lin:g=u*(q.1:ℍ[ℚ])+v*alphaOf m v₀ q
  divA:star g*g=(q.1:ℍ[ℚ])
  divAlpha:alphaOf m v₀ q=y*g
  normG:g.normSq=q.1
  normY:y.normSq=q.2.2
  vx:ℤ
  vy:ℤ
  vz:ℤ
  v_eq:g*v₀*star g=(q.1:ℚ) • qmk 0 vx vy vz
  v_mem:(vx,vy,vz)∈signedRepsSet m
private lemma build_idealRep {m D:ℕ} (_hm0:0 < m) (h4:¬ 4∣m) (h7:m % 8 ≠ 7)
    (hD:D=if m % 8=3 then m else 4*m)
    {x₀ y₀ z₀:ℤ} (hv₀:x₀^2+y₀^2+z₀^2=(m:ℤ))
    (hgcd:Nat.gcd x₀.natAbs (Nat.gcd y₀.natAbs z₀.natAbs)=1)
    {q:ℕ × ℤ × ℕ} (hq:q∈reducedFormsSet D) :
    ∃ _r:IdealRep m (qmk 0 x₀ y₀ z₀) q,True:=by
  let v₀:=qmk 0 x₀ y₀ z₀
  let α:=alphaOf m v₀ q
  have hαH:=alphaOf_isHurwitz hv₀ hD hq
  obtain ⟨hαnorm,hαsq,hαtr⟩:=alphaOf_norm_and_sq hv₀ hD hq
  obtain ⟨g,u,v,x,y,hgH,huH,hvH,hxH,hyH,hlin,hdivA,hdivα⟩ :=
    hurwitz_rightGCD (isHurwitz_natCast q.1) hαH
  obtain ⟨ng,hng⟩:=isHurwitz_normSq_nat hgH
  have hApos:0 < q.1:=hq.1
  have hgne:g ≠ 0:=by
    intro hg0; rw [hg0,mul_zero] at hdivA
    have:(q.1:ℚ)=0:=congrArg (fun z:ℍ[ℚ] => z.re) hdivA
    exact hApos.ne' (by exact_mod_cast this)
  have hng_pos:0 < ng:=by
    have:(0:ℚ) < g.normSq:=lt_of_le_of_ne Quaternion.normSq_nonneg
      (Ne.symm (Quaternion.normSq_ne_zero.mpr hgne))
    rw [hng] at this; exact_mod_cast this
  have hng_mem:(star g*u)*(q.1:ℍ[ℚ])+(star g*v)*α=((ng:ℤ):ℍ[ℚ]):=by
    calc (star g*u)*(q.1:ℍ[ℚ])+(star g*v)*α
        = star g*(u*(q.1:ℍ[ℚ])+v*α):=by noncomm_ring
      _ = star g*g:=by rw [← hlin]
      _ = g.normSq:=Quaternion.star_mul_self g
      _ = ((ng:ℤ):ℍ[ℚ]):=by rw [hng]; norm_cast
  have hAdvd:q.1∣ng:=Int.natCast_dvd.mp (ideal_inter_int h4 h7 hD hv₀ hgcd hq
    (isHurwitz_mul (isHurwitz_star hgH) huH) (isHurwitz_mul (isHurwitz_star hgH) hvH) hng_mem)
  obtain ⟨k,hk⟩:=hAdvd
  have hk_pos:0 < k:=by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp at hk; omega
    · exact hpos
  have hkx:(k:ℍ[ℚ])*x=star g:=by
    have hmul:(q.1:ℍ[ℚ])*((k:ℍ[ℚ])*x)=(q.1:ℍ[ℚ])*star g:=by
      have hqx:(q.1:ℍ[ℚ])*x=x*(q.1:ℍ[ℚ]):=coe_natCast_comm q.1 x
      have hkx':(k:ℍ[ℚ])*x=x*(k:ℍ[ℚ]):=coe_natCast_comm k x
      calc (q.1:ℍ[ℚ])*((k:ℍ[ℚ])*x)
          = ((q.1:ℍ[ℚ])*x)*(k:ℍ[ℚ]):=by rw [hkx']; noncomm_ring
        _ = x*((q.1:ℍ[ℚ])*(k:ℍ[ℚ])):=by rw [hqx]; noncomm_ring
        _ = x*(g*star g):=by
          rw [Quaternion.self_mul_star g,hng,hk]; push_cast; rfl
        _ = (x*g)*star g:=by noncomm_ring
        _ = (q.1:ℍ[ℚ])*star g:=by rw [← hdivA]
    exact mul_left_cancel₀ (natCast_q_ne_zero hApos.ne') hmul
  have hk_eq1:k=1:=by
    by_contra hk1
    obtain ⟨p,hp,hpk⟩:=Nat.exists_prime_and_dvd hk1
    obtain ⟨t,ht⟩:=hpk
    have hg_fac:g=(p:ℍ[ℚ])*((t:ℍ[ℚ])*star x):=by
      have h1:g=star ((k:ℍ[ℚ])*x):=by rw [hkx,star_star]
      rw [h1,ht,Nat.cast_mul,star_mul,star_mul,star_natCast_q p,star_natCast_q t,
        coe_natCast_comm t (star x),coe_natCast_comm p (star x*(t:ℍ[ℚ]))]
      noncomm_ring
    have hα_fac:α=(p:ℍ[ℚ])*(y*((t:ℍ[ℚ])*star x)):=by
      dsimp [α,v₀]; rw [hdivα,hg_fac,← mul_assoc y (p:ℍ[ℚ]),mul_natCast_comm y p,mul_assoc]
    exact alpha_ne_prime_mul h4 h7 hD hv₀ hgcd hq hp
      (isHurwitz_mul hyH (isHurwitz_mul (isHurwitz_natCast t) (isHurwitz_star hxH))) hα_fac
  have hngA:g.normSq=q.1:=by rw [hng,hk,hk_eq1,mul_one]
  have hx_eq:x=star g:=by simpa [hk_eq1] using hkx
  have hstar_g:star g*g=(q.1:ℍ[ℚ]):=by rw [Quaternion.star_mul_self g,hngA]; norm_cast
  have hg_star:g*star g=(q.1:ℍ[ℚ]):=by rw [Quaternion.self_mul_star g,hngA]; norm_cast
  have hy_norm:y.normSq=q.2.2:=by
    have h1:(q.1:ℚ)*y.normSq=(q.1:ℚ)*(q.2.2:ℚ):=by
      calc (q.1:ℚ)*y.normSq=y.normSq*(q.1:ℚ):=mul_comm _ _
        _ = y.normSq*g.normSq:=by rw [hngA]
        _ = (y*g).normSq:=(map_mul _ _ _).symm
        _ = α.normSq:=by dsimp [α,v₀]; rw [← hdivα]
        _ = (q.1:ℚ)*(q.2.2:ℚ):=hαnorm
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hApos.ne') h1
  let β:ℍ[ℚ]:=(u*(q.1:ℍ[ℚ])+v*(q.2.1:ℚ))*y-v*(q.2.2:ℍ[ℚ])*x
  have hβH:IsHurwitz β :=
    isHurwitz_sub
      (isHurwitz_mul (isHurwitz_add (isHurwitz_mul huH (isHurwitz_natCast _))
        (isHurwitz_mul hvH (isHurwitz_intCast _))) hyH)
      (isHurwitz_mul (isHurwitz_mul hvH (isHurwitz_natCast _)) hxH)
  have hgα:g*α=β*g:=by
    calc g*α=(u*(q.1:ℍ[ℚ])+v*α)*α:=by rw [hlin]
      _ = u*((q.1:ℍ[ℚ])*α)+v*(α^2):=by rw [sq]; noncomm_ring
      _ = u*((q.1:ℍ[ℚ])*α)+v*((q.2.1:ℚ) • α-((q.1*q.2.2:ℕ):ℍ[ℚ])):=by rw [hαsq]
      _ = (u*(q.1:ℍ[ℚ])+v*(q.2.1:ℍ[ℚ]))*α-v*(q.2.2:ℍ[ℚ])*(q.1:ℍ[ℚ]):=by
        rw [← Quaternion.coe_mul_eq_smul]; push_cast
        rw [coe_natCast_comm q.1 (q.2.2:ℍ[ℚ])]
        noncomm_ring
      _ = (u*(q.1:ℍ[ℚ])+v*(q.2.1:ℍ[ℚ]))*(y*g)-v*(q.2.2:ℍ[ℚ])*(x*g):=by
        dsimp [α,v₀]; rw [← hdivα,← hdivA]
      _ = β*g:=by dsimp [β]; push_cast; noncomm_ring
  have hAβ:(q.1:ℍ[ℚ])*β=g*α*star g:=by
    calc (q.1:ℍ[ℚ])*β=β*(q.1:ℍ[ℚ]):=coe_natCast_comm _ _
      _ = β*(g*star g):=by rw [hg_star]
      _ = (β*g)*star g:=by noncomm_ring
      _ = g*α*star g:=by rw [← hgα]
  let vq_rat:ℍ[ℚ]:=((q.1:ℚ)⁻¹) • (g*v₀*star g)
  have hvq_re:vq_rat.re=0:=by
    have hv0_star:star v₀ = -v₀:=Quaternion.star_eq_neg.mpr rfl
    have hst:star (g*v₀*star g) = -(g*v₀*star g):=by
      simp only [star_mul,star_star,hv0_star]; noncomm_ring
    have hre:=Quaternion.star_eq_neg.mp hst
    simp [vq_rat,hre]
  have hgv_eq:g*v₀*star g=(q.1:ℚ) • vq_rat:=by
    dsimp [vq_rat]
    rw [smul_smul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hApos.ne'),one_smul]
  have hvq_ints:∃ vx vy vz:ℤ,vq_rat=qmk 0 vx vy vz:=by
    rcases hβH with ⟨bx,by_,bz,bw,hbeq⟩
    by_cases hm3:m % 8=3
    · have hα_eq:g*α*star g=(((q.1:ℚ)*(q.2.1:ℚ)/2:ℚ):ℍ[ℚ]) +
          (1/2:ℚ) • (g*v₀*star g):=by
        simp only [α,alphaOf,hm3,if_true]
        rw [mul_add,add_mul]
        congr 1
        · rw [mul_coe_comm g ((q.2.1:ℚ)/2),mul_assoc,hg_star]
          (refine q_ext ?_ ?_ ?_ ?_ <;> simp); ring
        · exact q_smul_conj (1/2) g v₀
      have hβ_rel:β=(((q.2.1:ℚ)/2:ℚ):ℍ[ℚ])+(1/2:ℚ) • vq_rat:=by
        apply mul_left_cancel₀ (natCast_q_ne_zero hApos.ne')
        rw [hAβ,hα_eq,hgv_eq,mul_add]
        congr 1
        · (refine q_ext ?_ ?_ ?_ ?_ <;> simp); ring
        · rw [q_smul_nat_comm q.1 (1/2),smul_smul]
      have h1:=congrArg (fun t:ℍ[ℚ] => t.imI) hβ_rel
      have h2:=congrArg (fun t:ℍ[ℚ] => t.imJ) hβ_rel
      have h3:=congrArg (fun t:ℍ[ℚ] => t.imK) hβ_rel
      rw [hbeq] at h1 h2 h3
      simp only [q_imI_add,q_imJ_add,q_imK_add,q_imI_coe,q_imJ_coe,q_imK_coe,zero_add,
        q_imI_smul,q_imJ_smul,q_imK_smul] at h1 h2 h3
      refine ⟨2*by_ + bw,2*bz+bw,bw,q_ext hvq_re ?_ ?_ ?_⟩ <;>
        push_cast <;> linarith
    · have hα_eq:g*α*star g=((q.1:ℚ)*((q.2.1/2:ℤ):ℚ):ℍ[ℚ])+(g*v₀*star g):=by
        simp only [α,alphaOf,hm3,if_false]
        rw [mul_add,add_mul]
        congr 1
        · rw [mul_coe_comm g ((q.2.1/2:ℤ):ℚ),mul_assoc,hg_star]
          (refine q_ext ?_ ?_ ?_ ?_ <;> simp); ring
      have hβ_rel:β=((q.2.1/2:ℤ):ℍ[ℚ])+vq_rat:=by
        apply mul_left_cancel₀ (natCast_q_ne_zero hApos.ne')
        rw [hAβ,hα_eq,hgv_eq,mul_add]
        congr 1
        · refine q_ext ?_ ?_ ?_ ?_ <;> simp
      have h0:=congrArg (fun t:ℍ[ℚ] => t.re) hβ_rel
      have h1:=congrArg (fun t:ℍ[ℚ] => t.imI) hβ_rel
      have h2:=congrArg (fun t:ℍ[ℚ] => t.imJ) hβ_rel
      have h3:=congrArg (fun t:ℍ[ℚ] => t.imK) hβ_rel
      rw [hbeq] at h0 h1 h2 h3
      simp only [q_re_add,q_imI_add,q_imJ_add,q_imK_add,hvq_re,add_zero] at h0 h1 h2 h3
      have hre_int:((q.2.1/2:ℤ):ℚ)=bx+(bw:ℚ)/2:=by
        simpa [Quaternion.re_intCast] using h0.symm
      have hbw_even:2∣bw:=by
        have h2q:2*((q.2.1/2:ℤ):ℚ)=2*bx+bw:=by linarith
        have h2z:2*(q.2.1/2)=2*bx+bw:=by exact_mod_cast h2q
        exact ⟨q.2.1/2-bx,by omega⟩
      obtain ⟨kw,rfl⟩:=hbw_even
      have hz:((q.2.1/2:ℤ):ℍ[ℚ]).imI=0∧((q.2.1/2:ℤ):ℍ[ℚ]).imJ=0 ∧
          ((q.2.1/2:ℤ):ℍ[ℚ]).imK=0:=⟨rfl,rfl,rfl⟩
      rw [hz.1,zero_add] at h1; rw [hz.2.1,zero_add] at h2; rw [hz.2.2,zero_add] at h3
      push_cast at h1 h2 h3
      refine ⟨by_ + kw,bz+kw,kw,q_ext hvq_re ?_ ?_ ?_⟩ <;> push_cast <;> linarith
  obtain ⟨vx,vy,vz,hvq_eq⟩:=hvq_ints
  rw [hvq_eq] at hgv_eq
  have hv_norm:vx^2+vy^2+vz^2=(m:ℤ):=by
    have hns:(g*v₀*star g).normSq=(q.1:ℚ)^2*(m:ℚ):=by
      rw [map_mul,map_mul,Quaternion.normSq_star,hngA,mul_assoc,mul_comm v₀.normSq,← mul_assoc]
      have hv0n:v₀.normSq=m:=by rw [Quaternion.normSq_def']; simp [v₀]; exact_mod_cast hv₀
      rw [hv0n]; ring
    have hns2:(g*v₀*star g).normSq=(q.1:ℚ)^2*((vx:ℚ)^2+vy^2+vz^2):=by
      rw [hgv_eq,Quaternion.normSq_smul,Quaternion.normSq_def']; simp
    have hq0:(q.1:ℚ)^2 ≠ 0:=pow_ne_zero 2 (by exact_mod_cast hApos.ne')
    exact_mod_cast show ((vx:ℚ)^2+vy^2+vz^2)=m by
      exact mul_left_cancel₀ hq0 (hns2.symm.trans hns)
  have hv_gcd:Nat.gcd vx.natAbs (Nat.gcd vy.natAbs vz.natAbs)=1:=by
    by_contra hgne1
    obtain ⟨p,hp,hpd⟩:=Nat.exists_prime_and_dvd hgne1
    have hpx:(p:ℤ)∣vx:=Int.natCast_dvd.mpr (hpd.trans (Nat.gcd_dvd_left _ _))
    have hpy:(p:ℤ)∣vy:=Int.natCast_dvd.mpr (hpd.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)))
    have hpz:(p:ℤ)∣vz:=Int.natCast_dvd.mpr (hpd.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)))
    have hp2:p ≠ 2:=by
      rintro rfl
      have h4v:(4:ℤ)∣vx^2+vy^2+vz^2:=by
        obtain ⟨ax,rfl⟩:=hpx; obtain ⟨ay,rfl⟩:=hpy; obtain ⟨az,rfl⟩:=hpz
        ring_nf; omega
      rw [hv_norm] at h4v
      exact h4 (Int.natCast_dvd.mp h4v)
    obtain ⟨ax,hax⟩:=hpx; obtain ⟨ay,hay⟩:=hpy; obtain ⟨az,haz⟩:=hpz
    let wv:ℍ[ℚ]:=qmk 0 ax ay az
    have hwvH:IsHurwitz wv:=isHurwitz_of_int_coords 0 ax ay az
    have hv_eq_pw:qmk 0 vx vy vz=(p:ℚ) • wv:=by
      refine q_ext (by simp [wv]) (by simp [wv,hax]) (by simp [wv,hay]) (by simp [wv,haz])
    by_cases hpA:p∣q.1
    · have hdisc := hq.2.2.2.2.1
      rw [hD] at hdisc
      have hp_dvd_m:(p:ℤ)^2∣(m:ℤ):=by
        refine ⟨ax^2+ay^2+az^2,?_⟩
        rw [← hv_norm,hax,hay,haz]; ring
      have hpB:(p:ℤ)∣q.2.1:=by
        have hpA':(p:ℤ)∣q.1:=Int.natCast_dvd.mpr hpA
        rcases hpA' with ⟨kA,hkA⟩
        rcases hp_dvd_m with ⟨km,hkm⟩
        have hB2:(p:ℤ)∣q.2.1^2:=by
          split_ifs at hdisc with hm3
          · exact ⟨4*kA*q.2.2-(p:ℤ)*km,by rw [hkA,hkm] at hdisc; linarith⟩
          · have h4m:(↑(4*m):ℤ)=4*m:=by push_cast; ring
            rw [h4m,hkA,hkm] at hdisc
            exact ⟨4*kA*q.2.2-4*(p:ℤ)*km,by linarith⟩
        have hpZ:Prime (p:ℤ):=Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
        exact hpZ.dvd_of_dvd_pow hB2
      have hnpC:¬ p∣q.2.2:=by
        intro hpC
        have hpgcd:=Nat.dvd_gcd hpA (Nat.dvd_gcd (Int.natCast_dvd.mp hpB) hpC)
        rw [hq.2.2.2.2.2] at hpgcd
        exact hp.ne_one (Nat.dvd_one.mp hpgcd)
      obtain ⟨kb,hkb⟩:=hpB
      have hβ_p:∃ β':ℍ[ℚ],IsHurwitz β'∧β=(p:ℍ[ℚ])*β':=by
        by_cases hm3:m % 8=3
        · have hα_eq:g*α*star g=(((q.1:ℚ)*(q.2.1:ℚ)/2:ℚ):ℍ[ℚ]) +
              (1/2:ℚ) • (g*v₀*star g):=by
            simp only [α,alphaOf,hm3,if_true]; rw [mul_add,add_mul]
            congr 1
            · rw [mul_coe_comm g ((q.2.1:ℚ)/2),mul_assoc,hg_star]
              (refine q_ext ?_ ?_ ?_ ?_ <;> simp); ring
            · exact q_smul_conj (1/2) g v₀
          have hβ_rel:β=(((q.2.1:ℚ)/2:ℚ):ℍ[ℚ])+(1/2:ℚ) • qmk 0 vx vy vz:=by
            apply mul_left_cancel₀ (natCast_q_ne_zero hApos.ne')
            rw [hAβ,hα_eq,hgv_eq,mul_add]
            congr 1
            · (refine q_ext ?_ ?_ ?_ ?_ <;> simp); ring
            · rw [q_smul_nat_comm q.1 (1/2),smul_smul]
          obtain ⟨hxo,hyo,hzo⟩:=mod8_3_odd_coords hm3 hv_norm
          have hBodd:q.2.1 % 2=1:=by
            rw [if_pos hm3] at hdisc
            rcases Int.emod_two_eq_zero_or_one q.2.1 with h | h
            · obtain ⟨t,ht⟩:=Int.dvd_of_emod_eq_zero h
              have:4*((q.1:ℤ)*q.2.2-t^2)=m:=by rw [ht] at hdisc; linarith
              omega
            · exact h
          have hkbo:kb % 2=1:=by
            have hpodd:(p:ℤ) % 2=1:=by have:=hp.eq_two_or_odd; omega
            rw [hkb,Int.mul_emod,hpodd] at hBodd; omega
          have haxo:ax % 2=1:=by
            have hpodd:(p:ℤ) % 2=1:=by have:=hp.eq_two_or_odd; omega
            rw [hax,Int.mul_emod,hpodd] at hxo; omega
          have hayo:ay % 2=1:=by
            have hpodd:(p:ℤ) % 2=1:=by have:=hp.eq_two_or_odd; omega
            rw [hay,Int.mul_emod,hpodd] at hyo; omega
          have hazo:az % 2=1:=by
            have hpodd:(p:ℤ) % 2=1:=by have:=hp.eq_two_or_odd; omega
            rw [haz,Int.mul_emod,hpodd] at hzo; omega
          obtain ⟨rb,hrb⟩:∃ rb:ℤ,kb=2*rb+1:=⟨(kb-1)/2,by omega⟩
          obtain ⟨rx,hrx⟩:∃ rx:ℤ,ax=2*rx+1:=⟨(ax-1)/2,by omega⟩
          obtain ⟨ry,hry⟩:∃ ry:ℤ,ay=2*ry+1:=⟨(ay-1)/2,by omega⟩
          obtain ⟨rz,hrz⟩:∃ rz:ℤ,az=2*rz+1:=⟨(az-1)/2,by omega⟩
          refine ⟨qmk ((kb:ℚ)/2) ((ax:ℚ)/2) ((ay:ℚ)/2) ((az:ℚ)/2),
            ⟨rb - rz,rx-rz,ry-rz,2*rz+1,q_ext (by push_cast [hrb]; ring) (by push_cast [hrx]; ring)
              (by push_cast [hry]; ring) (by push_cast [hrz]; ring)⟩,?_⟩
          rw [hβ_rel,hv_eq_pw]
          refine q_ext ?_ ?_ ?_ ?_ <;> simp [wv,hkb] <;> ring
        · have hα_eq:g*α*star g=((q.1:ℚ)*((q.2.1/2:ℤ):ℚ):ℍ[ℚ])+(g*v₀*star g):=by
            simp only [α,alphaOf,hm3,if_false]; rw [mul_add,add_mul]
            congr 1
            · rw [mul_coe_comm g ((q.2.1/2:ℤ):ℚ),mul_assoc,hg_star]
              (refine q_ext ?_ ?_ ?_ ?_ <;> simp); ring
          have hβ_rel:β=((q.2.1/2:ℤ):ℍ[ℚ])+qmk 0 vx vy vz:=by
            apply mul_left_cancel₀ (natCast_q_ne_zero hApos.ne')
            rw [hAβ,hα_eq,hgv_eq,mul_add]
            congr 1
            · refine q_ext ?_ ?_ ?_ ?_ <;> simp
          have hBeven:(2:ℤ)∣q.2.1:=by
            rw [if_neg hm3] at hdisc
            rcases Int.emod_two_eq_zero_or_one q.2.1 with h | h
            · exact Int.dvd_of_emod_eq_zero h
            · obtain ⟨t,ht⟩:=show ∃ t:ℤ,q.2.1=2*t+1 from ⟨(q.2.1-1)/2,by omega⟩
              rw [ht] at hdisc; push_cast at hdisc
              have:4*((q.1:ℤ)*q.2.2-t*(t+1)-m)=1:=by linarith
              omega
          have hpkbeven:(2:ℤ)∣kb:=by
            have hpodd:(p:ℤ) % 2=1:=by have:=hp.eq_two_or_odd; omega
            have h2k:(p:ℤ)*kb % 2=0:=by rw [← hkb]; exact Int.emod_eq_zero_of_dvd hBeven
            rw [Int.mul_emod,hpodd] at h2k
            exact Int.dvd_of_emod_eq_zero (by omega)
          obtain ⟨rb,hrb⟩:=hpkbeven
          have hBdiv:(q.2.1/2:ℤ)=(p:ℤ)*rb:=by
            have:q.2.1=2*((p:ℤ)*rb):=by rw [hkb,hrb]; ring
            omega
          refine ⟨qmk rb ax ay az,isHurwitz_of_int_coords rb ax ay az,?_⟩
          rw [hβ_rel,hv_eq_pw,hBdiv]
          refine q_ext ?_ ?_ ?_ ?_ <;> simp [wv]
      obtain ⟨β',hβ'H,hβ'eq⟩:=hβ_p
      have hgy:g*y=(p:ℍ[ℚ])*β':=by
        apply mul_left_cancel₀ (natCast_q_ne_zero hApos.ne')
        calc (q.1:ℍ[ℚ])*(g*y)=g*(y*(q.1:ℍ[ℚ])):=by rw [coe_natCast_comm]; noncomm_ring
          _ = g*(y*(g*star g)):=by rw [hg_star]
          _ = g*α*star g:=by dsimp [α,v₀]; rw [hdivα]; noncomm_ring
          _ = (q.1:ℍ[ℚ])*β:=hAβ.symm
          _ = (q.1:ℍ[ℚ])*((p:ℍ[ℚ])*β'):=by rw [hβ'eq]
      have hCg:(q.2.2:ℍ[ℚ])*g=(p:ℍ[ℚ])*(β'*star y):=by
        have hystar:y*star y=(q.2.2:ℍ[ℚ]):=by rw [Quaternion.self_mul_star,hy_norm]; norm_cast
        calc (q.2.2:ℍ[ℚ])*g=g*(y*star y):=by rw [hystar,coe_natCast_comm]
          _ = (g*y)*star y:=by noncomm_ring
          _ = (p:ℍ[ℚ])*(β'*star y):=by rw [hgy]; noncomm_ring
      have hcopCp:Nat.Coprime q.2.2 p:=hp.coprime_iff_not_dvd.mpr hnpC |>.symm
      let ca:=Nat.gcdA q.2.2 p
      let cb:=Nat.gcdB q.2.2 p
      have hbez:(1:ℤ)=q.2.2*ca+p*cb:=by
        have:=Nat.gcd_eq_gcd_ab q.2.2 p
        rw [hcopCp.gcd_eq_one] at this; exact this
      let g':ℍ[ℚ]:=(ca:ℍ[ℚ])*(β'*star y)+(cb:ℍ[ℚ])*g
      have hg'H:IsHurwitz g':=isHurwitz_add
        (isHurwitz_mul (isHurwitz_intCast _) (isHurwitz_mul hβ'H (isHurwitz_star hyH)))
        (isHurwitz_mul (isHurwitz_intCast _) hgH)
      have hgp:g=(p:ℍ[ℚ])*g':=by
        dsimp [g']
        calc g = ((1:ℤ):ℍ[ℚ])*g:=by simp
          _ = (((q.2.2:ℤ)*ca+(p:ℤ)*cb:ℤ):ℍ[ℚ])*g:=by rw [← hbez]
          _ = (ca:ℍ[ℚ])*((q.2.2:ℍ[ℚ])*g)+(p:ℍ[ℚ])*((cb:ℍ[ℚ])*g):=by
            have h1:(((q.2.2:ℤ)*ca+(p:ℤ)*cb:ℤ):ℍ[ℚ]) =
                (ca:ℍ[ℚ])*(q.2.2:ℍ[ℚ])+(p:ℍ[ℚ])*(cb:ℍ[ℚ]):=by
              push_cast; rw [coe_intCast_comm ca (q.2.2:ℍ[ℚ])]
            rw [h1,add_mul]; noncomm_ring
          _ = (ca:ℍ[ℚ])*((p:ℍ[ℚ])*(β'*star y))+(p:ℍ[ℚ])*((cb:ℍ[ℚ])*g):=by
            rw [hCg]
          _ = (p:ℍ[ℚ])*((ca:ℍ[ℚ])*(β'*star y)+(cb:ℍ[ℚ])*g):=by
            rw [← mul_assoc (ca:ℍ[ℚ]) (p:ℍ[ℚ]),mul_natCast_comm (ca:ℍ[ℚ]) p]; noncomm_ring
      have hα_fac:α=(p:ℍ[ℚ])*(y*g'):=by
        dsimp [α,v₀]; rw [hdivα,hgp,← mul_assoc y (p:ℍ[ℚ]),mul_natCast_comm y p,mul_assoc]
      exact alpha_ne_prime_mul h4 h7 hD hv₀ hgcd hq hp (isHurwitz_mul hyH hg'H) hα_fac
    · have hAv0:(q.1:ℍ[ℚ])*v₀=(p:ℍ[ℚ])*(star g*wv*g):=by
        have hleft:(q.1:ℍ[ℚ])*(v₀*(q.1:ℍ[ℚ])) =
            (q.1:ℍ[ℚ])*((p:ℍ[ℚ])*(star g*wv*g)):=by
          calc (q.1:ℍ[ℚ])*(v₀*(q.1:ℍ[ℚ]))
              = (star g*g)*(v₀*(star g*g)):=by rw [hstar_g]
            _ = star g*(g*v₀*star g)*g:=by simp only [mul_assoc]
            _ = star g*((q.1:ℚ) • ((p:ℚ) • wv))*g:=by rw [hgv_eq,hv_eq_pw]
            _ = (q.1:ℍ[ℚ])*((p:ℍ[ℚ])*(star g*wv*g)):=by
              rw [← Quaternion.coe_mul_eq_smul,← Quaternion.coe_mul_eq_smul]
              push_cast
              rw [← mul_assoc (star g) (q.1:ℍ[ℚ]),mul_natCast_comm (star g) q.1,
                mul_assoc (q.1:ℍ[ℚ]) (star g),
                ← mul_assoc (star g) (p:ℍ[ℚ]),mul_natCast_comm (star g) p]
              noncomm_ring
        have h1:=mul_left_cancel₀ (natCast_q_ne_zero hApos.ne') hleft
        rw [coe_natCast_comm q.1 v₀]; exact h1
      have hwProdH:IsHurwitz (star g*wv*g) :=
        isHurwitz_mul (isHurwitz_mul (isHurwitz_star hgH) hwvH) hgH
      rcases hwProdH with ⟨px,py,pz,pw,hpeq⟩
      have h1:=congrArg (fun t:ℍ[ℚ] => 2*t.imI) hAv0
      have h2:=congrArg (fun t:ℍ[ℚ] => 2*t.imJ) hAv0
      have h3:=congrArg (fun t:ℍ[ℚ] => 2*t.imK) hAv0
      rw [hpeq] at h1 h2 h3
      simp only [q_imI_mul,q_imJ_mul,q_imK_mul,Quaternion.re_natCast,Quaternion.imI_natCast,
        Quaternion.imJ_natCast,Quaternion.imK_natCast,mul_zero,add_zero,v₀] at h1 h2 h3
      have hx2_dvd:(p:ℤ)∣2*(q.1:ℤ)*x₀:=⟨2*py+pw,by exact_mod_cast show 2*(q.1:ℚ)*x₀=p*(2*py+pw) by linarith⟩
      have hy2_dvd:(p:ℤ)∣2*(q.1:ℤ)*y₀:=⟨2*pz+pw,by exact_mod_cast show 2*(q.1:ℚ)*y₀=p*(2*pz+pw) by linarith⟩
      have hz2_dvd:(p:ℤ)∣2*(q.1:ℤ)*z₀:=⟨pw,by exact_mod_cast show 2*(q.1:ℚ)*z₀=p*pw by linarith⟩
      have hcop2A:Nat.Coprime p (2*q.1) :=
        ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).mul_right (hp.coprime_iff_not_dvd.mpr hpA)
      have hx_dvd:p∣x₀.natAbs:=hcop2A.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul,mul_assoc] using Int.natCast_dvd.mp hx2_dvd)
      have hy_dvd:p∣y₀.natAbs:=hcop2A.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul,mul_assoc] using Int.natCast_dvd.mp hy2_dvd)
      have hz_dvd:p∣z₀.natAbs:=hcop2A.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul,mul_assoc] using Int.natCast_dvd.mp hz2_dvd)
      have hpg:=Nat.dvd_gcd hx_dvd (Nat.dvd_gcd hy_dvd hz_dvd)
      rw [hgcd] at hpg
      exact hp.ne_one (Nat.dvd_one.mp hpg)
  exact ⟨⟨g,u,v,y,hgH,huH,hvH,hyH,hlin,hstar_g,hdivα,hngA,hy_norm,
    vx,vy,vz,hgv_eq,hv_norm,hv_gcd⟩,trivial⟩
private lemma centralizer_v0 {m:ℕ} (hm0:0 < m) {x₀ y₀ z₀:ℤ}
    (hv₀:x₀^2+y₀^2+z₀^2=(m:ℤ))
    {γ:ℍ[ℚ]} (hcomm:γ*qmk 0 x₀ y₀ z₀=qmk 0 x₀ y₀ z₀*γ) :
    ∃ r s:ℚ,γ=(r:ℍ[ℚ])+s • qmk 0 x₀ y₀ z₀:=by
  have h1:=congrArg (fun q:ℍ[ℚ] => q.imI) hcomm
  have h2:=congrArg (fun q:ℍ[ℚ] => q.imJ) hcomm
  have h3:=congrArg (fun q:ℍ[ℚ] => q.imK) hcomm
  simp only [q_imI_mul,q_imJ_mul,q_imK_mul] at h1 h2 h3
  have e1:γ.imJ*z₀=γ.imK*y₀:=by linarith
  have e2:γ.imK*x₀=γ.imI*z₀:=by linarith
  have e3:γ.imI*y₀=γ.imJ*x₀:=by linarith
  have hne:x₀ ≠ 0∨y₀ ≠ 0∨z₀ ≠ 0:=by
    by_contra! h
    rcases h with ⟨rfl,rfl,rfl⟩
    simp at hv₀; omega
  rcases hne with hx | hy | hz
  · have hxQ:(x₀:ℚ) ≠ 0:=by exact_mod_cast hx
    refine ⟨γ.re,γ.imI/x₀,q_ext (by simp) (by simp; field_simp)
      (by simp; field_simp; linarith) (by simp; field_simp; linarith)⟩
  · have hyQ:(y₀:ℚ) ≠ 0:=by exact_mod_cast hy
    refine ⟨γ.re,γ.imJ/y₀,q_ext (by simp) (by simp; field_simp; linarith)
      (by simp; field_simp) (by simp; field_simp; linarith)⟩
  · have hzQ:(z₀:ℚ) ≠ 0:=by exact_mod_cast hz
    refine ⟨γ.re,γ.imK/z₀,q_ext (by simp) (by simp; field_simp; linarith)
      (by simp; field_simp; linarith) (by simp; field_simp)⟩
private lemma hurwitz_inter_field {m:ℕ} (h4:¬ 4∣m)
    {x₀ y₀ z₀:ℤ} (hv₀:x₀^2+y₀^2+z₀^2=(m:ℤ))
    (hgcd:Nat.gcd x₀.natAbs (Nat.gcd y₀.natAbs z₀.natAbs)=1)
    {z:ℍ[ℚ]} (hzH:IsHurwitz z) {r s:ℚ}
    (hz_eq:z=(r:ℍ[ℚ])+s • qmk 0 x₀ y₀ z₀) :
    ∃ a b : ℤ,
      z = if m % 8=3 then (a:ℍ[ℚ])+(b:ℍ[ℚ])*(((1:ℍ[ℚ])+qmk 0 x₀ y₀ z₀)*(1/2:ℚ))
          else (a:ℍ[ℚ])+(b:ℍ[ℚ])*qmk 0 x₀ y₀ z₀:=by
  rcases hzH with ⟨hx,hy,hz,hw,hzw⟩
  have hi1:(2*s)*x₀=2*hy+hw:=by
    have:=congrArg (fun t:ℍ[ℚ] => 2*t.imI) (hz_eq.symm.trans hzw)
    simp at this; linarith
  have hi2:(2*s)*y₀=2*hz+hw:=by
    have:=congrArg (fun t:ℍ[ℚ] => 2*t.imJ) (hz_eq.symm.trans hzw)
    simp at this; linarith
  have hi3:(2*s)*z₀=hw:=by
    have:=congrArg (fun t:ℍ[ℚ] => 2*t.imK) (hz_eq.symm.trans hzw)
    simp at this; linarith
  have hr0:2*r=2*hx+hw:=by
    have:=congrArg (fun t:ℍ[ℚ] => 2*t.re) (hz_eq.symm.trans hzw)
    simp at this; linarith
  let t:=2*s
  have hi1':t*x₀=2*hy+hw:=hi1
  have hi2':t*y₀=2*hz+hw:=hi2
  have hi3':t*z₀=hw:=hi3
  have hden:t.den=1:=by
    have hq_x:(t.den:ℤ)∣t.num*x₀:=by
      have:((t.num*x₀:ℤ):ℚ)=(t.den:ℚ)*(2*hy+hw):=by
        rw [← hi1']; push_cast; rw [← mul_assoc,mul_comm (t.den:ℚ) t,Rat.mul_den_eq_num]
      exact ⟨2*hy+hw,by exact_mod_cast this⟩
    have hq_y:(t.den:ℤ)∣t.num*y₀:=by
      have:((t.num*y₀:ℤ):ℚ)=(t.den:ℚ)*(2*hz+hw):=by
        rw [← hi2']; push_cast; rw [← mul_assoc,mul_comm (t.den:ℚ) t,Rat.mul_den_eq_num]
      exact ⟨2*hz+hw,by exact_mod_cast this⟩
    have hq_z:(t.den:ℤ)∣t.num*z₀:=by
      have:((t.num*z₀:ℤ):ℚ)=(t.den:ℚ)*hw:=by
        rw [← hi3']; push_cast; rw [← mul_assoc,mul_comm (t.den:ℚ) t,Rat.mul_den_eq_num]
      exact ⟨hw,by exact_mod_cast this⟩
    have hcop:Nat.Coprime t.den t.num.natAbs:=t.reduced.symm
    have hdx:t.den∣x₀.natAbs:=hcop.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hq_x)
    have hdy:t.den∣y₀.natAbs:=hcop.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hq_y)
    have hdz:t.den∣z₀.natAbs:=hcop.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hq_z)
    have hdg:=Nat.dvd_gcd hdx (Nat.dvd_gcd hdy hdz)
    rw [hgcd] at hdg
    exact Nat.dvd_one.mp hdg
  have hts_int:∃ k:ℤ,2*s=k:=⟨t.num,by
    change t=t.num; rw [← Rat.num_div_den t,hden]; simp⟩
  obtain ⟨b,hb⟩:=hts_int
  have h2r_int:∃ a:ℤ,2*r=a:=⟨2*hx+hw,by push_cast; linarith⟩
  obtain ⟨a2,ha2⟩:=h2r_int
  have hs_eq:s=(b:ℚ)/2:=by linarith
  have hr_eq:r=(a2:ℚ)/2:=by linarith
  by_cases hm3:m % 8=3
  · simp only [hm3,if_true]
    have hpar:a2 % 2=b % 2:=by
      have heq:(b:ℤ)*z₀=hw:=by exact_mod_cast show ((b:ℚ)*z₀)=hw by rw [← hb]; exact hi3
      have hre:a2=2*hx+hw:=by exact_mod_cast show (a2:ℚ)=2*hx+hw by linarith
      obtain ⟨_,_,hzo⟩:=mod8_3_odd_coords hm3 hv₀
      have:b % 2=hw % 2:=by rw [← heq,Int.mul_emod,hzo]; omega
      omega
    refine ⟨(a2-b)/2,b,?_⟩
    have ha_eq:(a2:ℤ)=2*((a2-b)/2)+b:=by omega
    rw [hz_eq,hs_eq,hr_eq]
    have ha_q:((a2-b)/2:ℤ)*2+b=a2:=by omega
    refine q_ext ?_ ?_ ?_ ?_
    · simp; have ha_q':(((a2-b)/2:ℤ):ℚ)*2+b=a2:=by exact_mod_cast ha_q
      linarith
    · simp; ring
    · simp; ring
    · simp; ring
  · simp only [hm3,if_false]
    have hbeven:2∣b:=by
      by_contra hodd
      have hbo:b % 2=1:=by omega
      have hx2:(b:ℤ)*x₀=2*hy+hw:=by exact_mod_cast show (b:ℚ)*x₀=2*hy+hw by rw [← hb]; exact hi1
      have hy2:(b:ℤ)*y₀=2*hz+hw:=by exact_mod_cast show (b:ℚ)*y₀=2*hz+hw by rw [← hb]; exact hi2
      have hz2:(b:ℤ)*z₀=hw:=by exact_mod_cast show (b:ℚ)*z₀=hw by rw [← hb]; exact hi3
      rcases Int.emod_two_eq_zero_or_one hw with hww | hww
      · have:(4:ℤ)∣x₀^2+y₀^2+z₀^2:=by
          have h2x:2∣x₀:=by
            have h1:b*x₀ % 2=0:=by rw [hx2]; omega
            rw [Int.mul_emod,hbo] at h1; exact Int.dvd_of_emod_eq_zero (by omega)
          have h2y:2∣y₀:=by
            have h1:b*y₀ % 2=0:=by rw [hy2]; omega
            rw [Int.mul_emod,hbo] at h1; exact Int.dvd_of_emod_eq_zero (by omega)
          have h2z:2∣z₀:=by
            have h1:b*z₀ % 2=0:=by rw [hz2]; omega
            rw [Int.mul_emod,hbo] at h1; exact Int.dvd_of_emod_eq_zero (by omega)
          obtain ⟨u,rfl⟩:=h2x; obtain ⟨v,rfl⟩:=h2y; obtain ⟨w,rfl⟩:=h2z
          ring_nf; omega
        rw [hv₀] at this
        exact h4 (Int.natCast_dvd.mp this)
      · have hxo:x₀ % 2=1:=by
          have h1:b*x₀ % 2=1:=by rw [hx2]; omega
          rw [Int.mul_emod,hbo] at h1; omega
        have hyo:y₀ % 2=1:=by
          have h1:b*y₀ % 2=1:=by rw [hy2]; omega
          rw [Int.mul_emod,hbo] at h1; omega
        have hzo:z₀ % 2=1:=by
          have h1:b*z₀ % 2=1:=by rw [hz2]; omega
          rw [Int.mul_emod,hbo] at h1; omega
        have sq8:∀ t:ℤ,t % 2=1 → t^2 % 8=1:=by
          intro t ht; obtain ⟨k,rfl⟩:∃ k,t=2*k+1:=⟨(t-1)/2,by omega⟩
          obtain ⟨s,hs⟩:=Int.even_mul_succ_self k
          have:(2*k+1)^2=8*s+1:=by linarith
          omega
        have:=sq8 x₀ hxo; have:=sq8 y₀ hyo; have:=sq8 z₀ hzo
        omega
    obtain ⟨b2,rfl⟩:=hbeven
    have haeven:2∣a2:=by
      have hz2:2*(b2*z₀)=hw:=by
        have hq2:((2*b2:ℤ):ℚ)*z₀=hw:=by rw [← hb]; exact hi3
        have hz2':(2*b2:ℤ)*z₀=hw:=by exact_mod_cast hq2
        linarith
      have hae:a2=2*hx+hw:=by exact_mod_cast show (a2:ℚ)=2*hx+hw by linarith
      exact ⟨hx+b2*z₀,by omega⟩
    obtain ⟨a,rfl⟩:=haeven
    refine ⟨a,b2,?_⟩
    rw [hz_eq,hs_eq,hr_eq]
    refine q_ext ?_ ?_ ?_ ?_
    · rw [q_re_add,q_re_add,q_re_mul]
      change ((2*a:ℤ):ℚ)/2+((2*b2:ℤ):ℚ)/2*0 =
        (a:ℚ)+((b2:ℚ)*0-0*x₀-0*y₀-0*z₀)
      push_cast; ring
    · rw [q_imI_add,q_imI_add,q_imI_mul]
      change 0+((2*b2:ℤ):ℚ)/2*x₀=0+((b2:ℚ)*x₀+0*0+0*z₀-0*y₀)
      push_cast; ring
    · rw [q_imJ_add,q_imJ_add,q_imJ_mul]
      change 0+((2*b2:ℤ):ℚ)/2*y₀=0+((b2:ℚ)*y₀-0*z₀+0*0+0*x₀)
      push_cast; ring
    · rw [q_imK_add,q_imK_add,q_imK_mul]
      change 0+((2*b2:ℤ):ℚ)/2*z₀=0+((b2:ℚ)*z₀+0*y₀-0*x₀+0*0)
      push_cast; ring
private lemma qform_min_ge (A B C:ℤ) (hA:0 < A) (hAC:A ≤ C) (hB:B.natAbs ≤ A)
    (x y:ℤ) (hnz:x ≠ 0∨y ≠ 0) :
    A ≤ A*x^2+B*x*y+C*y^2 ∧
    (x ≠ 0 → y ≠ 0 → C ≤ A*x^2+B*x*y+C*y^2) ∧
    (x ≠ 0 → y ≠ 0 → A < C → A < A*x^2+B*x*y+C*y^2):=by
  have hBx:-A ≤ B∧B ≤ A:=abs_le.mp (by exact_mod_cast hB)
  have hxy:B*x*y ≥ - (A*x.natAbs*y.natAbs):=by
    have:|B*x*y| ≤ A * |x| * |y|:=by
      rw [abs_mul,abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (abs_le.mpr hBx) (abs_nonneg _)) le_rfl (abs_nonneg _) (by positivity)
    have:=neg_le_of_abs_le this
    simpa [Int.natCast_natAbs] using this
  have hx2:x^2=(x.natAbs:ℤ)^2:=(Int.natAbs_sq x).symm
  have hy2:y^2=(y.natAbs:ℤ)^2:=(Int.natAbs_sq y).symm
  have hlb:A*(x.natAbs:ℤ)^2-A*x.natAbs*y.natAbs+C*(y.natAbs:ℤ)^2 ≤
      A*x^2+B*x*y+C*y^2:=by rw [hx2,hy2]; linarith
  have both_nz_ge_C:x ≠ 0 → y ≠ 0 →
      C ≤ A*(x.natAbs:ℤ)^2-A*x.natAbs*y.natAbs+C*(y.natAbs:ℤ)^2:=by
    intro hx0 hy0
    have hy1_nat:1 ≤ y.natAbs:=Int.natAbs_pos.mpr hy0
    have hny1:1 ≤ (y.natAbs:ℤ)^2:=by
      have:(1:ℤ) ≤ y.natAbs:=by exact_mod_cast hy1_nat
      nlinarith
    have hx1_nat:1 ≤ x.natAbs:=Int.natAbs_pos.mpr hx0
    have hxy_pos:1 ≤ (x.natAbs:ℤ)*(y.natAbs:ℤ):=by
      have hx1:(1:ℤ) ≤ x.natAbs:=by exact_mod_cast hx1_nat
      have hy1:(1:ℤ) ≤ y.natAbs:=by exact_mod_cast hy1_nat
      nlinarith
    have hsum1:1 ≤ (x.natAbs:ℤ)^2-x.natAbs*y.natAbs+(y.natAbs:ℤ)^2:=by
      nlinarith [sq_nonneg ((x.natAbs:ℤ)-y.natAbs)]
    have h1:0 ≤ A*((x.natAbs:ℤ)^2-x.natAbs*y.natAbs+(y.natAbs:ℤ)^2-1) :=
      mul_nonneg hA.le (by linarith)
    have h2:0 ≤ (C-A)*((y.natAbs:ℤ)^2-1) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  refine ⟨?_,?_,?_⟩
  · by_cases hx0:x=0
    · have hy0:y ≠ 0:=hnz.resolve_left (not_not.mpr hx0)
      have hy1:1 ≤ y^2:=by have:=sq_pos_of_ne_zero hy0; omega
      rw [hx0]; nlinarith
    · by_cases hy0:y=0
      · have hx1:1 ≤ x^2:=by have:=sq_pos_of_ne_zero hx0; omega
        rw [hy0]; nlinarith
      · have:=both_nz_ge_C hx0 hy0
        linarith
  · intro hx0 hy0
    have:=both_nz_ge_C hx0 hy0
    linarith
  · intro hx0 hy0 hlt
    have:=both_nz_ge_C hx0 hy0
    linarith
private lemma sl2_reduced_unique {D:ℕ}
    {q₁ q₂:ℕ × ℤ × ℕ} (hq₁:q₁∈reducedFormsSet D) (hq₂:q₂∈reducedFormsSet D)
    (p q r s:ℤ) (hdet:p*s-q*r=1)
    (hform:∀ u v:ℤ,
      (q₂.1:ℤ)*u^2+q₂.2.1*u*v+(q₂.2.2:ℤ)*v^2 =
      (q₁.1:ℤ)*(p*u+r*v)^2+q₁.2.1*(p*u+r*v)*(q*u+s*v) +
        (q₁.2.2:ℤ)*(q*u+s*v)^2) :
    q₁=q₂:=by
  let A₁:ℤ:=q₁.1; let B₁:ℤ:=q₁.2.1; let C₁:ℤ:=q₁.2.2
  let A₂:ℤ:=q₂.1; let B₂:ℤ:=q₂.2.1; let C₂:ℤ:=q₂.2.2
  have h1_pos:0 < A₁:=by dsimp [A₁]; exact_mod_cast hq₁.1
  have h1_AC:A₁ ≤ C₁:=by dsimp [A₁,C₁]; exact_mod_cast hq₁.2.1
  have h1_B:B₁.natAbs ≤ A₁:=by dsimp [A₁,B₁]; exact_mod_cast hq₁.2.2.1
  have h1_bd:(B₁.natAbs=q₁.1∨q₁.1=q₁.2.2) → 0 ≤ B₁:=hq₁.2.2.2.1
  have h2_pos:0 < A₂:=by dsimp [A₂]; exact_mod_cast hq₂.1
  have h2_AC:A₂ ≤ C₂:=by dsimp [A₂,C₂]; exact_mod_cast hq₂.2.1
  have h2_B:B₂.natAbs ≤ A₂:=by dsimp [A₂,B₂]; exact_mod_cast hq₂.2.2.1
  have h2_bd:(B₂.natAbs=q₂.1∨q₂.1=q₂.2.2) → 0 ≤ B₂:=hq₂.2.2.2.1
  have hmin_ge:=qform_min_ge
  have hf_pq:A₂=A₁*p^2+B₁*p*q+C₁*q^2:=by simpa using hform 1 0
  have h1_le_2:A₁ ≤ A₂:=by
    have hnz:p ≠ 0∨q ≠ 0:=by by_contra! h; rcases h with ⟨hp0,hq0⟩; rw [hp0,hq0] at hdet; simp at hdet
    rw [hf_pq]; exact (hmin_ge A₁ B₁ C₁ h1_pos h1_AC h1_B p q hnz).1
  have hf_sq:A₁=A₂*s^2+B₂*s*(-q)+C₂*(-q)^2:=by
    have hinv:=hform s (-q)
    have hp1:p*s+r*(-q)=1:=by linarith
    have hq0:q*s+s*(-q)=0:=by ring
    rw [hp1,hq0] at hinv
    linarith
  have h2_le_1:A₂ ≤ A₁:=by
    have hnz:s ≠ 0 ∨ -q ≠ 0:=by
      by_contra! h; rcases h with ⟨hs0,hq0⟩; have hq0':q=0:=by omega
      rw [hs0,hq0'] at hdet; simp at hdet
    rw [hf_sq]; exact (hmin_ge A₂ B₂ C₂ h2_pos h2_AC h2_B s (-q) hnz).1
  have hAeq:A₁=A₂:=le_antisymm h1_le_2 h2_le_1
  have hq1_eq:q₁.1=q₂.1:=by dsimp [A₁,A₂] at hAeq; exact_mod_cast hAeq
  have hB_sq:B₁^2=B₂^2+4*A₁*(C₁-C₂):=by
    have hd1:4*A₁*C₁-B₁^2=(D:ℤ):=hq₁.2.2.2.2.1
    have hd2:4*A₂*C₂-B₂^2=(D:ℤ):=hq₂.2.2.2.2.1
    rw [← hAeq] at hd2
    linarith
  have h_eq_A:∀ (A B C:ℤ) (hA:0 < A) (hAC:A < C) (hB:B.natAbs ≤ A) (x y:ℤ),
      (x ≠ 0∨y ≠ 0) → A*x^2+B*x*y+C*y^2=A → y=0:=by
    intro A B C hA hAC hB x y hnz heq
    by_contra hy0
    by_cases hx0:x=0
    · rw [hx0] at heq; simp at heq
      have hy1:1 ≤ y^2:=by have:=sq_pos_of_ne_zero hy0; omega
      nlinarith
    · have hlt:=(hmin_ge A B C hA hAC.le hB x y hnz).2.2 hx0 hy0 hAC
      omega
  by_cases h1lt:A₁ < C₁
  · by_cases h2lt:A₂ < C₂
    · have hq0 : q=0:=h_eq_A A₁ B₁ C₁ h1_pos h1lt h1_B p q
        (by by_contra! h; rcases h with ⟨hp0,hq0⟩; rw [hp0,hq0] at hdet; simp at hdet)
        (by rw [← hf_pq,hAeq])
      rw [hq0,zero_mul,sub_zero] at hdet
      have hps:p*s=1:=hdet
      have hB_rel:B₂=B₁+2*A₁*(p*r):=by
        have h11:=hform 1 1
        have h1m1:=hform 1 (-1)
        rw [hq0] at h11 h1m1
        dsimp [A₁,B₁,C₁,A₂,B₂,C₂] at h11 h1m1 hAeq ⊢
        have hsub:(2:ℤ)*B₂=(2:ℤ)*(A₁*(2*p*r)+B₁*(p*s)):=by
          linear_combination h11-h1m1
        rw [hps,mul_one] at hsub
        linarith
      have hB1:=abs_le.mp (by exact_mod_cast h1_B:|B₁| ≤ A₁)
      have hB2:=abs_le.mp (by exact_mod_cast h2_B:|B₂| ≤ A₂)
      rw [← hAeq] at hB2
      have hpr_bd:-1 ≤ p*r∧p*r ≤ 1:=by
        constructor <;> nlinarith
      have hpr0:p*r=0:=by
        by_contra hpr_ne
        rcases (by omega:p*r=1∨p*r = -1) with hpr1 | hprm1
        · rw [hpr1] at hB_rel
          have hB1_eq:B₁ = -A₁:=by linarith
          have hB1pos:0 ≤ B₁:=h1_bd (Or.inl (by
            have h1:B₁.natAbs=A₁.natAbs:=by rw [hB1_eq,Int.natAbs_neg]
            have h2:(A₁.natAbs:ℤ)=(q₁.1:ℤ):=Int.natAbs_of_nonneg h1_pos.le
            exact h1.trans (by exact_mod_cast h2)))
          omega
        · rw [hprm1] at hB_rel
          have hB2_eq:B₂ = -A₁:=by linarith
          have hB2pos:0 ≤ B₂:=h2_bd (Or.inl (by
            have h1:B₂.natAbs=A₁.natAbs:=by rw [hB2_eq,Int.natAbs_neg]
            have h2:(A₁.natAbs:ℤ)=(q₂.1:ℤ):=by
              rw [hAeq]; exact Int.natAbs_of_nonneg h2_pos.le
            exact h1.trans (by exact_mod_cast h2)))
          omega
      have hBeq:B₁=B₂:=by rw [hB_rel,hpr0]; ring
      have hCeq:C₁=C₂:=by rw [hBeq] at hB_sq; nlinarith
      rcases q₁ with ⟨a1,b1,c1⟩; rcases q₂ with ⟨a2,b2,c2⟩
      simp only [Prod.mk.injEq]
      exact ⟨hq1_eq,hBeq,by dsimp [C₁,C₂] at hCeq; exact_mod_cast hCeq⟩
    · have h2eq:A₂=C₂:=le_antisymm h2_AC (le_of_not_gt h2lt)
      have hf_rs:A₁=A₁*r^2+B₁*r*s+C₁*s^2:=by
        have:=hform 0 1
        dsimp [A₂,C₂] at h2eq
        rw [← h2eq] at this
        dsimp [A₁,B₁,C₁,A₂] at hAeq ⊢
        rw [← hAeq] at this; linarith
      have hq0:q=0:=h_eq_A A₁ B₁ C₁ h1_pos h1lt h1_B p q
        (by by_contra! h; rcases h with ⟨hp0,hq0⟩; rw [hp0,hq0] at hdet; simp at hdet)
        (by rw [← hf_pq,hAeq])
      have hs0:s=0:=h_eq_A A₁ B₁ C₁ h1_pos h1lt h1_B r s
        (by by_contra! h; rcases h with ⟨hr0,hs0⟩; rw [hr0,hs0] at hdet; simp at hdet) hf_rs.symm
      rw [hq0,hs0] at hdet; simp at hdet
  · have h1eq:A₁=C₁:=le_antisymm h1_AC (le_of_not_gt h1lt)
    by_cases h2lt:A₂ < C₂
    · have hf_rp:A₂=A₂*(-r)^2+B₂*(-r)*p+C₂*p^2:=by
        have hinv:=hform (-r) p
        have hp0:p*(-r)+r*p=0:=by ring
        have hq1:q*(-r)+s*p=1:=by linarith
        rw [hp0,hq1] at hinv
        dsimp [A₁,C₁] at h1eq
        rw [← h1eq] at hinv
        dsimp [A₁,B₂,C₂,A₂] at hAeq ⊢
        rw [hAeq] at hinv; linarith
      have hq0_neg:-q=0:=h_eq_A A₂ B₂ C₂ h2_pos h2lt h2_B s (-q)
        (by by_contra! h; rcases h with ⟨hs0,hq0⟩; rw [hs0,show q=0 by omega] at hdet; simp at hdet)
        (by rw [← hf_sq,← hAeq])
      have hq0:q=0:=by omega
      have hp0:p=0:=h_eq_A A₂ B₂ C₂ h2_pos h2lt h2_B (-r) p
        (by by_contra! h; rcases h with ⟨hr0,hp0⟩; rw [hp0,show r=0 by omega] at hdet; simp at hdet) hf_rp.symm
      rw [hq0,hp0] at hdet; simp at hdet
    · have h2eq:A₂=C₂:=le_antisymm h2_AC (le_of_not_gt h2lt)
      have hCeq:C₁=C₂:=by rw [← h1eq,← h2eq,hAeq]
      have hB1pos:0 ≤ B₁:=h1_bd (Or.inr (by dsimp [A₁,C₁] at h1eq; exact_mod_cast h1eq))
      have hB2pos:0 ≤ B₂:=h2_bd (Or.inr (by dsimp [A₂,C₂] at h2eq; exact_mod_cast h2eq))
      have hBsq:B₁^2=B₂^2:=by rw [hCeq] at hB_sq; linarith
      have hBeq:B₁=B₂:=by
        have hfact:(B₁-B₂)*(B₁+B₂)=0:=by linarith
        rcases mul_eq_zero.mp hfact with h | h <;> omega
      rcases q₁ with ⟨a1,b1,c1⟩; rcases q₂ with ⟨a2,b2,c2⟩
      simp only [Prod.mk.injEq]
      exact ⟨hq1_eq,hBeq,by dsimp [C₁,C₂] at hCeq; exact_mod_cast hCeq⟩
private lemma qfield_mul {v₀:ℍ[ℚ]} {m:ℕ} (hv02:v₀*v₀ = -(m:ℍ[ℚ]))
    (r₁ s₁ r₂ s₂:ℚ) :
    ((r₁:ℍ[ℚ])+s₁ • v₀)*((r₂:ℍ[ℚ])+s₂ • v₀) =
    ((r₁*r₂-s₁*s₂*m:ℚ):ℍ[ℚ])+(r₁*s₂+s₁*r₂) • v₀:=by
  rw [q_smul_eq,q_smul_eq,q_smul_eq]
  have h1:v₀*(r₂:ℍ[ℚ])=(r₂:ℍ[ℚ])*v₀:=mul_coe_comm v₀ r₂
  have h2:v₀*qmk s₂ 0 0 0=qmk s₂ 0 0 0*v₀:=q_mul_qmk_comm v₀ s₂
  have hL:((r₁:ℍ[ℚ])+qmk s₁ 0 0 0*v₀)*((r₂:ℍ[ℚ])+qmk s₂ 0 0 0*v₀) =
      (r₁:ℍ[ℚ])*(r₂:ℍ[ℚ])+((r₁:ℍ[ℚ])*qmk s₂ 0 0 0)*v₀ +
        (qmk s₁ 0 0 0*(v₀*(r₂:ℍ[ℚ]))+qmk s₁ 0 0 0*(v₀*qmk s₂ 0 0 0)*v₀):=by
    noncomm_ring
  rw [hL,h1,h2]
  calc (r₁ : ℍ[ℚ])*(r₂:ℍ[ℚ])+((r₁:ℍ[ℚ])*qmk s₂ 0 0 0)*v₀ +
        (qmk s₁ 0 0 0*((r₂:ℍ[ℚ])*v₀)+qmk s₁ 0 0 0*(qmk s₂ 0 0 0*v₀)*v₀)
      = ((r₁:ℍ[ℚ])*(r₂:ℍ[ℚ])+qmk s₁ 0 0 0*qmk s₂ 0 0 0*(v₀*v₀)) +
        ((r₁:ℍ[ℚ])*qmk s₂ 0 0 0+qmk s₁ 0 0 0*(r₂:ℍ[ℚ]))*v₀:=by noncomm_ring
    _ = ((r₁*r₂-s₁*s₂*m:ℚ):ℍ[ℚ])+qmk (r₁*s₂+s₁*r₂) 0 0 0*v₀:=by
        rw [hv02]
        congr 1
        · refine QuaternionAlgebra.ext (by simp; ring) (by simp) (by simp) (by simp)
        · congr 1
          refine QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp)
private lemma sl2_equiv_of_orbits {m D:ℕ} (hm0:0 < m) (h4:¬ 4∣m) (h7:m % 8 ≠ 7)
    (hD:D=if m % 8=3 then m else 4*m)
    {x₀ y₀ z₀:ℤ} (hv₀:x₀^2+y₀^2+z₀^2=(m:ℤ))
    (hgcd:Nat.gcd x₀.natAbs (Nat.gcd y₀.natAbs z₀.natAbs)=1)
    {q₁ q₂:ℕ × ℤ × ℕ} (hq₁:q₁∈reducedFormsSet D) (hq₂:q₂∈reducedFormsSet D)
    (r₁:IdealRep m (qmk 0 x₀ y₀ z₀) q₁) (r₂:IdealRep m (qmk 0 x₀ y₀ z₀) q₂)
    {w:ℍ[ℚ]} (hwH:IsHurwitz w) (hwn:w.normSq=1)
    (horb:w*qmk 0 r₁.vx r₁.vy r₁.vz*star w=qmk 0 r₂.vx r₂.vy r₂.vz) :
    q₁=q₂:=by
  let v₀:=qmk 0 x₀ y₀ z₀
  have hv02:v₀*v₀ = -(m:ℍ[ℚ]):=by
    refine QuaternionAlgebra.ext ?_ (by simp [v₀]; ring) (by simp [v₀]; ring) (by simp [v₀]; ring)
    have hm_q:0*0-(x₀:ℚ)*x₀-y₀*y₀-z₀*z₀ = -(m:ℚ):=by
      have:(x₀:ℚ)^2+y₀^2+z₀^2=(m:ℚ):=by exact_mod_cast hv₀
      linear_combination -this
    simpa [v₀] using hm_q
  let α₁:=alphaOf m v₀ q₁
  let α₂:=alphaOf m v₀ q₂
  have hA1:0 < q₁.1:=hq₁.1
  have hA2:0 < q₂.1:=hq₂.1
  have hA1Q:(q₁.1:ℚ) ≠ 0:=by exact_mod_cast hA1.ne'
  have hA2Q:(q₂.1:ℚ) ≠ 0:=by exact_mod_cast hA2.ne'
  let γ:ℍ[ℚ]:=(q₂.1:ℚ)⁻¹ • (star r₂.g*w*r₁.g)
  have hwg1:w*r₁.g=r₂.g*γ:=by
    have hg2star:r₂.g*star r₂.g=(q₂.1:ℍ[ℚ]):=by
      rw [Quaternion.self_mul_star,r₂.normG]; norm_cast
    dsimp [γ]
    rw [q_smul_eq,mul_assoc (star r₂.g) w r₁.g,← mul_assoc r₂.g (qmk _ 0 0 0),
      q_mul_qmk_comm r₂.g,mul_assoc (qmk _ 0 0 0) r₂.g,
      ← mul_assoc r₂.g (star r₂.g),hg2star,← q_smul_eq]
    have hqmk2:(q₂.1:ℍ[ℚ])=qmk (q₂.1:ℚ) 0 0 0 :=
      QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp)
    rw [hqmk2,← q_smul_eq,smul_smul,inv_mul_cancel₀ hA2Q,one_smul]
  have hcomm_v0:γ*v₀=v₀*γ:=by
    have hv1:r₁.g*v₀*star r₁.g=(q₁.1:ℚ) • qmk 0 r₁.vx r₁.vy r₁.vz:=r₁.v_eq
    have hv2:r₂.g*v₀*star r₂.g=(q₂.1:ℚ) • qmk 0 r₂.vx r₂.vy r₂.vz:=r₂.v_eq
    have hstar_g2:star r₂.g*r₂.g=(q₂.1:ℍ[ℚ]):=r₂.divA
    have h1:r₂.g*(γ*v₀*star γ)*star r₂.g =
        ((q₁.1:ℚ)*(q₂.1:ℚ)⁻¹) • (r₂.g*v₀*star r₂.g):=by
      have hstar_w:star (w*r₁.g)=star γ*star r₂.g:=by
        rw [hwg1,star_mul]
      calc r₂.g*(γ*v₀*star γ)*star r₂.g
          = (r₂.g*γ)*v₀*(star γ*star r₂.g):=by noncomm_ring
        _ = (w*r₁.g)*v₀*star (w*r₁.g):=by rw [← hwg1,hstar_w]
        _ = w*(r₁.g*v₀*star r₁.g)*star w:=by rw [star_mul]; noncomm_ring
        _ = w*((q₁.1:ℚ) • qmk 0 r₁.vx r₁.vy r₁.vz)*star w:=by rw [hv1]
        _ = (q₁.1:ℚ) • (w*qmk 0 r₁.vx r₁.vy r₁.vz*star w):=by
          exact q_smul_conj (q₁.1:ℚ) w (qmk 0 r₁.vx r₁.vy r₁.vz)
        _ = (q₁.1:ℚ) • qmk 0 r₂.vx r₂.vy r₂.vz:=by rw [horb]
        _ = ((q₁.1:ℚ)*(q₂.1:ℚ)⁻¹) • ((q₂.1:ℚ) • qmk 0 r₂.vx r₂.vy r₂.vz):=by
          rw [smul_smul,mul_assoc,inv_mul_cancel₀ hA2Q,mul_one]
        _ = ((q₁.1:ℚ)*(q₂.1:ℚ)⁻¹) • (r₂.g*v₀*star r₂.g):=by rw [← hv2]
    have h2:(q₂.1:ℚ)^2 • (γ*v₀*star γ)=((q₁.1:ℚ)*(q₂.1:ℚ)) • v₀:=by
      have hmul:=congrArg (fun t:ℍ[ℚ] => star r₂.g*t*r₂.g) h1
      have hsq2:(q₂.1:ℍ[ℚ])*(q₂.1:ℍ[ℚ])=qmk ((q₂.1:ℚ)^2) 0 0 0 :=
        QuaternionAlgebra.ext (by simp [sq]) (by simp) (by simp) (by simp)
      have hl : star r₂.g*(r₂.g*(γ*v₀*star γ)*star r₂.g)*r₂.g =
          (q₂.1:ℚ)^2 • (γ*v₀*star γ):=by
        calc star r₂.g*(r₂.g*(γ*v₀*star γ)*star r₂.g)*r₂.g
            = (star r₂.g*r₂.g)*(γ*v₀*star γ)*(star r₂.g*r₂.g):=by noncomm_ring
          _ = (q₂.1:ℍ[ℚ])*(γ*v₀*star γ)*(q₂.1:ℍ[ℚ]):=by rw [hstar_g2]
          _ = (q₂.1:ℚ)^2 • (γ*v₀*star γ):=by
            rw [q_smul_eq,← hsq2,mul_assoc (q₂.1:ℍ[ℚ]),mul_natCast_comm (γ*v₀*star γ) q₂.1,
              ← mul_assoc]
      have hr : star r₂.g*(((q₁.1:ℚ)*(q₂.1:ℚ)⁻¹) • (r₂.g*v₀*star r₂.g))*r₂.g =
          ((q₁.1:ℚ)*(q₂.1:ℚ)) • v₀:=by
        calc star r₂.g*(((q₁.1:ℚ)*(q₂.1:ℚ)⁻¹) • (r₂.g*v₀*star r₂.g))*r₂.g
            = ((q₁.1:ℚ)*(q₂.1:ℚ)⁻¹) • ((star r₂.g*r₂.g)*v₀*(star r₂.g*r₂.g)):=by
              rw [q_smul_eq,q_smul_eq,← mul_assoc (star r₂.g),q_mul_qmk_comm (star r₂.g)]; noncomm_ring
          _ = ((q₁.1:ℚ)*(q₂.1:ℚ)⁻¹) • ((q₂.1:ℚ)^2 • v₀):=by
            congr 1
            rw [hstar_g2,q_smul_eq,← hsq2,mul_assoc (q₂.1:ℍ[ℚ]) v₀ (q₂.1:ℍ[ℚ]),
              mul_natCast_comm v₀ q₂.1,← mul_assoc]
          _ = ((q₁.1:ℚ)*(q₂.1:ℚ)) • v₀:=by
            rw [smul_smul]; congr 1; field_simp
      exact hl.symm.trans (hmul.trans hr)
    have hγnorm:γ.normSq=(q₁.1:ℚ)*(q₂.1:ℚ)⁻¹:=by
      dsimp [γ]
      rw [Quaternion.normSq_smul,map_mul,map_mul,Quaternion.normSq_star,r₂.normG,hwn,r₁.normG,
        mul_one,inv_pow]
      field_simp
    have hγ_eq:γ*v₀*star γ=v₀*(γ*star γ):=by
      have hq20:(q₂.1:ℚ)^2 ≠ 0:=pow_ne_zero 2 hA2Q
      have h3:γ*v₀*star γ=((q₁.1:ℚ)*(q₂.1:ℚ)⁻¹) • v₀:=by
        apply smul_right_injective ℍ[ℚ] hq20
        dsimp only
        rw [h2,smul_smul]; congr 1; field_simp
      rw [h3,Quaternion.self_mul_star,hγnorm,← Quaternion.coe_mul_eq_smul,
        Quaternion.coe_commutes]
    have hstar_ne:star γ ≠ 0:=by
      rw [← Quaternion.normSq_ne_zero,Quaternion.normSq_star,hγnorm]
      exact mul_ne_zero hA1Q (inv_ne_zero hA2Q)
    exact mul_right_cancel₀ hstar_ne (by simpa only [mul_assoc] using hγ_eq)
  obtain ⟨r,s,hγ_rs⟩:=centralizer_v0 hm0 hv₀ hcomm_v0
  have hR_to_L:∀ (q:ℕ × ℤ × ℕ) (hq:q∈reducedFormsSet D) (rep:IdealRep m v₀ q)
      (z:ℍ[ℚ]) (hzH:IsHurwitz z) (rz sz:ℚ) (hzf:z=(rz:ℍ[ℚ])+sz • v₀)
      (hzi:∃ h:ℍ[ℚ],IsHurwitz h∧z=h*rep.g),
      ∃ a b:ℤ,z=(a:ℍ[ℚ])*(q.1:ℍ[ℚ])+(b:ℍ[ℚ])*alphaOf m v₀ q:=by
    intro q hq rep z hzH rz sz hzf ⟨h,hhH,hzh⟩
    obtain ⟨a',b',hzb⟩:=hurwitz_inter_field h4 hv₀ hgcd hzH hzf
    let α:=alphaOf m v₀ q
    have hdisc:=hq.2.2.2.2.1
    rw [hD] at hdisc
    have hα_rel:∃ c:ℤ,
        (if m % 8=3 then ((1:ℍ[ℚ])+v₀)*(1/2:ℚ) else v₀)=α-(c:ℍ[ℚ]):=by
      by_cases hm3:m % 8=3
      · rw [if_pos hm3]; rw [if_pos hm3] at hdisc
        have hB:q.2.1 % 2=1:=by
          rcases Int.emod_two_eq_zero_or_one q.2.1 with h0 | h1
          · obtain ⟨k,hk⟩:=Int.dvd_of_emod_eq_zero h0; rw [hk] at hdisc; ring_nf at hdisc; omega
          · exact h1
        refine ⟨(q.2.1-1)/2,?_⟩
        simp only [α,alphaOf,hm3,if_true]
        refine q_ext ?_ ?_ ?_ ?_ <;> simp <;>
          push_cast <;> [linarith [show (q.2.1:ℚ)=2*((q.2.1-1)/2:ℤ)+1 by exact_mod_cast (by omega:q.2.1=2*((q.2.1-1)/2)+1)];
            ring; ring; ring]
      · rw [if_neg hm3]; refine ⟨q.2.1/2,?_⟩
        simp only [α,alphaOf,hm3,if_false,coe_int_q (q.2.1/2),add_sub_cancel_left]
    obtain ⟨c,hc⟩:=hα_rel
    have hc':z=(a':ℍ[ℚ])+(b':ℍ[ℚ])*(α-(c:ℍ[ℚ])):=by
      by_cases hm3:m % 8=3
      · simp only [hm3,if_true] at hzb hc; dsimp [v₀] at hc; rw [← hc]; exact hzb
      · simp only [hm3,if_false] at hzb hc; dsimp [v₀] at hc; rw [← hc]; exact hzb
    let k:ℤ:=a'-b'*c
    have hk_eq:(k:ℍ[ℚ])=z-(b':ℍ[ℚ])*α:=by
      rw [hc']; push_cast [k]; noncomm_ring
    have hlin:(h-(b':ℍ[ℚ])*rep.y)*rep.g=(k:ℍ[ℚ]):=by
      rw [sub_mul,← hzh,mul_assoc,← rep.divAlpha,← hk_eq]
    have hlin2:((h-(b':ℍ[ℚ])*rep.y)*rep.u)*(q.1:ℍ[ℚ]) +
        ((h-(b':ℍ[ℚ])*rep.y)*rep.v)*α=(k:ℍ[ℚ]):=by
      calc ((h-(b':ℍ[ℚ])*rep.y)*rep.u)*(q.1:ℍ[ℚ]) +
            ((h-(b':ℍ[ℚ])*rep.y)*rep.v)*α
          = (h-(b':ℍ[ℚ])*rep.y)*(rep.u*(q.1:ℍ[ℚ])+rep.v*α):=by noncomm_ring
        _ = (h-(b':ℍ[ℚ])*rep.y)*rep.g:=by rw [← rep.lin]
        _ = (k:ℍ[ℚ]):=hlin
    have hhbyH:IsHurwitz (h-(b':ℍ[ℚ])*rep.y) :=
      isHurwitz_sub hhH (isHurwitz_mul (isHurwitz_intCast b') rep.yH)
    have hkdvd:=ideal_inter_int h4 h7 hD hv₀ hgcd hq
      (isHurwitz_mul hhbyH rep.uH) (isHurwitz_mul hhbyH rep.vH) hlin2
    obtain ⟨a,ha⟩:=hkdvd
    refine ⟨a,b',?_⟩
    calc z=(k:ℍ[ℚ])+(b':ℍ[ℚ])*α:=by rw [hk_eq,sub_add_cancel]
      _ = (a:ℍ[ℚ])*(q.1:ℍ[ℚ])+(b':ℍ[ℚ])*α:=by
        rw [ha,Int.cast_mul,coe_intCast_comm a (q.1:ℍ[ℚ]),Int.cast_natCast]
  have hγ_field:∀ (z:ℍ[ℚ]) (rz sz:ℚ),z=(rz:ℍ[ℚ])+sz • v₀ →
      ∃ r' s':ℚ,z*γ=(r':ℍ[ℚ])+s' • v₀:=by
    intro z rz sz hz
    refine ⟨rz*r-sz*s*m,rz*s+sz*r,?_⟩
    rw [hz,hγ_rs]
    exact qfield_mul hv02 rz sz r s
  have hA2_field:(q₂.1:ℍ[ℚ])=((q₂.1:ℚ):ℍ[ℚ])+(0:ℚ) • v₀:=by simp
  have hα2_field:∃ r2 s2:ℚ,α₂=(r2:ℍ[ℚ])+s2 • v₀:=by
    by_cases hm3:m % 8=3
    · refine ⟨q₂.2.1/2,1/2,?_⟩; simp [α₂,alphaOf,hm3]
    · refine ⟨(q₂.2.1/2:ℤ),1,?_⟩; simp [α₂,alphaOf,hm3]
  obtain ⟨r2a,s2a,hA2g_f⟩:=hγ_field _ _ _ hA2_field
  obtain ⟨r2,s2,hα2_f⟩:=hα2_field
  obtain ⟨r2b,s2b,hα2g_f⟩:=hγ_field _ _ _ hα2_f
  have hA2g_id:∃ h:ℍ[ℚ],IsHurwitz h∧(q₂.1:ℍ[ℚ])*γ=h*r₁.g :=
    ⟨star r₂.g*w,isHurwitz_mul (isHurwitz_star r₂.gH) hwH,by
      calc (q₂.1:ℍ[ℚ])*γ=(star r₂.g*r₂.g)*γ:=by rw [r₂.divA]
        _ = star r₂.g*(r₂.g*γ):=by noncomm_ring
        _ = (star r₂.g*w)*r₁.g:=by rw [← hwg1]; noncomm_ring⟩
  have hα2g_id:∃ h:ℍ[ℚ],IsHurwitz h∧α₂*γ=h*r₁.g :=
    ⟨r₂.y*w,isHurwitz_mul r₂.yH hwH,by
      calc α₂*γ=(r₂.y*r₂.g)*γ:=by dsimp [α₂,v₀]; rw [r₂.divAlpha]
        _ = r₂.y*(r₂.g*γ):=by noncomm_ring
        _ = (r₂.y*w)*r₁.g:=by rw [← hwg1]; noncomm_ring⟩
  obtain ⟨p,q_1,hpq⟩:=hR_to_L q₁ hq₁ r₁ ((q₂.1:ℍ[ℚ])*γ)
    (by obtain ⟨h,hh,heq⟩:=hA2g_id; rw [heq]; exact isHurwitz_mul hh r₁.gH)
    r2a s2a hA2g_f hA2g_id
  obtain ⟨r_1,s_1,hrs⟩:=hR_to_L q₁ hq₁ r₁ (α₂*γ)
    (by obtain ⟨h,hh,heq⟩:=hα2g_id; rw [heq]; exact isHurwitz_mul hh r₁.gH)
    r2b s2b hα2g_f hα2g_id
  let γinv:ℍ[ℚ]:=((q₂.1:ℚ)*(q₁.1:ℚ)⁻¹) • star γ
  have hγ_norm:γ.normSq=(q₁.1:ℚ)*(q₂.1:ℚ)⁻¹:=by
    dsimp [γ]
    rw [Quaternion.normSq_smul,map_mul,map_mul,Quaternion.normSq_star,r₂.normG,hwn,r₁.normG,
      mul_one,inv_pow]
    field_simp
  have hγ_inv:γ*γinv=1:=by
    dsimp [γinv]
    rw [q_smul_eq,← mul_assoc,q_mul_qmk_comm γ,mul_assoc (qmk _ 0 0 0),
      Quaternion.self_mul_star,hγ_norm,← q_smul_eq,← Quaternion.coe_mul_eq_smul,
      ← Quaternion.coe_mul]
    have:(q₂.1:ℚ)*(q₁.1:ℚ)⁻¹ * ((q₁.1:ℚ)*(q₂.1:ℚ)⁻¹)=1:=by field_simp
    rw [this,Quaternion.coe_one]
  have hinv_γ:γinv*γ=1:=by
    dsimp [γinv]
    rw [← Quaternion.coe_mul_eq_smul,mul_assoc,Quaternion.star_mul_self,hγ_norm,← Quaternion.coe_mul]
    have:(q₂.1:ℚ)*(q₁.1:ℚ)⁻¹ * ((q₁.1:ℚ)*(q₂.1:ℚ)⁻¹)=1:=by field_simp
    rw [this,Quaternion.coe_one]
  have hwg2:star w*r₂.g=r₁.g*γinv:=by
    have hsw:star w*w=1:=by rw [Quaternion.star_mul_self,hwn]; rfl
    calc star w*r₂.g=star w*r₂.g*(γ*γinv):=by rw [hγ_inv,mul_one]
      _ = star w*(r₂.g*γ)*γinv:=by noncomm_ring
      _ = (star w*w)*r₁.g*γinv:=by rw [← hwg1]; noncomm_ring
      _ = r₁.g*γinv:=by rw [hsw,one_mul]
  have hγinv_rs:γinv=(((r*((q₂.1:ℚ)*(q₁.1:ℚ)⁻¹):ℚ)):ℍ[ℚ]) +
      ((-s)*((q₂.1:ℚ)*(q₁.1:ℚ)⁻¹)) • v₀:=by
    dsimp [γinv]
    rw [hγ_rs]
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [v₀] <;> ring
  have hγinv_field:∀ (z:ℍ[ℚ]) (rz sz:ℚ),z=(rz:ℍ[ℚ])+sz • v₀ →
      ∃ r' s':ℚ,z*γinv=(r':ℍ[ℚ])+s' • v₀:=by
    intro z rz sz hz
    let rr:=r*((q₂.1:ℚ)*(q₁.1:ℚ)⁻¹)
    let ss:=(-s)*((q₂.1:ℚ)*(q₁.1:ℚ)⁻¹)
    refine ⟨rz*rr-sz*ss*m,rz*ss+sz*rr,?_⟩
    rw [hz,hγinv_rs]
    exact qfield_mul hv02 rz sz rr ss
  have hA1_field:(q₁.1:ℍ[ℚ])=((q₁.1:ℚ):ℍ[ℚ])+(0:ℚ) • v₀:=by simp
  have hα1_field:∃ r1 s1:ℚ,α₁=(r1:ℍ[ℚ])+s1 • v₀:=by
    by_cases hm3:m % 8=3
    · refine ⟨q₁.2.1/2,1/2,?_⟩; simp [α₁,alphaOf,hm3]
    · refine ⟨(q₁.2.1/2:ℤ),1,?_⟩; simp [α₁,alphaOf,hm3]
  obtain ⟨r1a,s1a,hA1gi_f⟩:=hγinv_field _ _ _ hA1_field
  obtain ⟨r1,s1,hα1_f⟩:=hα1_field
  obtain ⟨r1b,s1b,hα1gi_f⟩:=hγinv_field _ _ _ hα1_f
  have hA1gi_id:∃ h:ℍ[ℚ],IsHurwitz h∧(q₁.1:ℍ[ℚ])*γinv=h*r₂.g :=
    ⟨star r₁.g*star w,isHurwitz_mul (isHurwitz_star r₁.gH) (isHurwitz_star hwH),by
      calc (q₁.1:ℍ[ℚ])*γinv=(star r₁.g*r₁.g)*γinv:=by rw [r₁.divA]
        _ = star r₁.g*(r₁.g*γinv):=by noncomm_ring
        _ = (star r₁.g*star w)*r₂.g:=by rw [← hwg2]; noncomm_ring⟩
  have hα1gi_id:∃ h:ℍ[ℚ],IsHurwitz h∧α₁*γinv=h*r₂.g :=
    ⟨r₁.y*star w,isHurwitz_mul r₁.yH (isHurwitz_star hwH),by
      calc α₁*γinv=(r₁.y*r₁.g)*γinv:=by dsimp [α₁,v₀]; rw [r₁.divAlpha]
        _ = r₁.y*(r₁.g*γinv):=by noncomm_ring
        _ = (r₁.y*star w)*r₂.g:=by rw [← hwg2]; noncomm_ring⟩
  obtain ⟨p',q',hpq'⟩:=hR_to_L q₂ hq₂ r₂ ((q₁.1:ℍ[ℚ])*γinv)
    (by obtain ⟨h,hh,heq⟩:=hA1gi_id; rw [heq]; exact isHurwitz_mul hh r₂.gH)
    r1a s1a hA1gi_f hA1gi_id
  obtain ⟨r',s',hrs'⟩:=hR_to_L q₂ hq₂ r₂ (α₁*γinv)
    (by obtain ⟨h,hh,heq⟩:=hα1gi_id; rw [heq]; exact isHurwitz_mul hh r₂.gH)
    r1b s1b hα1gi_f hα1gi_id
  have hli2:∀ c₁ c₂:ℚ,c₁ • (q₂.1:ℍ[ℚ])+c₂ • α₂=0 → c₁=0∧c₂=0:=by
    intro c₁ c₂ hlin
    have him:c₂*(if m % 8=3 then (1/2:ℚ) else 1)*v₀=0:=by
      have h0:c₁ • (q₂.1:ℍ[ℚ])+c₂ • α₂ =
          ((c₁*q₂.1+c₂*(if m % 8=3 then (q₂.2.1:ℚ)/2 else ((q₂.2.1/2:ℤ):ℚ)):ℚ):ℍ[ℚ]) +
          (c₂*(if m % 8=3 then (1/2:ℚ) else 1)) • v₀:=by
        refine q_ext ?_ ?_ ?_ ?_ <;> [by_cases hm3:m % 8=3; by_cases hm3:m % 8=3; by_cases hm3:m % 8=3; by_cases hm3:m % 8=3] <;>
          simp [α₂,alphaOf,hm3,v₀] <;> ring
      rw [hlin] at h0
      have hv0_re:v₀.re=0:=rfl
      have hre:c₁*q₂.1+c₂*(if m % 8=3 then (q₂.2.1:ℚ)/2 else ((q₂.2.1/2:ℤ):ℚ))=0:=by
        have:=congrArg (fun t:ℍ[ℚ] => t.re) h0
        rw [q_re_add,q_re_coe,q_re_smul,hv0_re,mul_zero,add_zero] at this
        exact this.symm
      have himI:=congrArg (fun t:ℍ[ℚ] => t.imI) h0
      have himJ:=congrArg (fun t:ℍ[ℚ] => t.imJ) h0
      have himK:=congrArg (fun t:ℍ[ℚ] => t.imK) h0
      simp only [q_imI_add,q_imJ_add,q_imK_add,Quaternion.imI_smul,
        Quaternion.imJ_smul,Quaternion.imK_smul] at himI himJ himK
      refine q_ext (by simp [v₀]) ?_ ?_ ?_
      · simpa [v₀] using himI.symm
      · simpa [v₀] using himJ.symm
      · simpa [v₀] using himK.symm
    have hv0_ne:v₀ ≠ 0:=by
      intro hv00
      have:v₀.normSq=0:=by rw [hv00,map_zero]
      have hv0n:v₀.normSq=m:=by rw [Quaternion.normSq_def']; simp [v₀]; exact_mod_cast hv₀
      rw [hv0n] at this; exact hm0.ne' (by exact_mod_cast this)
    have hcoeff0:c₂*(if m % 8=3 then (1/2:ℚ) else 1)=0:=by
      rcases mul_eq_zero.mp him with hc | hv
      · have hcre:=congrArg (fun t:ℍ[ℚ] => t.re) hc
        by_cases hm3:m % 8=3
        · simp [hm3] at hcre ⊢; exact hcre
        · simp [hm3] at hcre ⊢; exact hcre
      · exact (hv0_ne hv).elim
    have hc2:c₂=0:=by
      by_cases hm3:m % 8=3
      · simp [hm3] at hcoeff0; exact hcoeff0
      · simp [hm3] at hcoeff0; exact hcoeff0
    rw [hc2,zero_smul,add_zero] at hlin
    have hre:=congrArg (fun t:ℍ[ℚ] => t.re) hlin
    simp at hre
    exact ⟨hre.resolve_right (by exact_mod_cast hA2Q),hc2⟩
  have hcomp1:((q₂.1:ℍ[ℚ]))=(p*p'+q_1*r':ℤ) • (q₂.1:ℍ[ℚ]) +
      (p*q'+q_1*s':ℤ) • α₂:=by
    calc (q₂.1:ℍ[ℚ])=((q₂.1:ℍ[ℚ])*γ)*γinv:=by rw [mul_assoc,hγ_inv,mul_one]
      _ = ((p:ℍ[ℚ])*(q₁.1:ℍ[ℚ])+(q_1:ℍ[ℚ])*α₁)*γinv:=by rw [hpq]
      _ = (p:ℍ[ℚ])*((q₁.1:ℍ[ℚ])*γinv)+(q_1:ℍ[ℚ])*(α₁*γinv):=by noncomm_ring
      _ = (p:ℍ[ℚ])*((p':ℍ[ℚ])*(q₂.1:ℍ[ℚ])+(q':ℍ[ℚ])*α₂) +
          (q_1:ℍ[ℚ])*((r':ℍ[ℚ])*(q₂.1:ℍ[ℚ])+(s':ℍ[ℚ])*α₂):=by rw [hpq',hrs']
      _ = _:=by
        rw [← q_int_smul (p*p'+q_1*r'),← q_int_smul (p*q'+q_1*s'),
          ← Quaternion.coe_mul_eq_smul,← Quaternion.coe_mul_eq_smul]
        push_cast; noncomm_ring
  have hcomp2:α₂=(r_1*p'+s_1*r':ℤ) • (q₂.1:ℍ[ℚ]) +
      (r_1*q'+s_1*s':ℤ) • α₂:=by
    calc α₂ = (α₂*γ)*γinv:=by rw [mul_assoc,hγ_inv,mul_one]
      _ = ((r_1:ℍ[ℚ])*(q₁.1:ℍ[ℚ])+(s_1:ℍ[ℚ])*α₁)*γinv:=by rw [hrs]
      _ = (r_1:ℍ[ℚ])*((q₁.1:ℍ[ℚ])*γinv)+(s_1:ℍ[ℚ])*(α₁*γinv):=by noncomm_ring
      _ = (r_1:ℍ[ℚ])*((p':ℍ[ℚ])*(q₂.1:ℍ[ℚ])+(q':ℍ[ℚ])*α₂) +
          (s_1:ℍ[ℚ])*((r':ℍ[ℚ])*(q₂.1:ℍ[ℚ])+(s':ℍ[ℚ])*α₂):=by rw [hpq',hrs']
      _ = _:=by
        rw [← q_int_smul (r_1*p'+s_1*r'),← q_int_smul (r_1*q'+s_1*s'),
          ← Quaternion.coe_mul_eq_smul,← Quaternion.coe_mul_eq_smul]
        push_cast; noncomm_ring
  have heq1:=hli2 (1-(p*p'+q_1*r':ℤ)) (-(p*q'+q_1*s':ℤ)) (by
    rw [← Int.cast_one,← Int.cast_sub,← Int.cast_neg,q_int_smul,q_int_smul]
    calc ((1 : ℤ)-(p*p'+q_1*r':ℤ)) • (q₂.1:ℍ[ℚ])+(-(p*q'+q_1*s':ℤ)) • α₂
        = (q₂.1:ℍ[ℚ])-((p*p'+q_1*r':ℤ) • (q₂.1:ℍ[ℚ])+(p*q'+q_1*s':ℤ) • α₂):=by
          rw [← q_int_smul,← q_int_smul,← q_int_smul,← q_int_smul,
            ← Quaternion.coe_mul_eq_smul,← Quaternion.coe_mul_eq_smul,
            ← Quaternion.coe_mul_eq_smul,← Quaternion.coe_mul_eq_smul]
          push_cast; noncomm_ring
      _ = 0:=by rw [← hcomp1,sub_self])
  have heq2:=hli2 (-(r_1*p'+s_1*r':ℤ)) (1-(r_1*q'+s_1*s':ℤ)) (by
    rw [← Int.cast_one,← Int.cast_sub,← Int.cast_neg,q_int_smul,q_int_smul]
    calc (-(r_1*p'+s_1*r':ℤ)) • (q₂.1:ℍ[ℚ])+((1:ℤ)-(r_1*q'+s_1*s':ℤ)) • α₂
        = α₂-((r_1*p'+s_1*r':ℤ) • (q₂.1:ℍ[ℚ])+(r_1*q'+s_1*s':ℤ) • α₂):=by
          rw [← q_int_smul,← q_int_smul,← q_int_smul,← q_int_smul,
            ← Quaternion.coe_mul_eq_smul,← Quaternion.coe_mul_eq_smul,
            ← Quaternion.coe_mul_eq_smul,← Quaternion.coe_mul_eq_smul]
          push_cast; noncomm_ring
      _ = 0:=by rw [← hcomp2,sub_self])
  have hm11:p*p'+q_1*r'=1:=by
    have:(1-(p*p'+q_1*r':ℤ):ℚ)=0:=heq1.1
    exact_mod_cast sub_eq_zero.mp this |>.symm
  have hm12:p*q'+q_1*s'=0:=by
    have:(-(p*q'+q_1*s':ℤ):ℚ)=0:=heq1.2
    exact_mod_cast neg_eq_zero.mp this
  have hm21:r_1*p'+s_1*r'=0:=by
    have:(-(r_1*p'+s_1*r':ℤ):ℚ)=0:=heq2.1
    exact_mod_cast neg_eq_zero.mp this
  have hm22:r_1*q'+s_1*s'=1:=by
    have:(1-(r_1*q'+s_1*s':ℤ):ℚ)=0:=heq2.2
    exact_mod_cast sub_eq_zero.mp this |>.symm
  have hdet_prod:(p*s_1-q_1*r_1)*(p'*s'-q'*r')=1:=by
    calc (p*s_1-q_1*r_1)*(p'*s'-q'*r')
        = (p*p'+q_1*r')*(r_1*q'+s_1*s')-(p*q'+q_1*s')*(r_1*p'+s_1*r'):=by ring
      _ = 1*1-0*0:=by rw [hm11,hm22,hm12,hm21]
      _ = 1:=by ring
  have hdet_pm:p*s_1-q_1*r_1=1∨p*s_1-q_1*r_1 = -1:=by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet_prod with ⟨h,_⟩ | ⟨h,_⟩ <;> [exact Or.inl h; exact Or.inr h]
  have hdet1:p*s_1-q_1*r_1=1:=by
    rcases hdet_pm with h | h
    · exact h
    · exfalso
      let f:ℚ:=if m % 8=3 then 1/2 else 1
      have hf_pos:0 < f:=by dsimp [f]; split_ifs <;> norm_num
      have hα_form:∀ (q:ℕ × ℤ × ℕ),∃ bq:ℚ,alphaOf m v₀ q=(bq:ℍ[ℚ])+f • v₀:=by
        intro q; by_cases hm3:m % 8=3
        · exact ⟨q.2.1/2,by simp [alphaOf,f,hm3]⟩
        · exact ⟨(q.2.1/2:ℤ),by simp [alphaOf,f,hm3]⟩
      obtain ⟨b₁,hb₁⟩:=hα_form q₁
      obtain ⟨b₂,hb₂⟩:=hα_form q₂
      have hrel1:((q₂.1:ℍ[ℚ])*γ) =
          (((p:ℚ)*q₁.1+q_1*b₁:ℚ):ℍ[ℚ])+(q_1*f) • v₀:=by
        rw [hpq,hb₁]; exact qfield_add_mul_int p q_1 q₁.1 b₁ f v₀
      have hrel2:α₂*γ =
          (((r_1:ℚ)*q₁.1+s_1*b₁:ℚ):ℍ[ℚ])+(s_1*f) • v₀:=by
        rw [hrs,hb₁]; exact qfield_add_mul_int r_1 s_1 q₁.1 b₁ f v₀
      have hlhs1:((q₂.1:ℍ[ℚ])*γ)=((q₂.1*r:ℚ):ℍ[ℚ])+(q₂.1*s) • v₀:=by
        rw [hγ_rs]; simpa using qfield_add_mul_int 0 q₂.1 q₁.1 r s v₀
      have hlhs2:α₂*γ=((b₂*r-f*s*m:ℚ):ℍ[ℚ])+(b₂*s+f*r) • v₀:=by
        dsimp [α₂]; rw [hb₂,hγ_rs]; exact qfield_mul hv02 b₂ f r s
      have eq1:=hlhs1.symm.trans hrel1
      have eq2:=hlhs2.symm.trans hrel2
      have hv0_ne:x₀ ≠ 0∨y₀ ≠ 0∨z₀ ≠ 0:=by
        by_contra! hh; rcases hh with ⟨rfl,rfl,rfl⟩; simp at hv₀; omega
      have hmatch:∀ (a₁ b₁' a₂ b₂':ℚ),
          ((a₁:ℍ[ℚ])+b₁' • v₀)=((a₂:ℍ[ℚ])+b₂' • v₀) → a₁=a₂∧b₁'=b₂':=by
        intro a₁ b₁' a₂ b₂' hq
        have hr0:a₁=a₂:=by simpa [v₀] using congrArg (fun t:ℍ[ℚ] => t.re) hq
        refine ⟨hr0,?_⟩
        rcases hv0_ne with hx | hy | hz
        · have hi:=congrArg (fun t:ℍ[ℚ] => t.imI) hq; simp [v₀] at hi
          exact hi.resolve_right (by exact_mod_cast hx)
        · have hj:=congrArg (fun t:ℍ[ℚ] => t.imJ) hq; simp [v₀] at hj
          exact hj.resolve_right (by exact_mod_cast hy)
        · have hk:=congrArg (fun t:ℍ[ℚ] => t.imK) hq; simp [v₀] at hk
          exact hk.resolve_right (by exact_mod_cast hz)
      obtain ⟨ha1,hb1'⟩:=hmatch _ _ _ _ eq1
      obtain ⟨ha2,hb2'⟩:=hmatch _ _ _ _ eq2
      have hdet_eq:(q₂.1:ℚ)*f*(r^2+m*s^2) =
          (q₁.1:ℚ)*f*((p:ℚ)*s_1-q_1*r_1):=by
        calc (q₂.1:ℚ)*f*(r^2+m*s^2)
            = (q₂.1*r)*(b₂*s+f*r)-(b₂*r-f*s*m)*(q₂.1*s):=by ring
          _ = ((p:ℚ)*q₁.1+q_1*b₁)*(s_1*f) -
              ((r_1:ℚ)*q₁.1+s_1*b₁)*(q_1*f):=by rw [ha1,hb1',ha2,hb2']
          _ = (q₁.1:ℚ)*f*((p:ℚ)*s_1-q_1*r_1):=by ring
      have hposL:0 < (q₂.1:ℚ)*f*(r^2+m*s^2):=by
        have hrs_pos:0 < r^2+m*s^2:=by
          have hn:γ.normSq=r^2+m*s^2:=by
            rw [hγ_rs,Quaternion.normSq_def']; simp
            have hmQ:(x₀:ℚ)^2+y₀^2+z₀^2=m:=by exact_mod_cast hv₀
            linear_combination s^2*hmQ
          rw [← hn,hγ_norm]
          exact mul_pos (by exact_mod_cast hA1) (inv_pos.mpr (by exact_mod_cast hA2))
        positivity
      have hnegR:(q₁.1:ℚ)*f*((p:ℚ)*s_1-q_1*r_1) < 0:=by
        have:((p:ℚ)*s_1-q_1*r_1) = -1:=by exact_mod_cast h
        rw [this]
        have:0 < (q₁.1:ℚ)*f:=mul_pos (by exact_mod_cast hA1) hf_pos
        linarith
      linarith
  have hL_norm : ∀ (q:ℕ × ℤ × ℕ) (hq:q∈reducedFormsSet D) (a b:ℤ),
      ((a:ℍ[ℚ])*(q.1:ℍ[ℚ])+(b:ℍ[ℚ])*alphaOf m v₀ q).normSq =
      (q.1:ℚ)*(((q.1:ℤ)*a^2+q.2.1*a*b+(q.2.2:ℤ)*b^2:ℤ):ℚ):=by
    intro q hq a b
    obtain ⟨hαn,_,hαt⟩:=alphaOf_norm_and_sq hv₀ hD hq
    rw [Quaternion.normSq_add,map_mul,map_mul,intCast_q_normSq,intCast_q_normSq,natCast_q_normSq,hαn]
    have hcross : (((a:ℍ[ℚ])*(q.1:ℍ[ℚ]))*star ((b:ℍ[ℚ])*alphaOf m v₀ q)).re =
        (a:ℚ)*(q.1:ℚ)*(b:ℚ)*((q.2.1:ℚ)/2):=by
      have hprod_re:(((a:ℍ[ℚ])*(q.1:ℍ[ℚ]))*star ((b:ℍ[ℚ])*alphaOf m v₀ q)).re =
          (((a:ℍ[ℚ])*(q.1:ℍ[ℚ])*(b:ℍ[ℚ]))*star (alphaOf m v₀ q)).re:=by
        rw [star_mul,star_intCast_q,mul_intCast_comm (star (alphaOf m v₀ q)) b]
        congr 1
        noncomm_ring
      rw [hprod_re]
      have hre:(star (alphaOf m v₀ q)).re=(q.2.1:ℚ)/2:=by
        by_cases hm3:m % 8=3
        · simp [alphaOf,hm3,v₀]
        · have hdisc:=hq.2.2.2.2.1; rw [hD,if_neg hm3] at hdisc
          have hBe:(2:ℤ)∣q.2.1:=by
            rcases Int.emod_two_eq_zero_or_one q.2.1 with h | h
            · exact Int.dvd_of_emod_eq_zero h
            · obtain ⟨t,ht⟩:=show ∃ t,q.2.1=2*t+1 from ⟨(q.2.1-1)/2,by omega⟩
              have:4*((q.1:ℤ)*q.2.2-t*(t+1)-m)=1:=by
                rw [ht] at hdisc; push_cast at hdisc; linear_combination hdisc
              omega
          obtain ⟨kb,hkb⟩:=hBe
          simp [alphaOf,hm3,v₀,hkb]
      have ha1:((a:ℍ[ℚ])*(q.1:ℍ[ℚ])*(b:ℍ[ℚ])*star (alphaOf m v₀ q)).re =
          ((a:ℚ)*(q.1:ℚ)*(b:ℚ))*(star (alphaOf m v₀ q)).re:=by
        have hq:((a:ℍ[ℚ])*(q.1:ℍ[ℚ])*(b:ℍ[ℚ]))=qmk ((a:ℚ)*q.1*b) 0 0 0 :=
          QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp)
        rw [hq]; simp
      rw [ha1,hre]
    rw [hcross]; push_cast; ring
  refine sl2_reduced_unique hq₁ hq₂ p q_1 r_1 s_1 hdet1 (fun u v => ?_)
  have hLHS:((u:ℍ[ℚ])*(q₂.1:ℍ[ℚ])+(v:ℍ[ℚ])*α₂)*γ =
      ((p*u+r_1*v:ℤ):ℍ[ℚ])*(q₁.1:ℍ[ℚ]) +
      ((q_1*u+s_1*v:ℤ):ℍ[ℚ])*α₁:=by
    calc ((u:ℍ[ℚ])*(q₂.1:ℍ[ℚ])+(v:ℍ[ℚ])*α₂)*γ
        = (u:ℍ[ℚ])*((q₂.1:ℍ[ℚ])*γ)+(v:ℍ[ℚ])*(α₂*γ):=by noncomm_ring
      _ = (u:ℍ[ℚ])*((p:ℍ[ℚ])*(q₁.1:ℍ[ℚ])+(q_1:ℍ[ℚ])*α₁) +
          (v:ℍ[ℚ])*((r_1:ℍ[ℚ])*(q₁.1:ℍ[ℚ])+(s_1:ℍ[ℚ])*α₁):=by rw [hpq,hrs]
      _ = _:=by
        push_cast
        simp only [mul_add,← mul_assoc]
        have hc1:(u:ℍ[ℚ])*(p:ℍ[ℚ])=(p:ℍ[ℚ])*(u:ℍ[ℚ]):=coe_intCast_comm u p
        have hc2:(u:ℍ[ℚ])*(q_1:ℍ[ℚ])=(q_1:ℍ[ℚ])*(u:ℍ[ℚ]):=coe_intCast_comm u q_1
        have hc3:(v:ℍ[ℚ])*(r_1:ℍ[ℚ])=(r_1:ℍ[ℚ])*(v:ℍ[ℚ]):=coe_intCast_comm v r_1
        have hc4:(v:ℍ[ℚ])*(s_1:ℍ[ℚ])=(s_1:ℍ[ℚ])*(v:ℍ[ℚ]):=coe_intCast_comm v s_1
        rw [hc1,hc2,hc3,hc4]
        noncomm_ring
  have hnorms:(((u:ℍ[ℚ])*(q₂.1:ℍ[ℚ])+(v:ℍ[ℚ])*α₂)*γ).normSq =
      ((u:ℍ[ℚ])*(q₂.1:ℍ[ℚ])+(v:ℍ[ℚ])*α₂).normSq*((q₁.1:ℚ)*(q₂.1:ℚ)⁻¹):=by
    rw [map_mul,hγ_norm]
  rw [hLHS,hL_norm q₁ hq₁,hL_norm q₂ hq₂] at hnorms
  have hQ : (((q₂.1:ℤ)*u^2+q₂.2.1*u*v+(q₂.2.2:ℤ)*v^2:ℤ):ℚ) =
      (((q₁.1:ℤ)*(p*u+r_1*v)^2+q₁.2.1*(p*u+r_1*v)*(q_1*u+s_1*v) +
        (q₁.2.2:ℤ)*(q_1*u+s_1*v)^2:ℤ):ℚ):=by
    apply mul_left_cancel₀ hA1Q
    calc (q₁.1:ℚ)*(((q₂.1:ℤ)*u^2+q₂.2.1*u*v+(q₂.2.2:ℤ)*v^2:ℤ):ℚ)
        = (q₂.1:ℚ)*(((q₂.1:ℤ)*u^2+q₂.2.1*u*v+(q₂.2.2:ℤ)*v^2:ℤ):ℚ) *
          ((q₁.1:ℚ)*(q₂.1:ℚ)⁻¹):=by field_simp
      _ = _:=hnorms.symm
  exact_mod_cast hQ
private noncomputable def rfFinset (D:ℕ):Finset (ℕ × ℤ × ℕ) :=
  (Finset.Icc 1 D ×ˢ Finset.Icc (-(D:ℤ)) D ×ˢ Finset.Icc 1 D).filter fun q =>
    q.1 ≤ q.2.2∧q.2.1.natAbs ≤ q.1 ∧
    ((q.2.1.natAbs=q.1∨q.1=q.2.2) → 0 ≤ q.2.1) ∧
    (4:ℤ)*(q.1:ℤ)*(q.2.2:ℤ)-q.2.1^2=(D:ℤ) ∧
    Nat.gcd q.1 (Nat.gcd q.2.1.natAbs q.2.2)=1
private lemma rfFinset_coe (D:ℕ) :
    (rfFinset D:Set (ℕ × ℤ × ℕ))=reducedFormsSet D:=by
  ext ⟨A,B,C⟩
  simp only [Finset.mem_coe,rfFinset,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,
    reducedFormsSet,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_,hAC,hB,hbd,hdisc,hgcd⟩
    exact ⟨by omega,hAC,hB,hbd,hdisc,hgcd⟩
  · rintro ⟨hA,hAC,hB,hbd,hdisc,hgcd⟩
    have h4:(4:ℤ)*(A:ℤ)*(C:ℤ)=(D:ℤ)+B^2:=by linarith
    have hB2:B^2 ≤ (A:ℤ)^2:=by
      have:(B.natAbs:ℤ)^2 ≤ (A:ℤ)^2:=by exact_mod_cast Nat.pow_le_pow_left hB 2
      simpa [Int.natCast_natAbs,sq_abs] using this
    have hA2:(A:ℤ)^2 ≤ (A:ℤ)*(C:ℤ):=by
      have:(A:ℤ) ≤ C:=by exact_mod_cast hAC
      nlinarith
    have hAC_D:3*(A:ℤ)*(C:ℤ) ≤ D:=by linarith
    have hA_le_D:A ≤ D:=by
      have:(A:ℤ) ≤ 3*(A:ℤ)*(C:ℤ):=by
        have hC1:(1:ℤ) ≤ C:=by exact_mod_cast (by omega:1 ≤ C)
        nlinarith
      exact_mod_cast le_trans this hAC_D
    have hC_le_D:C ≤ D:=by
      have:(C:ℤ) ≤ 3*(A:ℤ)*(C:ℤ):=by
        have hA1:(1:ℤ) ≤ A:=by exact_mod_cast hA
        nlinarith
      exact_mod_cast le_trans this hAC_D
    have hB_abs:-(D:ℤ) ≤ B∧B ≤ D:=abs_le.mp (by
      have:(B.natAbs:ℤ) ≤ D:=by exact_mod_cast le_trans hB hA_le_D
      simpa [Int.natCast_natAbs] using this)
    exact ⟨⟨⟨hA,hA_le_D⟩,hB_abs,⟨by omega,hC_le_D⟩⟩,hAC,hB,hbd,hdisc,hgcd⟩
private noncomputable def srFinset (m:ℕ):Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc (-(m:ℤ)) m ×ˢ Finset.Icc (-(m:ℤ)) m ×ˢ Finset.Icc (-(m:ℤ)) m).filter fun t =>
    t.1^2+t.2.1^2+t.2.2^2=(m:ℤ) ∧
    Nat.gcd t.1.natAbs (Nat.gcd t.2.1.natAbs t.2.2.natAbs)=1
private lemma srFinset_coe (m:ℕ) :
    (srFinset m:Set (ℤ × ℤ × ℤ))=signedRepsSet m:=by
  ext ⟨x,y,z⟩
  simp only [Finset.mem_coe,srFinset,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,
    signedRepsSet,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_,h1,h2⟩; exact ⟨h1,h2⟩
  · rintro ⟨h1,h2⟩
    have hx:-(m:ℤ) ≤ x∧x ≤ m:=abs_le.mp (by
      have:x^2 ≤ (m:ℤ):=by nlinarith [sq_nonneg y,sq_nonneg z]
      have hsq:|x| ≤ m:=by
        by_contra! h
        have h1':(m:ℤ)+1 ≤ |x|:=by
          have:|x| = (x.natAbs:ℤ):=(Int.natCast_natAbs x).symm
          omega
        nlinarith [sq_abs x]
      exact hsq)
    have hy:-(m:ℤ) ≤ y∧y ≤ m:=abs_le.mp (by
      have:y^2 ≤ (m:ℤ):=by nlinarith [sq_nonneg x,sq_nonneg z]
      by_contra! h
      have h1':(m:ℤ)+1 ≤ |y|:=by
        have:|y| = (y.natAbs:ℤ):=(Int.natCast_natAbs y).symm
        omega
      nlinarith [sq_abs y])
    have hz:-(m:ℤ) ≤ z∧z ≤ m:=abs_le.mp (by
      have:z^2 ≤ (m:ℤ):=by nlinarith [sq_nonneg x,sq_nonneg y]
      by_contra! h
      have h1':(m:ℤ)+1 ≤ |z|:=by
        have:|z| = (z.natAbs:ℤ):=(Int.natCast_natAbs z).symm
        omega
      nlinarith [sq_abs z])
    exact ⟨⟨hx,hy,hz⟩,h1,h2⟩
private lemma conj_u12_signedReps {m:ℕ} (i:Fin 12) {x y z:ℤ}
    (h:(x,y,z)∈signedRepsSet m) :
    ∃ x' y' z':ℤ,u12Q i*qmk 0 x y z*star (u12Q i)=qmk 0 x' y' z' ∧
      (x',y',z')∈signedRepsSet m:=by
  have hwH:=u12Q_isHurwitz i
  have hwn:=u12Q_normSq i
  let v':=u12Q i*qmk 0 x y z*star (u12Q i)
  have hv'H:IsHurwitz v':=isHurwitz_mul (isHurwitz_mul hwH (isHurwitz_of_int_coords 0 x y z))
    (isHurwitz_star hwH)
  have hv're:v'.re=0:=by
    have hv0_star:star (qmk 0 x y z) = -(qmk 0 x y z):=Quaternion.star_eq_neg.mpr rfl
    have hst:star v' = -v':=by
      dsimp [v']; simp only [star_mul,star_star,hv0_star]; noncomm_ring
    exact Quaternion.star_eq_neg.mp hst
  rcases hv'H with ⟨a,b,c,d,hv'eq⟩
  have ha0:(a:ℚ)+(d:ℚ)/2=0:=by
    have:=congrArg (fun t:ℍ[ℚ] => t.re) hv'eq; rw [hv're] at this; exact this.symm
  have hd_even:2∣d:=by
    have:2*a+d=0:=by exact_mod_cast show (2*a+d:ℚ)=0 by linarith
    exact ⟨-a,by omega⟩
  obtain ⟨kd,rfl⟩:=hd_even
  refine ⟨b+kd,c+kd,kd,?_,?_⟩
  · refine q_ext hv're ?_ ?_ ?_ <;> change _ = _ <;> [rw [show (u12Q i*qmk 0 x y z*star (u12Q i)).imI=v'.imI from rfl,hv'eq];
      rw [show (u12Q i*qmk 0 x y z*star (u12Q i)).imJ=v'.imJ from rfl,hv'eq];
      rw [show (u12Q i*qmk 0 x y z*star (u12Q i)).imK=v'.imK from rfl,hv'eq]] <;> push_cast <;> ring
  · have hv'n:v'.normSq=m:=by
      dsimp [v']; rw [map_mul,map_mul,Quaternion.normSq_star,hwn,one_mul,mul_one,
        Quaternion.normSq_def']
      simp; exact_mod_cast h.1
    have hv'eq':v'=qmk 0 (b+kd) (c+kd) kd :=
      q_ext hv're (by rw [hv'eq]; push_cast; ring) (by rw [hv'eq]; push_cast; ring)
        (by rw [hv'eq]; push_cast; ring)
    refine ⟨?_,?_⟩
    · rw [hv'eq',Quaternion.normSq_def'] at hv'n; simp at hv'n; exact_mod_cast hv'n
    ·
      by_contra hgne
      obtain ⟨p,hp,hpd⟩:=Nat.exists_prime_and_dvd hgne
      have hpx:(p:ℤ)∣b+kd:=Int.natCast_dvd.mpr (hpd.trans (Nat.gcd_dvd_left _ _))
      have hpy:(p:ℤ)∣c+kd:=Int.natCast_dvd.mpr (hpd.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)))
      have hpz:(p:ℤ)∣kd:=Int.natCast_dvd.mpr (hpd.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)))
      obtain ⟨ax,hax⟩:=hpx; obtain ⟨ay,hay⟩:=hpy; obtain ⟨az,haz⟩:=hpz
      have hback:qmk 0 x y z=(p:ℍ[ℚ])*(star (u12Q i)*qmk 0 ax ay az*u12Q i):=by
        have hwi:star (u12Q i)*u12Q i=1:=by rw [Quaternion.star_mul_self,hwn]; rfl
        calc qmk 0 x y z=(star (u12Q i)*u12Q i)*qmk 0 x y z*(star (u12Q i)*u12Q i):=by
              rw [hwi]; noncomm_ring
          _ = star (u12Q i)*v'*u12Q i:=by dsimp [v']; noncomm_ring
          _ = star (u12Q i)*((p:ℍ[ℚ])*qmk 0 ax ay az)*u12Q i:=by
            have hx':(b:ℚ)+(kd:ℚ)=(p:ℚ)*ax:=by exact_mod_cast hax
            have hy':(c:ℚ)+(kd:ℚ)=(p:ℚ)*ay:=by exact_mod_cast hay
            have hz':(kd:ℚ)=(p:ℚ)*az:=by exact_mod_cast haz
            rw [hv'eq']; congr 2
            refine q_ext ?_ ?_ ?_ ?_ <;> simp <;> [exact hx'; exact hy'; exact hz']
          _ = _:=by
            rw [← mul_assoc (star (u12Q i)) (p:ℍ[ℚ]),mul_natCast_comm (star (u12Q i)) p]; noncomm_ring
      have hbackH:IsHurwitz (star (u12Q i)*qmk 0 ax ay az*u12Q i) :=
        isHurwitz_mul (isHurwitz_mul (isHurwitz_star hwH) (isHurwitz_of_int_coords 0 ax ay az)) hwH
      rcases hbackH with ⟨ux,uy,uz,uw,hueq⟩
      have h1:=congrArg (fun t:ℍ[ℚ] => t.imI) hback
      have h2:=congrArg (fun t:ℍ[ℚ] => t.imJ) hback
      have h3:=congrArg (fun t:ℍ[ℚ] => t.imK) hback
      have h0:=congrArg (fun t:ℍ[ℚ] => t.re) hback
      rw [hueq] at h0 h1 h2 h3
      simp only [q_re_mul,q_imI_mul,q_imJ_mul,q_imK_mul,Quaternion.re_natCast,
        Quaternion.imI_natCast,Quaternion.imJ_natCast,Quaternion.imK_natCast,
        zero_mul,add_zero,sub_zero] at h0 h1 h2 h3
      have huw:2*ux+uw=0:=by
        have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.ne_zero
        have:(p:ℚ)*((ux:ℚ)+(uw:ℚ)/2)=0:=by linarith
        have:(ux:ℚ)+(uw:ℚ)/2=0:=(mul_eq_zero.mp this).resolve_left hp0
        exact_mod_cast show (2*ux+uw:ℚ)=0 by linarith
      have huw2:2∣uw:=⟨-ux,by omega⟩
      obtain ⟨kuw,rfl⟩:=huw2
      push_cast at h1 h2 h3
      have hdx:(p:ℤ)∣x:=⟨uy+kuw,by exact_mod_cast (by linarith:(x:ℚ)=(p:ℚ)*((uy:ℚ)+kuw))⟩
      have hdy:(p:ℤ)∣y:=⟨uz+kuw,by exact_mod_cast (by linarith:(y:ℚ)=(p:ℚ)*((uz:ℚ)+kuw))⟩
      have hdz:(p:ℤ)∣z:=⟨kuw,by exact_mod_cast (by linarith:(z:ℚ)=(p:ℚ)*(kuw:ℚ))⟩
      have hpg:=Nat.dvd_gcd (Int.natCast_dvd.mp hdx)
        (Nat.dvd_gcd (Int.natCast_dvd.mp hdy) (Int.natCast_dvd.mp hdz))
      rw [h.2] at hpg
      exact hp.ne_one (Nat.dvd_one.mp hpg)
theorem gauss_lower_bound :
    ∀ m : ℕ,3 < m → ¬ 4∣m → m % 8 ≠ 7 →
      (if m % 8=3 then 24 else 12) *
        (reducedFormsSet (if m % 8=3 then m else 4*m)).ncard ≤ (signedRepsSet m).ncard:=by
  classical
  intro m hm h4 h7
  set D:ℕ:=if m % 8=3 then m else 4*m
  rw [← rfFinset_coe D,← srFinset_coe m,Set.ncard_coe_finset,Set.ncard_coe_finset]
  obtain ⟨x₀,y₀,z₀,hv₀,hgcd⟩:=primitive_three_squares hm h4 h7
  let v₀:ℍ[ℚ]:=qmk 0 x₀ y₀ z₀
  have hrep:∀ q:ℕ × ℤ × ℕ,q∈rfFinset D → ∃ r:IdealRep m v₀ q,True:=fun q hq =>
    build_idealRep (by omega) h4 h7 rfl hv₀ hgcd (by rw [← rfFinset_coe D]; exact Finset.mem_coe.mpr hq)
  choose rep _ using fun q (hq:q∈rfFinset D) => hrep q hq
  let rotVec (v:ℤ × ℤ × ℤ) (i:Fin 12):ℤ × ℤ × ℤ :=
    let res:=u12Q i*qmk 0 v.1 v.2.1 v.2.2*star (u12Q i)
    (⌊res.imI⌋,⌊res.imJ⌋,⌊res.imK⌋)
  have hrotVec_spec:∀ (v:ℤ × ℤ × ℤ) (hv:v∈signedRepsSet m) (i:Fin 12),
      u12Q i*qmk 0 v.1 v.2.1 v.2.2*star (u12Q i) =
        qmk 0 (rotVec v i).1 (rotVec v i).2.1 (rotVec v i).2.2 ∧
      rotVec v i∈signedRepsSet m:=by
    intro v hv i
    obtain ⟨x',y',z',heq,hmem⟩:=conj_u12_signedReps i hv
    have hi1:(u12Q i*qmk 0 v.1 v.2.1 v.2.2*star (u12Q i)).imI=x':=by rw [heq]
    have hi2:(u12Q i*qmk 0 v.1 v.2.1 v.2.2*star (u12Q i)).imJ=y':=by rw [heq]
    have hi3:(u12Q i*qmk 0 v.1 v.2.1 v.2.2*star (u12Q i)).imK=z':=by rw [heq]
    have hrv:rotVec v i=(x',y',z'):=by
      dsimp only [rotVec]
      rw [hi1,hi2,hi3,Int.floor_intCast,Int.floor_intCast,Int.floor_intCast]
    rw [hrv]
    exact ⟨heq,hmem⟩
  by_cases hm3:m % 8=3
  · rw [if_pos hm3]
    let f:({q:ℕ × ℤ × ℕ // q∈rfFinset D} × Fin 12 × Bool) → ℤ × ℤ × ℤ :=
      fun p =>
        let r:=rep p.1.1 p.1.2
        let rv:=rotVec (r.vx,r.vy,r.vz) p.2.1
        if p.2.2 then rv else (-rv.1,-rv.2.1,-rv.2.2)
    have hf_mem:∀ p,f p∈srFinset m:=by
      intro ⟨⟨q,hq⟩,i,b⟩
      rw [← Finset.mem_coe,srFinset_coe]
      obtain ⟨_,hmem⟩:=hrotVec_spec _ (rep q hq).v_mem i
      dsimp [f]
      split_ifs
      · exact hmem
      · refine ⟨by simpa using hmem.1,by simpa [Int.natAbs_neg] using hmem.2⟩
    have hf_inj:Function.Injective f:=by
      rintro ⟨⟨q₁,hq₁⟩,i₁,b₁⟩ ⟨⟨q₂,hq₂⟩,i₂,b₂⟩ heq
      dsimp [f] at heq
      set r₁:=rep q₁ hq₁; set r₂:=rep q₂ hq₂
      obtain ⟨heq1,hmem1⟩:=hrotVec_spec (r₁.vx,r₁.vy,r₁.vz) r₁.v_mem i₁
      obtain ⟨heq2,hmem2⟩:=hrotVec_spec (r₂.vx,r₂.vy,r₂.vz) r₂.v_mem i₂
      set rv₁:=rotVec (r₁.vx,r₁.vy,r₁.vz) i₁
      set rv₂:=rotVec (r₂.vx,r₂.vy,r₂.vz) i₂
      have hodd0:=mod8_3_odd_coords hm3 hv₀
      have hsum_mod4:∀ (q:ℕ × ℤ × ℕ) (hq:q∈rfFinset D) (i:Fin 12),
          let r:=rep q hq
          let rv:=rotVec (r.vx,r.vy,r.vz) i
          (rv.1+rv.2.1+rv.2.2) % 4=(x₀+y₀+z₀) % 4:=by
        intro q hq i
        dsimp
        set r:=rep q hq
        obtain ⟨heqr,_⟩:=hrotVec_spec (r.vx,r.vy,r.vz) r.v_mem i
        have hq_mem:q∈reducedFormsSet D:=by rw [← rfFinset_coe D]; exact Finset.mem_coe.mpr hq
        have hAodd:q.1 % 2=1:=by
          have:=not_four_dvd_AC h4 h7 rfl hq_mem
          have hdisc:=hq_mem.2.2.2.2.1
          change (4:ℤ)*q.1*q.2.2-q.2.1^2=D at hdisc
          dsimp [D] at hdisc; rw [if_pos hm3] at hdisc
          rcases Nat.even_or_odd q.1 with he | ho
          · exfalso
            obtain ⟨u,hu⟩:=he
            have hB:q.2.1^2 % 4=0∨q.2.1^2 % 4=1:=by
              rcases Int.emod_two_eq_zero_or_one q.2.1 with h0 | h1
              · obtain ⟨k,hk⟩:=Int.dvd_of_emod_eq_zero h0
                have h0':(2*k)^2=4*k^2:=by ring
                rw [hk,h0']; left; omega
              · obtain ⟨k,hk⟩:=show ∃ k,q.2.1=2*k+1 from ⟨(q.2.1-1)/2,by omega⟩
                have h1':(2*k+1)^2=4*(k*(k+1))+1:=by ring
                rw [hk,h1']; right; omega
            have hB_mod8:=sq_mod8 q.2.1
            have h2u:(q.1:ℤ)=2*(u:ℤ):=by omega
            set Qp:ℤ:=(u:ℤ)*(q.2.2:ℤ)
            have hQp:(4:ℤ)*q.1*q.2.2=8*Qp:=by rw [h2u]; ring
            set Bsq:ℤ:=q.2.1^2
            have hm8:(m:ℤ) % 8=3:=by exact_mod_cast hm3
            rcases hB_mod8 with h0 | h1 | h4' <;> omega
          · exact Nat.odd_iff.mp ho
        have hm3_1:=mod4_sum_inv r.gH r.normG hAodd hodd0.1 hodd0.2.1 hodd0.2.2 r.v_eq
        have hr_odd:=mod8_3_odd_coords hm3 r.v_mem.1
        have hm3_2:=mod4_sum_inv (u12Q_isHurwitz i) (u12Q_normSq i) (by decide)
          hr_odd.1 hr_odd.2.1 hr_odd.2.2 (by rw [Nat.cast_one,one_smul]; exact heqr)
        rw [hm3_2,hm3_1]
      have hs1:=hsum_mod4 q₁ hq₁ i₁
      have hs2:=hsum_mod4 q₂ hq₂ i₂
      have hs0_odd:(x₀+y₀+z₀) % 2=1:=by omega
      have hb_eq:b₁=b₂:=by
        by_contra hbne
        cases b₁ <;> cases b₂
        · exact hbne rfl
        · rw [if_neg (by decide),if_pos rfl] at heq
          have e1:=congrArg Prod.fst heq
          have e2:=congrArg (fun p => p.2.1) heq
          have e3:=congrArg (fun p => p.2.2) heq
          dsimp at e1 e2 e3
          set S0:=x₀+y₀+z₀
          set S1:=rv₁.1+rv₁.2.1+rv₁.2.2
          set S2:=rv₂.1+rv₂.2.1+rv₂.2.2
          have hS1:S1 % 4=S0 % 4:=by simpa [r₁,rv₁,S1,S0] using hs1
          have hS2:S2 % 4=S0 % 4:=by simpa [r₂,rv₂,S2,S0] using hs2
          have hS:S1 = -S2:=by dsimp [S1,S2]; omega
          omega
        · rw [if_pos rfl,if_neg (by decide)] at heq
          have e1:=congrArg Prod.fst heq
          have e2:=congrArg (fun p => p.2.1) heq
          have e3:=congrArg (fun p => p.2.2) heq
          dsimp at e1 e2 e3
          set S0:=x₀+y₀+z₀
          set S1:=rv₁.1+rv₁.2.1+rv₁.2.2
          set S2:=rv₂.1+rv₂.2.1+rv₂.2.2
          have hS1:S1 % 4=S0 % 4:=by simpa [r₁,rv₁,S1,S0] using hs1
          have hS2:S2 % 4=S0 % 4:=by simpa [r₂,rv₂,S2,S0] using hs2
          have hS:S1 = -S2:=by dsimp [S1,S2]; omega
          omega
        · exact hbne rfl
      subst hb_eq
      have hrv_eq:rv₁=rv₂:=by
        cases b₁
        · rw [if_neg (by decide),if_neg (by decide)] at heq
          have e1:=congrArg Prod.fst heq
          have e2:=congrArg (fun p => p.2.1) heq
          have e3:=congrArg (fun p => p.2.2) heq
          dsimp at e1 e2 e3
          ext <;> omega
        · simpa using heq
      have hq_eq_vec:u12Q i₁*qmk 0 r₁.vx r₁.vy r₁.vz*star (u12Q i₁) =
          u12Q i₂*qmk 0 r₂.vx r₂.vy r₂.vz*star (u12Q i₂):=by
        rw [heq1,heq2,hrv_eq]
      let w:=star (u12Q i₂)*u12Q i₁
      have hwH:IsHurwitz w:=isHurwitz_mul (isHurwitz_star (u12Q_isHurwitz i₂)) (u12Q_isHurwitz i₁)
      have hwn:w.normSq=1:=by
        dsimp [w]; rw [map_mul,Quaternion.normSq_star,u12Q_normSq,u12Q_normSq,mul_one]
      have horb:w*qmk 0 r₁.vx r₁.vy r₁.vz*star w=qmk 0 r₂.vx r₂.vy r₂.vz:=by
        have hwi2:star (u12Q i₂)*u12Q i₂=1:=by rw [Quaternion.star_mul_self,u12Q_normSq]; rfl
        have hi2w:u12Q i₂*star (u12Q i₂)=1:=by rw [Quaternion.self_mul_star,u12Q_normSq]; rfl
        calc w * qmk 0 r₁.vx r₁.vy r₁.vz*star w
            = star (u12Q i₂)*(u12Q i₁*qmk 0 r₁.vx r₁.vy r₁.vz*star (u12Q i₁))*u12Q i₂:=by
              dsimp [w]; rw [star_mul,star_star]; noncomm_ring
          _ = star (u12Q i₂)*(u12Q i₂*qmk 0 r₂.vx r₂.vy r₂.vz*star (u12Q i₂))*u12Q i₂:=by
              rw [hq_eq_vec]
          _ = (star (u12Q i₂)*u12Q i₂)*qmk 0 r₂.vx r₂.vy r₂.vz*(star (u12Q i₂)*u12Q i₂):=by
              noncomm_ring
          _ = qmk 0 r₂.vx r₂.vy r₂.vz:=by rw [hwi2,one_mul,mul_one]
      have hqeq:q₁=q₂:=sl2_equiv_of_orbits (by omega) h4 h7 rfl hv₀ hgcd
        (by rw [← rfFinset_coe D]; exact Finset.mem_coe.mpr hq₁)
        (by rw [← rfFinset_coe D]; exact Finset.mem_coe.mpr hq₂) r₁ r₂ hwH hwn horb
      subst hqeq
      have hieq:i₁=i₂:=orbit_inj_of_gt_three hm r₁.v_mem.1 r₁.v_mem.2 hq_eq_vec
      subst hieq
      rfl
    have hcard:=Fintype.card_le_of_injective (fun p => ⟨f p,hf_mem p⟩:_ → {x // x∈srFinset m})
      (fun a b h => hf_inj (congrArg Subtype.val h))
    simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hcard
    linarith
  · rw [if_neg hm3]
    let f:({q:ℕ × ℤ × ℕ // q∈rfFinset D} × Fin 12) → ℤ × ℤ × ℤ :=
      fun p => rotVec ((rep p.1.1 p.1.2).vx,(rep p.1.1 p.1.2).vy,(rep p.1.1 p.1.2).vz) p.2
    have hf_mem:∀ p,f p∈srFinset m:=by
      intro ⟨⟨q,hq⟩,i⟩
      rw [← Finset.mem_coe,srFinset_coe]
      exact (hrotVec_spec _ (rep q hq).v_mem i).2
    have hf_inj:Function.Injective f:=by
      rintro ⟨⟨q₁,hq₁⟩,i₁⟩ ⟨⟨q₂,hq₂⟩,i₂⟩ heq
      dsimp [f] at heq
      set r₁:=rep q₁ hq₁; set r₂:=rep q₂ hq₂
      obtain ⟨heq1,_⟩:=hrotVec_spec (r₁.vx,r₁.vy,r₁.vz) r₁.v_mem i₁
      obtain ⟨heq2,_⟩:=hrotVec_spec (r₂.vx,r₂.vy,r₂.vz) r₂.v_mem i₂
      have hq_eq_vec:u12Q i₁*qmk 0 r₁.vx r₁.vy r₁.vz*star (u12Q i₁) =
          u12Q i₂*qmk 0 r₂.vx r₂.vy r₂.vz*star (u12Q i₂):=by
        rw [heq1,heq2,heq]
      let w:=star (u12Q i₂)*u12Q i₁
      have hwH:IsHurwitz w:=isHurwitz_mul (isHurwitz_star (u12Q_isHurwitz i₂)) (u12Q_isHurwitz i₁)
      have hwn:w.normSq=1:=by
        dsimp [w]; rw [map_mul,Quaternion.normSq_star,u12Q_normSq,u12Q_normSq,mul_one]
      have horb:w*qmk 0 r₁.vx r₁.vy r₁.vz*star w=qmk 0 r₂.vx r₂.vy r₂.vz:=by
        have hwi2:star (u12Q i₂)*u12Q i₂=1:=by rw [Quaternion.star_mul_self,u12Q_normSq]; rfl
        calc w * qmk 0 r₁.vx r₁.vy r₁.vz*star w
            = star (u12Q i₂)*(u12Q i₁*qmk 0 r₁.vx r₁.vy r₁.vz*star (u12Q i₁))*u12Q i₂:=by
              dsimp [w]; rw [star_mul,star_star]; noncomm_ring
          _ = star (u12Q i₂)*(u12Q i₂*qmk 0 r₂.vx r₂.vy r₂.vz*star (u12Q i₂))*u12Q i₂:=by
              rw [hq_eq_vec]
          _ = (star (u12Q i₂)*u12Q i₂)*qmk 0 r₂.vx r₂.vy r₂.vz*(star (u12Q i₂)*u12Q i₂):=by
              noncomm_ring
          _ = qmk 0 r₂.vx r₂.vy r₂.vz:=by rw [hwi2,one_mul,mul_one]
      have hqeq:q₁=q₂:=sl2_equiv_of_orbits (by omega) h4 h7 rfl hv₀ hgcd
        (by rw [← rfFinset_coe D]; exact Finset.mem_coe.mpr hq₁)
        (by rw [← rfFinset_coe D]; exact Finset.mem_coe.mpr hq₂) r₁ r₂ hwH hwn horb
      subst hqeq
      have hieq:i₁=i₂:=orbit_inj_of_gt_three hm r₁.v_mem.1 r₁.v_mem.2 hq_eq_vec
      subst hieq
      rfl
    have hcard:=Fintype.card_le_of_injective (fun p => ⟨f p,hf_mem p⟩:_ → {x // x∈srFinset m})
      (fun a b h => hf_inj (congrArg Subtype.val h))
    simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] at hcard
    linarith
end GaussLowerBound
theorem A95asm.h21:OMA.R_oeis_a095811_R1_H2_R1.H1:=by
  exact GaussLowerBound.gauss_lower_bound

end
section
namespace A004432Spacing
open Real Finset MeasureTheory
private abbrev deriv_weight {x:ℝ} (hx:0 < x) :
    HasDerivAt (fun t:ℝ => log t/t) ((1-log x)/x^2) x:=by
  simpa only [inv_mul_cancel₀ hx.ne',mul_one] using
    (Real.hasDerivAt_log hx.ne').fun_div (hasDerivAt_id' x) hx.ne'
abbrev affine_weight_bound (v:ℕ → ℝ) (hv:∀ p,0 ≤ v p) {a b A B:ℝ}
    (ha:exp 1 ≤ a) (hab:a ≤ b)
    (hN:∀ t∈Set.Icc a b,∑ k∈Icc 0 ⌊t⌋₊,v k ≤ A+B*t) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,(log (k:ℝ)/k)*v k ≤
      A*(log a/a)+B*(log a+(log b^2-log a^2)/2):=by
  let f (t:ℝ):=log t/t
  let N (t:ℝ):=∑ k∈Icc 0 ⌊t⌋₊,v k
  let G (t:ℝ):=A+B*t
  let H (t:ℝ):=A*(log t/t)+B*(log t-log t^2/2)
  have ha0:=(exp_pos 1).trans_le ha
  have hloga:1 ≤ log a:=by
    simpa only [log_exp] using log_le_log (exp_pos 1) ha
  have hpos (t:ℝ) (ht:t∈Set.Icc a b):0 < t:=ha0.trans_le ht.1
  have hdiff (t:ℝ) (ht:t∈Set.Icc a b):DifferentiableAt ℝ f t :=
    (deriv_weight (hpos t ht)).differentiableAt
  have hdf (t:ℝ) (ht:t∈Set.Icc a b):deriv f t=(1-log t)/t^2 :=
    (deriv_weight (hpos t ht)).deriv
  have hcont:ContinuousOn (fun t:ℝ => (1-log t)/t^2) (Set.Icc a b):=by
    refine ContinuousOn.div (continuousOn_const.sub (Real.continuousOn_log.mono fun t ht => ?_))
      (continuousOn_pow 2) fun t ht => (pow_pos (hpos t ht) 2).ne'
    exact (hpos t ht).ne'
  have hfint:IntegrableOn (deriv f) (Set.Icc a b) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hdf t ht).symm) measurableSet_Icc
  have hGcont:ContinuousOn G (Set.Icc a b):=by dsimp [G]; fun_prop
  have hGint:IntegrableOn (fun t => deriv f t*G t) (Set.Icc a b) :=
    (hcont.mul hGcont).integrableOn_Icc.congr_fun (fun t ht => by rw [hdf t ht]; rfl) measurableSet_Icc
  have hNint:IntegrableOn (fun t => deriv f t*N t) (Set.Icc a b) :=
    integrableOn_mul_sum_Icc v ha0.le hfint
  have hmono:∫ t in Set.Ioc a b,deriv f t*G t ≤ ∫ t in Set.Ioc a b,deriv f t*N t:=by
    refine setIntegral_mono_on (hGint.mono_set Set.Ioc_subset_Icc_self)
      (hNint.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc fun t ht => ?_
    have hmem:t∈Set.Icc a b:=⟨ht.1.le,ht.2⟩
    have hneg:deriv f t ≤ 0:=by
      rw [hdf t hmem]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hloga.trans (log_le_log ha0 ht.1.le))) (sq_nonneg _)
    exact mul_le_mul_of_nonpos_left (hN t hmem) hneg
  have hintegral:∫ t in Set.Ioc a b,deriv f t*G t=H b-H a:=by
    rw [←intervalIntegral.integral_of_le hab]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have h:=Real.hasDerivAt_log (hpos t ht).ne'
      have hd:=((deriv_weight (hpos t ht)).const_mul A).add
        ((h.sub ((h.pow 2).div_const 2)).const_mul B)
      rw [hdf t ht]
      apply hd.congr_deriv
      dsimp [G]
      field_simp [(hpos t ht).ne'] <;> ring
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hGint
  have hb0:=ha0.trans_le hab
  have hfb:0 ≤ f b:=div_nonneg (by linarith [log_le_log ha0 hab]) hb0.le
  have hfN:=mul_le_mul_of_nonneg_left (hN b ⟨hab,le_rfl⟩) hfb
  have hdrop:0 ≤ f a*N a:=mul_nonneg (div_nonneg (by linarith) ha0.le)
    (sum_nonneg fun k _ => hv k)
  have he:=sum_mul_eq_sub_sub_integral_mul v ha0.le hab hdiff hfint
  change (∑ k∈Ioc ⌊a⌋₊ ⌊b⌋₊,f k*v k) =
    f b*N b-f a*N a-∫ t in Set.Ioc a b,deriv f t*N t at he
  have he':f b*G b-(H b-H a)=A*(log a/a)+B*(log a+(log b^2-log a^2)/2):=by
    dsimp [f,G,H]
    field_simp [ha0.ne',hb0.ne'] <;> ring
  rw [←he']
  change (∑ k∈Ioc ⌊a⌋₊ ⌊b⌋₊,f k*v k) ≤ _
  rw [he]
  rw [hintegral] at hmono
  linarith
def OddSplit (n p:ℕ):Prop :=
  p.Prime∧2 < p ∧ ∃ t:ZMod p,t ≠ 0∧t^2+(n:ZMod p)=0
open Classical in
noncomputable def splitInd (n p:ℕ):ℝ:=if OddSplit n p then 1 else 0
end A004432Spacing
section
open QuadraticAlgebra
namespace A004432Det
def cq (q:ℕ):ℕ:=q/4
abbrev OK (c:ℕ):Type:=QuadraticAlgebra ℤ (-(c:ℤ)) 0
abbrev Fp2 (c p:ℕ):Type:=QuadraticAlgebra (ZMod p) (-(c:ZMod p)) 0
def IsInert (c p:ℕ):Prop:=∀ r:ZMod p,r^2 ≠ -(c:ZMod p)+0*r
instance instFactField {c p:ℕ} [h:Fact (IsInert c p)] :
    Fact (∀ r:ZMod p,r^2 ≠ -(c:ZMod p)+0*r):=h
noncomputable def A (x:ℕ):ℝ:=∑ p∈Nat.primesLE x,Real.log p/p
open Classical in
noncomputable def Iinert (q x:ℕ):ℝ :=
  ∑ p∈(Nat.primesLE x).filter (fun p => IsInert (cq q) p),Real.log p/p
noncomputable def B:ℝ:=∑' p:Nat.Primes,Real.log (p:ℕ)/((p:ℕ):ℝ)^2
def Sof (R:ℕ):ℕ:=R/12
def Jof (R:ℕ):ℕ:=(R+47)/48
noncomputable def A0 (q R:ℕ):ℕ:=⌈Real.sqrt (R*Real.sqrt q)⌉₊
noncomputable def B0 (q R:ℕ):ℕ:=⌈Real.sqrt (R/Real.sqrt q)⌉₊
abbrev Row (R:ℕ):Type:=Fin R × Fin (Sof R)
abbrev Node (q R:ℕ):Type:=Fin (2*A0 q R+1) × Fin (2*B0 q R+1)
abbrev Col (q R:ℕ):Type:=Node q R × Fin (Jof R)
noncomputable def node (q R:ℕ) (n:Node q R):OK (cq q) :=
  ⟨(n.1:ℤ)-A0 q R,(n.2:ℤ)-B0 q R⟩
noncomputable def M (q R:ℕ):Matrix (Row R) (Col q R) (OK (cq q)) :=
  fun rs zk =>
    ((rs.1:ℕ).descFactorial (zk.2:ℕ):OK (cq q))*node q R zk.1^((rs.1:ℕ)-zk.2) *
      star (node q R zk.1)^(rs.2:ℕ)
noncomputable def minor (q R:ℕ) (f:Row R → Col q R):OK (cq q) :=
  ((M q R).submatrix id f).det
noncomputable def Delta (q R:ℕ) (f:Row R → Col q R):ℝ :=
  ((QuadraticAlgebra.norm (minor q R f):ℤ):ℝ)
end A004432Det
end
section
open Real
namespace A004432Det
structure AnalyticSetting (q:ℕ):Prop where
  large:32768 ≤ q
  four:4∣q
def LemmaTwoA:Prop :=
  ∀ m:ℕ,2 ≤ m → Real.log m-7/3 < A m∧A m < Real.log m+3/2
def Nonvanishing:Prop :=
  ∀ q R:ℕ,AnalyticSetting q → R.Prime → IsInert (cq q) R → q^4 < R → R ≤ q^5 →
    ∃ f:Row R → Col q R,minor q R f ≠ 0
def SizeBound:Prop :=
  ∀ q R : ℕ,AnalyticSetting q → R.Prime → IsInert (cq q) R → q^4 < R → R ≤ q^5 →
    ∀ f : Row R → Col q R,minor q R f ≠ 0 →
      Real.log (Delta q R f)/((R:ℝ)^2*Sof R) ≤
        9/16*Real.log R+25/96*Real.log q+25/24*Real.log 2+6*Real.log R/R
def DivisibilityBound:Prop :=
  ∀ q R : ℕ,AnalyticSetting q → R.Prime → IsInert (cq q) R → q^4 < R → R ≤ q^5 →
    ∀ f : Row R → Col q R,minor q R f ≠ 0 →
      Iinert q R-Iinert q R/(2*Sof R)-79/18 ≤
        Real.log (Delta q R f)/((R:ℝ)^2*Sof R)
end A004432Det
end
section
open QuadraticAlgebra Polynomial
namespace A004432Det
variable {c p:ℕ}
def redHom (c p:ℕ):OK c →+* Fp2 c p where
  toFun z:=⟨(z.re:ZMod p),(z.im:ZMod p)⟩
  map_one':=by ext <;> simp
  map_mul' z w:=by ext <;> simp
  map_zero':=by ext <;> simp
  map_add' z w:=by ext <;> simp
@[simp] theorem redHom_re (z:OK c):(redHom c p z).re=(z.re:ZMod p):=rfl
@[simp] theorem redHom_im (z:OK c):(redHom c p z).im=(z.im:ZMod p):=rfl
abbrev redHom_star (z:OK c):redHom c p (star z)=star (redHom c p z):=by
  ext <;> simp
abbrev natCast_dvd_of_redHom_eq_zero {w:OK c} (h:redHom c p w=0):(p:OK c)∣w:=by
  have hre:(w.re:ZMod p)=0:=by simpa using congrArg QuadraticAlgebra.re h
  have him:(w.im:ZMod p)=0:=by simpa using congrArg QuadraticAlgebra.im h
  rw [show (p:OK c)=algebraMap ℤ (OK c) (p:ℤ) by simp,algebraMap_dvd_iff]
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hre,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp him⟩
section field
variable [hp:Fact p.Prime] [hi:Fact (IsInert c p)]
instance:CharP (Fp2 c p) p:=charP_of_injective_algebraMap algebraMap_injective p
omit hi in
abbrev star_omega_eq:star (ω:Fp2 c p) = -ω:=by
  ext <;> simp
abbrev omega_sq_eq:(ω:Fp2 c p)^2=algebraMap (ZMod p) (Fp2 c p) (-(c:ZMod p)):=by
  ext <;> simp [pow_two]
abbrev omega_pow_ne_omega:(ω:Fp2 c p)^p ≠ ω:=by
  intro h
  have:NeZero p:=⟨hp.out.ne_zero⟩
  set F:=Fp2 c p
  set ι:=algebraMap (ZMod p) F
  have hP:(X^p-X:F[X]) ≠ 0:=FiniteField.X_pow_card_sub_X_ne_zero F hp.out.one_lt
  have hnot:(ω:F) ∉ Finset.univ.image ι:=by
    simp only [Finset.mem_image,Finset.mem_univ,true_and,not_exists]
    intro x hx
    have had:(0:ZMod p)=1:=congrArg QuadraticAlgebra.im hx
    exact zero_ne_one had
  set Z:Finset F:=insert ω (Finset.univ.image ι)
  have hcard:Z.card=p+1:=by
    rw [Finset.card_insert_of_notMem hnot,Finset.card_image_of_injective _ algebraMap_injective,
      Finset.card_univ,ZMod.card]
  have hsub:Z.val ⊆ (X^p-X:F[X]).roots:=by
    intro z hz
    rw [mem_roots hP,IsRoot.def,eval_sub,eval_pow,eval_X,sub_eq_zero]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact h
    · obtain ⟨x,-,rfl⟩:=Finset.mem_image.mp hz
      rw [← map_pow,ZMod.pow_card]
  have:=card_le_degree_of_subset_roots hsub
  rw [hcard,FiniteField.X_pow_card_sub_X_natDegree_eq F hp.out.one_lt] at this
  omega
abbrev omega_pow_eq_star:(ω:Fp2 c p)^p=star ω:=by
  set u:=(ω:Fp2 c p)^p with hu
  have hu2:u^2=algebraMap (ZMod p) (Fp2 c p) (-(c:ZMod p)):=by
    calc
      u^2=((ω:Fp2 c p)^2)^p:=by rw [hu,←pow_mul,←pow_mul,mul_comm]
      _ = (algebraMap (ZMod p) (Fp2 c p) (-(c:ZMod p)))^p:=by rw [omega_sq_eq]
      _ = _:=by rw [←map_pow,ZMod.pow_card]
  have hprod:(u-ω)*(u-star ω)=0:=by
    rw [star_omega_eq]
    linear_combination hu2-omega_sq_eq (c:=c) (p:=p)
  rcases mul_eq_zero.mp hprod with h | h
  · exact absurd (sub_eq_zero.mp h) omega_pow_ne_omega
  · exact sub_eq_zero.mp h
abbrev pow_char_eq_star (w:Fp2 c p):w^p=star w:=by
  have hw:w=algebraMap (ZMod p) (Fp2 c p) w.re+algebraMap (ZMod p) (Fp2 c p) w.im*ω:=by
    ext <;> simp
  rw [hw,add_pow_char,mul_pow,← map_pow,← map_pow,ZMod.pow_card,ZMod.pow_card,
    omega_pow_eq_star]
  ext <;> simp
end field
abbrev frobenius_dvd (hp:p.Prime) (hi:IsInert c p) (z:OK c) :
    (p:OK c)∣z^p-star z:=by
  have:=Fact.mk hp
  have:=Fact.mk hi
  apply natCast_dvd_of_redHom_eq_zero
  rw [map_sub,map_pow,redHom_star,pow_char_eq_star,sub_self]
end A004432Det
end
section
namespace A004432Det
open Matrix Module
abbrev exists_det_submatrix_ne_zero {K:Type*} [Field K] {m n:Type*} [Fintype m]
    [DecidableEq m] [Fintype n] (A:Matrix m n K) (hA:LinearIndependent K A.row) :
    ∃ f:m → n,Function.Injective f∧(A.submatrix id f).det ≠ 0:=by
  classical
  obtain ⟨κ,a,ha,hspan,hli⟩:=exists_linearIndependent' K A.col
  have:Finite κ:=Finite.of_injective a ha
  have:Fintype κ:=Fintype.ofFinite κ
  have hcard:Fintype.card m=Fintype.card κ:=by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli,Set.finrank,hspan,
      ← rank_eq_finrank_span_cols,hA.rank_matrix]
  let e:m ≃ κ:=Fintype.equivOfCardEq hcard
  refine ⟨a ∘ e,ha.comp e.injective,?_⟩
  have hcol:(A.submatrix id (a ∘ e)).col=A.col ∘ a ∘ e:=by
    ext j i; rfl
  have hli':LinearIndependent K (A.submatrix id (a ∘ e)).col:=by
    rw [hcol]; exact hli.comp e e.injective
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp hli')).ne_zero
abbrev det_submatrix_ne_zero_of_map {S F:Type*} [CommRing S] [CommRing F] (φ:S →+* F)
    {m n:Type*} [Fintype m] [DecidableEq m] (A:Matrix m n S) (f:m → n)
    (h:((A.map φ).submatrix id f).det ≠ 0):(A.submatrix id f).det ≠ 0:=by
  intro h0
  apply h
  rw [submatrix_map,← RingHom.mapMatrix_apply,← RingHom.map_det,h0,map_zero]
abbrev exists_det_submatrix_ne_zero_of_map {S F:Type*} [CommRing S] [Field F] (φ:S →+* F)
    {m n:Type*} [Fintype m] [DecidableEq m] [Fintype n] (A:Matrix m n S)
    (hA:LinearIndependent F (A.map φ).row) :
    ∃ f:m → n,Function.Injective f∧(A.submatrix id f).det ≠ 0:=by
  obtain ⟨f,hf,hdet⟩:=exists_det_submatrix_ne_zero (A.map φ) hA
  exact ⟨f,hf,det_submatrix_ne_zero_of_map φ A f hdet⟩
end A004432Det
end
section
namespace A004432Det
open Polynomial
abbrev le_rootMultiplicity_of_iterate_derivative {K:Type*} [Field K] {G:K[X]}
    (hG:G ≠ 0) {t:K} {J:ℕ} (hJ:∀ m,m < J → m ≠ 0 → (m:K) ≠ 0)
    (hvan:∀ k < J,(derivative^[k] G).eval t=0):J ≤ G.rootMultiplicity t:=by
  rcases J with _ | n
  · exact Nat.zero_le _
  · refine Nat.succ_le_of_lt
      (lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hG
        (fun m hm => hvan m (Nat.lt_succ_of_le hm)) ?_)
    intro m hm hm0
    exact mem_nonZeroDivisors_of_ne_zero (hJ m (Nat.lt_succ_of_le hm) hm0)
abbrev card_mul_le_natDegree_of_iterate_derivative {K:Type*} [Field K] {G:K[X]}
    (hG:G ≠ 0) (Z:Finset K) {J:ℕ} (hJ:∀ m,m < J → m ≠ 0 → (m:K) ≠ 0)
    (hvan:∀ z∈Z,∀ k < J,(derivative^[k] G).eval z=0) :
    Z.card*J ≤ G.natDegree:=by
  classical
  have hle:J • Z.val ≤ G.roots:=by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_nsmul,count_roots]
    by_cases ha:a∈Z
    · rw [Multiset.count_eq_one_of_mem Z.nodup ha,mul_one]
      exact le_rootMultiplicity_of_iterate_derivative hG hJ (hvan a ha)
    · rw [Multiset.count_eq_zero_of_notMem ha,mul_zero]
      exact Nat.zero_le _
  calc Z.card*J=Multiset.card (J • Z.val):=by
        rw [Multiset.card_nsmul,mul_comm]; rfl
    _ ≤ Multiset.card G.roots:=Multiset.card_le_card hle
    _ ≤ G.natDegree:=card_roots' G
abbrev eq_zero_of_iterate_derivative_charP {K:Type*} [Field K] (p:ℕ) [CharP K p]
    {G:K[X]} (Z:Finset K) {J:ℕ} (hJp:J ≤ p) (hdeg:G.natDegree < Z.card*J)
    (hvan:∀ z∈Z,∀ k < J,(derivative^[k] G).eval z=0):G=0:=by
  by_contra hG
  refine absurd (card_mul_le_natDegree_of_iterate_derivative hG Z ?_ hvan) (not_le.mpr hdeg)
  intro m hm hm0 h
  rw [CharP.cast_eq_zero_iff K p] at h
  have:=Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h
  omega
abbrev descFactorial_add_mul_cast {K:Type*} [CommRing K] (R:ℕ) [CharP K R]
    (r s k:ℕ):(((r+R*s).descFactorial k:ℕ):K)=((r.descFactorial k:ℕ):K):=by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_mul,ih]
    by_cases hk:k ≤ r
    · rw [show r+R*s-k=(r-k)+R*s by omega,Nat.cast_add,Nat.cast_mul,
        CharP.cast_eq_zero K R,zero_mul,add_zero]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),Nat.cast_zero,mul_zero,mul_zero]
abbrev eval_iterate_derivative_X_pow_add_mul {K:Type*} [CommRing K] (R:ℕ) [CharP K R]
    (r s k:ℕ) (x:K) :
    (derivative^[k] (X^(r+R*s):K[X])).eval x
      = ((r.descFactorial k:ℕ):K)*x^(r-k)*(x^R)^s:=by
  rw [iterate_derivative_X_pow_eq_natCast_mul,eval_mul,eval_natCast,eval_pow,eval_X,
    descFactorial_add_mul_cast R]
  by_cases hk:k ≤ r
  · rw [show r+R*s-k=(r-k)+R*s by omega,pow_add,pow_mul,mul_assoc]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp
def derivMatrix {K:Type*} [CommRing K] {ι:Type*} (R S J:ℕ) (x w:ι → K) :
    Matrix (Fin R × Fin S) (ι × Fin J) K :=
  fun p c => (((p.1:ℕ).descFactorial c.2:ℕ):K)*x c.1^((p.1:ℕ)-c.2)
    * w c.1^(p.2:ℕ)
abbrev add_mul_injective {R S:ℕ} {p q:Fin R × Fin S}
    (h:(p.1:ℕ)+R*p.2=q.1+R*q.2):p=q:=by
  have hR:0 < R:=p.1.pos
  have h1:(p.1:ℕ)=q.1:=by
    have:=congrArg (· % R) h
    simpa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p.1.isLt,Nat.mod_eq_of_lt q.1.isLt]
      using this
  have h2:(p.2:ℕ)=q.2:=by
    have:=congrArg (· / R) h
    simpa [Nat.add_mul_div_left _ _ hR,Nat.div_eq_of_lt p.1.isLt,Nat.div_eq_of_lt q.1.isLt]
      using this
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)
abbrev derivMatrix_rows_linearIndependent {K:Type*} [Field K] (R:ℕ) [CharP K R]
    {S J:ℕ} {ι:Type*} [Fintype ι] (hJR:J ≤ R) (hRS:R*S ≤ Fintype.card ι*J)
    (x:ι → K) (hx:Function.Injective x) :
    LinearIndependent K (derivMatrix R S J x (fun i => x i^R)).row:=by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  have hRS0:0 < R*S:=Nat.mul_pos p.1.pos p.2.pos
  let G:K[X]:=∑ q:Fin R × Fin S,C (g q)*X^((q.1:ℕ)+R*q.2)
  have hval:∀ i:ι,∀ k:Fin J,(derivative^[k] G).eval (x i)=0:=by
    intro i k
    have h1:=congrFun hg (i,k)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h1
    rw [← h1,iterate_derivative_sum,eval_finsetSum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [iterate_derivative_C_mul,eval_mul,eval_C,eval_iterate_derivative_X_pow_add_mul R]
    simp only [Matrix.row,derivMatrix,mul_assoc]
  have hdeg:G.natDegree < (Finset.univ.image x).card*J:=by
    rw [Finset.card_image_of_injective _ hx,Finset.card_univ]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n:=R*S-1) ?_)
      (by omega)
    intro q _
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have hq1:=q.1.isLt
    have hq2:=q.2.isLt
    have:R*(q.2:ℕ)+R ≤ R*S:=by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hq2
    omega
  have hG:G=0:=by
    refine eq_zero_of_iterate_derivative_charP R _ hJR hdeg ?_
    intro z hz k hk
    obtain ⟨i,-,rfl⟩:=Finset.mem_image.mp hz
    exact hval i ⟨k,hk⟩
  have hcoeff:=congrArg (fun P:K[X] => P.coeff ((p.1:ℕ)+R*p.2)) hG
  simp only [G,finsetSum_coeff,coeff_C_mul,coeff_X_pow,coeff_zero] at hcoeff
  rw [Finset.sum_eq_single p] at hcoeff
  · simpa using hcoeff
  · intro q _ hqp
    split_ifs with h
    · exact absurd (add_mul_injective h).symm hqp
    · exact mul_zero _
  · intro hp; exact absurd (Finset.mem_univ p) hp
end A004432Det
end
section
open QuadraticAlgebra
namespace A004432Det
abbrev Jof_le {R:ℕ} (hR:1 ≤ R):Jof R ≤ R:=by
  unfold Jof; omega
abbrev le_A0_mul_B0 {q:ℕ} (R:ℕ) (hq:0 < q):R ≤ A0 q R*B0 q R:=by
  have hsq:0 < √(q:ℝ):=Real.sqrt_pos.mpr (by exact_mod_cast hq)
  have hR0:(0:ℝ) ≤ R:=Nat.cast_nonneg _
  have key:(R:ℝ) ≤ (A0 q R:ℝ)*B0 q R:=by
    calc (R:ℝ) = √((R:ℝ) * √q) * √((R:ℝ) / √q):=by
          rw [← Real.sqrt_mul (by positivity),
            show (R:ℝ) * √q*(R / √q)=R*R by field_simp,Real.sqrt_mul_self hR0]
      _ ≤ A0 q R*B0 q R :=
          mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  exact_mod_cast key
abbrev four_mul_le_card_node {q:ℕ} (R:ℕ) (hq:0 < q) :
    4*R ≤ Fintype.card (Node q R):=by
  have h:=le_A0_mul_B0 R hq
  simp only [Node,Fintype.card_prod,Fintype.card_fin]
  nlinarith
abbrev R_mul_Sof_le {q:ℕ} (R:ℕ) (hq:0 < q) :
    R*Sof R ≤ Fintype.card (Node q R)*Jof R:=by
  have hn:=four_mul_le_card_node R hq
  have h12:12*Sof R ≤ R:=by unfold Sof; omega
  have h48:R ≤ 48*Jof R:=by unfold Jof; omega
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 48 by norm_num)
  calc 48*(R*Sof R)=4*R*(12*Sof R):=by ring
    _ ≤ 4*R*R:=Nat.mul_le_mul_left _ h12
    _ ≤ Fintype.card (Node q R)*(48*Jof R):=Nat.mul_le_mul hn h48
    _ = 48*(Fintype.card (Node q R)*Jof R):=by ring
abbrev two_ceil_sqrt_add_one_le {x:ℝ} {R:ℕ} (hx:16*x ≤ (R:ℝ)^2)
    (hR:6 ≤ R):2 * ⌈√x⌉₊ + 1 ≤ R:=by
  have hR6:(6:ℝ) ≤ R:=by exact_mod_cast hR
  have hs:√x ≤ (R:ℝ)/4:=by
    rw [Real.sqrt_le_left (by positivity)]
    have:((R:ℝ)/4)^2=(R:ℝ)^2/16:=by ring
    rw [this]; linarith
  have hc:(⌈√x⌉₊:ℝ) < √x+1:=Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have:((2 * ⌈√x⌉₊ + 1:ℕ):ℝ) < R:=by push_cast; linarith
  exact (by exact_mod_cast this:2 * ⌈√x⌉₊ + 1 < R).le
abbrev sixteen_mul_lt {q R:ℕ} (hq:3 ≤ q) (hR:q^4 < R):16*q < R∧16 ≤ R:=by
  have h9:9 ≤ q*q:=Nat.mul_le_mul hq hq
  have h27:27 ≤ q*q*q:=Nat.mul_le_mul h9 hq
  have h4:q^4=q*q*q*q:=by ring
  have:16*q ≤ q*q*q*q:=Nat.mul_le_mul_right q (by omega)
  constructor <;> nlinarith
abbrev two_A0_add_one_le {q R:ℕ} (hq:3 ≤ q) (hR:q^4 < R):2*A0 q R+1 ≤ R:=by
  obtain ⟨h16q,h16⟩:=sixteen_mul_lt hq hR
  have hR0:(0:ℝ) ≤ R:=Nat.cast_nonneg _
  have hsq:√(q:ℝ) ≤ q :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast (show 1 ≤ q by omega)))
  have h16q':(16:ℝ)*q < R:=by exact_mod_cast h16q
  have hmain:16*((R:ℝ) * √q) ≤ (R:ℝ)^2:=by
    have:16 * √(q:ℝ) ≤ R:=by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hR0]
  exact two_ceil_sqrt_add_one_le hmain (by omega)
abbrev two_B0_add_one_le {q R:ℕ} (hq:3 ≤ q) (hR:q^4 < R):2*B0 q R+1 ≤ R:=by
  obtain ⟨-,h16⟩:=sixteen_mul_lt hq hR
  have hR0:(0:ℝ) ≤ R:=Nat.cast_nonneg _
  have h16':(16:ℝ) ≤ R:=by exact_mod_cast h16
  have h1:(1:ℝ) ≤ √(q:ℝ):=by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    rw [one_pow]; exact_mod_cast (show 1 ≤ q by omega)
  have hdiv:(R:ℝ) / √q ≤ R:=div_le_self hR0 h1
  have hmain:16*((R:ℝ) / √q) ≤ (R:ℝ)^2:=by nlinarith
  exact two_ceil_sqrt_add_one_le hmain (by omega)
abbrev redHom_node_injective {q R:ℕ} (hA:2*A0 q R+1 ≤ R) (hB:2*B0 q R+1 ≤ R) :
    Function.Injective (fun n:Node q R => redHom (cq q) R (node q R n)):=by
  intro n n' h
  have hre:=congrArg QuadraticAlgebra.re h
  have him:=congrArg QuadraticAlgebra.im h
  simp only [redHom_re,redHom_im,node] at hre him
  push_cast at hre him
  rw [sub_left_inj] at hre him
  have h1:=n.1.isLt
  have h1':=n'.1.isLt
  have h2:=n.2.isLt
  have h2':=n'.2.isLt
  rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    at hre him
  exact Prod.ext (Fin.ext hre) (Fin.ext him)
end A004432Det
end
section
open QuadraticAlgebra
namespace A004432Det
abbrev map_redHom_M (q R:ℕ) [Fact R.Prime] [Fact (IsInert (cq q) R)] :
    (M q R).map (redHom (cq q) R) =
      derivMatrix R (Sof R) (Jof R) (fun n => redHom (cq q) R (node q R n))
        (fun n => redHom (cq q) R (node q R n)^R):=by
  refine Matrix.ext fun rs zk => ?_
  simp only [Matrix.map_apply,M,derivMatrix,map_mul,map_pow,map_natCast,redHom_star,
    pow_char_eq_star]
abbrev nonvanishing:Nonvanishing:=by
  intro q R hq hR hi h4 _h5
  have:=Fact.mk hR
  have:=Fact.mk hi
  have hq3:3 ≤ q:=le_trans (by norm_num) hq.large
  have hLI:LinearIndependent (Fp2 (cq q) R) ((M q R).map (redHom (cq q) R)).row:=by
    rw [map_redHom_M]
    exact derivMatrix_rows_linearIndependent R (Jof_le hR.one_lt.le)
      (R_mul_Sof_le R (by omega)) _
      (redHom_node_injective (two_A0_add_one_le hq3 h4) (two_B0_add_one_le hq3 h4))
  obtain ⟨f,-,hf⟩:=exists_det_submatrix_ne_zero_of_map (redHom (cq q) R) (M q R) hLI
  exact ⟨f,hf⟩
end A004432Det
end
section
open Matrix Equiv Finset
namespace A004432Det.Size
abbrev norm_det_le_factorial_mul_prod {n:Type*} [Fintype n] [DecidableEq n]
    (A:Matrix n n ℂ) (b:n → ℝ) (hb:∀ i j,‖A i j‖ ≤ b i) :
    ‖A.det‖ ≤ ((Fintype.card n).factorial:ℝ) * ∏ i,b i:=by
  calc ‖A.det‖ = ‖∑ σ:Perm n,Perm.sign σ • ∏ i,A (σ i) i‖:=by rw [det_apply]
    _ ≤ ∑ σ:Perm n,‖Perm.sign σ • ∏ i,A (σ i) i‖:=norm_sum_le _ _
    _ = ∑ σ:Perm n,∏ i,‖A (σ i) i‖:=by
        refine sum_congr rfl fun σ _ => ?_
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h,norm_prod]
    _ ≤ ∑ σ:Perm n,∏ i,b (σ i):=by
        gcongr with σ _ i _
        exact hb (σ i) i
    _ = ∑ _σ:Perm n,∏ i,b i:=by
        refine sum_congr rfl fun σ _ => ?_
        exact Equiv.prod_comp σ b
    _ = ((Fintype.card n).factorial:ℝ) * ∏ i,b i:=by
        simp [Fintype.card_perm]
end A004432Det.Size
end
section
open QuadraticAlgebra
namespace A004432Det.Size
noncomputable def psi (c:ℕ):ℂ:=⟨0,Real.sqrt c⟩
abbrev psi_mul_psi {c:ℕ} (_hc:1 ≤ c) :
    psi c*psi c=(-(c:ℤ)) • (1:ℂ)+(0:ℤ) • psi c:=by
  have hs:=Real.mul_self_sqrt (Nat.cast_nonneg (α:=ℝ) c)
  apply Complex.ext <;> simp [psi,zsmul_eq_mul,hs]
noncomputable def emb (c:ℕ) (hc:1 ≤ c):OK c →ₐ[ℤ] ℂ :=
  QuadraticAlgebra.lift ⟨psi c,psi_mul_psi hc⟩
abbrev emb_apply {c:ℕ} (hc:1 ≤ c) (z:OK c) :
    emb c hc z=(z.re:ℂ)+(z.im:ℂ)*psi c:=by
  simp [emb,zsmul_eq_mul]
abbrev normSq_emb {c:ℕ} (hc:1 ≤ c) (z:OK c) :
    Complex.normSq (emb c hc z)=((QuadraticAlgebra.norm z:ℤ):ℝ):=by
  have hs:=Real.mul_self_sqrt (Nat.cast_nonneg (α:=ℝ) c)
  rw [emb_apply,Complex.normSq_apply,QuadraticAlgebra.norm_def]
  simp only [psi,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.intCast_re,Complex.intCast_im]
  push_cast
  linear_combination (z.im:ℝ)^2*hs
abbrev norm_emb_sq {c:ℕ} (hc:1 ≤ c) (z:OK c) :
    ‖emb c hc z‖^2=((QuadraticAlgebra.norm z:ℤ):ℝ):=by
  rw [← normSq_emb hc z,Complex.normSq_eq_norm_sq]
abbrev norm_emb_star {c:ℕ} (hc:1 ≤ c) (z:OK c) :
    ‖emb c hc (star z)‖ = ‖emb c hc z‖:=by
  have h:‖emb c hc (star z)‖^2 = ‖emb c hc z‖^2:=by
    rw [norm_emb_sq,norm_emb_sq,QuadraticAlgebra.norm_star]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h
end A004432Det.Size
end
section
open QuadraticAlgebra Finset
namespace A004432Det.Size
abbrev cq_four_mul {q:ℕ} (h:4∣q):4*cq q=q:=by
  unfold cq; omega
abbrev two_mul_sum_le (R S:ℕ) :
    2 * ∑ i:Fin R × Fin S,((i.1:ℕ)+(i.2:ℕ)) ≤ R*S*(R+S):=by
  have hR:=Finset.sum_range_id_mul_two R
  have hS:=Finset.sum_range_id_mul_two S
  have eR:∑ i:Fin R,(i:ℕ) = ∑ i∈range R,i:=Fin.sum_univ_eq_sum_range (fun i => i) R
  have eS:∑ i:Fin S,(i:ℕ) = ∑ i∈range S,i:=Fin.sum_univ_eq_sum_range (fun i => i) S
  have hsum:∑ i:Fin R × Fin S,((i.1:ℕ)+(i.2:ℕ)) =
      S * ∑ i:Fin R,(i:ℕ)+R * ∑ i:Fin S,(i:ℕ):=by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,Finset.mul_sum]
  rw [hsum,eR,eS]
  have h1:R*(R-1) ≤ R*R:=Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h2:S*(S-1) ≤ S*S:=Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  nlinarith
noncomputable def Tof (q R:ℕ):ℝ:=2*Real.sqrt (R*Real.sqrt q)
abbrev params {q R:ℕ} (hq:32768 ≤ q) (hq4:q^4 < R) :
    181 ≤ Real.sqrt q∧100 ≤ Real.sqrt (R/Real.sqrt q) ∧
      Real.sqrt (R*Real.sqrt q)=Real.sqrt (R/Real.sqrt q)*Real.sqrt q ∧
      10000*Real.sqrt q ≤ R:=by
  have hqR:(32768:ℝ) ≤ q:=by exact_mod_cast hq
  have hq4R:(q:ℝ)^4 < R:=by exact_mod_cast hq4
  set u:ℝ:=Real.sqrt q with hu
  have hu0:0 ≤ u:=Real.sqrt_nonneg _
  have hu2:u^2=q:=Real.sq_sqrt (by positivity)
  have hu181:181 ≤ u:=by nlinarith
  have huq:u ≤ q:=by nlinarith
  have hq3:(10000:ℝ) ≤ (q:ℝ)^3:=by
    have:=pow_le_pow_left₀ (by norm_num) hqR 3
    norm_num at this; linarith
  have hRu:10000*u ≤ R:=by
    have:10000*(q:ℝ) ≤ (q:ℝ)^4:=by nlinarith
    linarith
  have ht0:0 ≤ Real.sqrt (R/u):=Real.sqrt_nonneg _
  have ht2:Real.sqrt (R/u)^2=R/u:=Real.sq_sqrt (by positivity)
  refine ⟨hu181,?_,?_,hRu⟩
  · have h:(10000:ℝ) ≤ R/u:=by rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith
  · have h:(Real.sqrt (R/u)*u)^2=R*u:=by
      rw [mul_pow,ht2]; field_simp
    rw [← h,Real.sqrt_sq (mul_nonneg ht0 hu0)]
abbrev one_le_Tof {q R:ℕ} (hq:32768 ≤ q) (hq4:q^4 < R):1 ≤ Tof q R:=by
  obtain ⟨hu,ht,hst,-⟩:=params hq hq4
  unfold Tof; rw [hst]; nlinarith
abbrev Tof_le {q R:ℕ} (hq:32768 ≤ q) (hq4:q^4 < R):Tof q R ≤ R:=by
  obtain ⟨hu,-,-,hRu⟩:=params hq hq4
  have hs0:0 ≤ Real.sqrt (R*Real.sqrt q):=Real.sqrt_nonneg _
  have hs2:Real.sqrt (R*Real.sqrt q)^2=R*Real.sqrt q :=
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  have hR0:(0:ℝ) ≤ R:=Nat.cast_nonneg _
  unfold Tof
  nlinarith
abbrev log_Tof {q R:ℕ} (hq:32768 ≤ q) (hq4:q^4 < R) :
    Real.log (Tof q R)=Real.log 2+Real.log R/2+Real.log q/4:=by
  obtain ⟨hu,-,-,hRu⟩:=params hq hq4
  have hR:(0:ℝ) < R:=by linarith
  have hq0:(0:ℝ) < q:=by exact_mod_cast (show 0 < q by omega)
  have hs:0 < Real.sqrt (R*Real.sqrt q):=Real.sqrt_pos.mpr (by positivity)
  unfold Tof
  rw [Real.log_mul (by norm_num) hs.ne',Real.log_sqrt (by positivity),
    Real.log_mul hR.ne' (by positivity),Real.log_sqrt hq0.le]
  ring
abbrev node_sq_le {u t a b c:ℝ} (hu:181 ≤ u) (ht:100 ≤ t) (hc:c=u^2/4)
    (ha:a^2≤(t*u+1)^2) (hb:b^2≤(t+1)^2) :
    a*a+0*a*b-(-c)*b*b≤(2*(t*u))^2:=by
  have hbig:(100:ℝ)*181 ≤ t*u:=mul_le_mul ht hu (by norm_num) (by linarith)
  have hA:(t*u+1)^2 ≤ (3/2*(t*u))^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hB:(t+1)^2 ≤ (2*t)^2:=pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hB':=mul_le_mul_of_nonneg_left (hb.trans hB) (by positivity:0 ≤ u^2/4)
  rw [hc]
  nlinarith only [ha,hA,hB',sq_nonneg (t*u)]
abbrev sq_sub_le {x A s:ℝ} (hx0:0 ≤ x) (hx:x ≤ 2*A) (hA:A < s+1) :
    (x-A)^2 ≤ (s+1)^2:=by
  have h1:(x-A)^2 ≤ A^2:=by nlinarith
  nlinarith
abbrev norm_node_le {q R:ℕ} (hq:32768 ≤ q) (hq4div:4∣q) (hq4:q^4 < R)
    (hc1:1 ≤ cq q) (n:Node q R):‖emb (cq q) hc1 (node q R n)‖ ≤ Tof q R:=by
  obtain ⟨hu,ht,hst,-⟩:=params hq hq4
  have hcR:4*(cq q:ℝ)=q:=by exact_mod_cast cq_four_mul hq4div
  have hu2:Real.sqrt q^2=q:=Real.sq_sqrt (Nat.cast_nonneg _)
  have hc:(cq q:ℝ)=Real.sqrt q^2/4:=by rw [hu2]; linarith
  have hi:((n.1:ℕ):ℝ) ≤ 2*(A0 q R:ℝ):=by
    have:=n.1.isLt; exact_mod_cast (by omega:(n.1:ℕ) ≤ 2*A0 q R)
  have hj:((n.2:ℕ):ℝ) ≤ 2*(B0 q R:ℝ):=by
    have:=n.2.isLt; exact_mod_cast (by omega:(n.2:ℕ) ≤ 2*B0 q R)
  have hA0:(A0 q R:ℝ) < Real.sqrt (R*Real.sqrt q)+1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hB0:(B0 q R:ℝ) < Real.sqrt (R/Real.sqrt q)+1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  rw [hst] at hA0
  have ha:=sq_sub_le (Nat.cast_nonneg _) hi hA0
  have hb:=sq_sub_le (Nat.cast_nonneg _) hj hB0
  have key:((QuadraticAlgebra.norm (node q R n):ℤ):ℝ) ≤ Tof q R^2:=by
    rw [QuadraticAlgebra.norm_def]
    unfold Tof
    rw [hst]
    simp only [node]
    push_cast
    exact node_sq_le hu ht hc ha hb
  rw [← norm_emb_sq hc1] at key
  have hT0:0 ≤ Tof q R:=by unfold Tof; positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hT0 two_ne_zero).mp key
noncomputable def rowBound (q R:ℕ) (i:Row R):ℝ :=
  Tof q R^((i.1:ℕ)+(i.2:ℕ))*((R:ℝ)/Tof q R)^Jof R
abbrev entry_real_le {R T e:ℝ} {r s k J Rn:ℕ} (hRn:(Rn:ℝ)=R) (hT1:1 ≤ T)
    (hRT:1 ≤ R/T) (he0:0 ≤ e) (he:e ≤ T) (hr:r < Rn) (hk:k ≤ J) :
    ((r.descFactorial k:ℕ):ℝ)*e^(r-k)*e^s ≤ T^(r+s)*(R/T)^J:=by
  have hT0:0 < T:=by linarith
  have hR0:0 ≤ R:=by
    have:=(le_div_iff₀ hT0).mp hRT
    linarith
  by_cases hkr:k ≤ r
  · have hd:((r.descFactorial k:ℕ):ℝ) ≤ R^k:=by
      have h1:r.descFactorial k ≤ r^k:=Nat.descFactorial_le_pow r k
      have h2:r^k ≤ Rn^k:=Nat.pow_le_pow_left hr.le k
      rw [← hRn]; exact_mod_cast h1.trans h2
    have hRk:R^k=(R/T)^k*T^k:=by
      rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hT0.ne')]
    have hpow:T^(r-k)*T^k=T^r:=by
      rw [← pow_add,Nat.sub_add_cancel hkr]
    calc ((r.descFactorial k:ℕ):ℝ)*e^(r-k)*e^s
        ≤ R^k*T^(r-k)*T^s:=by
          have h1:=pow_le_pow_left₀ he0 he (r-k)
          have h2:=pow_le_pow_left₀ he0 he s
          have h3:0 ≤ R^k:=pow_nonneg hR0 k
          have h4:0 ≤ T^(r-k):=by positivity
          exact mul_le_mul (mul_le_mul hd h1 (by positivity) h3) h2 (by positivity)
            (mul_nonneg h3 h4)
      _ = (R/T)^k*(T^(r-k)*T^k)*T^s:=by rw [hRk]; ring
      _ = (R/T)^k*T^(r+s):=by rw [hpow,pow_add]; ring
      _ ≤ (R/T)^J*T^(r+s):=by
          gcongr
      _ = T^(r+s)*(R/T)^J:=by ring
  · have hd:r.descFactorial k=0:=Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hd]
    have:0 ≤ T^(r+s)*(R/T)^J:=by positivity
    simpa using this
abbrev norm_entry_le {q R:ℕ} (hq:32768 ≤ q) (hq4div:4∣q) (hq4:q^4 < R)
    (hc1:1 ≤ cq q) (f:Row R → Col q R) (i j:Row R) :
    ‖emb (cq q) hc1 (M q R i (f j))‖ ≤ rowBound q R i:=by
  have hT1:=one_le_Tof hq hq4
  have hTR:=Tof_le hq hq4
  have hRT:1 ≤ (R:ℝ)/Tof q R:=by rw [le_div_iff₀ (by linarith)]; linarith
  have he:=norm_node_le hq hq4div hq4 hc1 (f j).1
  unfold M rowBound
  rw [map_mul,map_mul,map_pow,map_pow,map_natCast,norm_mul,norm_mul,norm_pow,norm_pow,
    norm_emb_star,Complex.norm_natCast]
  exact entry_real_le rfl hT1 hRT (norm_nonneg _) he i.1.isLt ((f j).2.isLt).le
abbrev norm_minor_le {q R:ℕ} (hq:32768 ≤ q) (hq4div:4∣q) (hq4:q^4 < R)
    (hc1:1 ≤ cq q) (f:Row R → Col q R) :
    ‖emb (cq q) hc1 (minor q R f)‖ ≤
      ((R*Sof R).factorial:ℝ) * ∏ i,rowBound q R i:=by
  have h:=norm_det_le_factorial_mul_prod
    ((emb (cq q) hc1:OK (cq q) →+* ℂ).mapMatrix ((M q R).submatrix id f)) (rowBound q R)
    (fun i j => norm_entry_le hq hq4div hq4 hc1 f i j)
  have hcard:Fintype.card (Row R)=R*Sof R:=by simp [Row]
  rw [hcard,← RingHom.map_det] at h
  exact h
abbrev log_rowBound {q R:ℕ} (hq:32768 ≤ q) (hq4:q^4 < R) (i:Row R) :
    Real.log (rowBound q R i)=(((i.1:ℕ)+(i.2:ℕ):ℕ):ℝ)*Real.log (Tof q R) +
      (Jof R:ℝ)*(Real.log R-Real.log (Tof q R)):=by
  have hT0:0 < Tof q R:=by linarith [one_le_Tof hq hq4]
  have hR0:(0:ℝ) < R:=by linarith [Tof_le hq hq4]
  unfold rowBound
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    Real.log_div hR0.ne' hT0.ne']
abbrev one_le_rowBound {q R:ℕ} (hq:32768 ≤ q) (hq4:q^4 < R) (i:Row R) :
    1 ≤ rowBound q R i:=by
  have hT1:=one_le_Tof hq hq4
  have hTR:=Tof_le hq hq4
  have hRT:1 ≤ (R:ℝ)/Tof q R:=by rw [le_div_iff₀ (by linarith)]; linarith
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT1) (one_le_pow₀ hRT)
abbrev log_Delta_le {q R:ℕ} (hq:32768 ≤ q) (hq4div:4∣q) (hq4:q^4 < R)
    (f:Row R → Col q R) :
    Real.log (Delta q R f) ≤
      2*(Real.log ((R*Sof R).factorial:ℝ) + ∑ i,Real.log (rowBound q R i)):=by
  have hc1:1 ≤ cq q:=by have:=cq_four_mul hq4div; omega
  have hD:=norm_minor_le hq hq4div hq4 hc1 f
  have hb1:=one_le_rowBound hq hq4
  have hprod1:1 ≤ ∏ i,rowBound q R i:=by
    exact Finset.one_le_prod (fun i _ => hb1 i)
  have hfac1:(1:ℝ) ≤ ((R*Sof R).factorial:ℝ):=by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hP1:=one_le_mul_of_one_le_of_one_le hfac1 hprod1
  have hlogP:Real.log (((R*Sof R).factorial:ℝ) * ∏ i,rowBound q R i) =
      Real.log ((R*Sof R).factorial:ℝ) + ∑ i,Real.log (rowBound q R i):=by
    rw [Real.log_mul (by positivity) (by linarith),
      Real.log_prod (fun i _ => (by linarith [hb1 i]:rowBound q R i ≠ 0))]
  rw [← hlogP]
  have hDelta:Delta q R f = ‖emb (cq q) hc1 (minor q R f)‖^2:=by
    rw [norm_emb_sq]; rfl
  have hle:Delta q R f ≤ (((R*Sof R).factorial:ℝ) * ∏ i,rowBound q R i)^2:=by
    rw [hDelta]; exact pow_le_pow_left₀ (norm_nonneg _) hD 2
  rcases (show (0:ℝ) ≤ Delta q R f by rw [hDelta]; positivity).eq_or_lt with h0 | h0
  · rw [← h0,Real.log_zero]
    have:=Real.log_nonneg hP1
    linarith
  · calc Real.log (Delta q R f)
        ≤ Real.log ((((R*Sof R).factorial:ℝ) * ∏ i,rowBound q R i)^2) :=
          Real.log_le_log h0 hle
      _ = 2*Real.log (((R*Sof R).factorial:ℝ) * ∏ i,rowBound q R i):=by
          rw [Real.log_pow]; norm_num
abbrev final_arith {R S J lR lT lN sm lF lB Y l2 lq:ℝ} (hR:0 < R) (hS:0 < S)
    (hS12:S*12 ≤ R) (hJ48:J*48 ≤ R+47) (hlT0:0 ≤ lT) (hlTR:lT ≤ lR)
    (hlN:lN ≤ 2*lR) (hsm:2*sm ≤ R*S*(R+S)) (hlF:lF ≤ R*S*lN)
    (hlB:lB=sm*lT+R*S*(J*(lR-lT)))
    (hY:Y ≤ 2*(lF+lB)) (hlT:lT=l2+lR/2+lq/4) :
    Y/(R^2*S) ≤ 9/16*lR+25/96*lq+25/24*l2+6*lR/R:=by
  rw [div_le_iff₀ (by positivity)]
  have hRS0:0 ≤ R*S:=by positivity
  have pa:2*lF ≤ 4*(R*S*lR):=by nlinarith
  have pb:2*sm*lT ≤ 13/12*(R^2*S*lT):=by
    have h1:=mul_le_mul_of_nonneg_right hsm hlT0
    have h2:R*S*(R+S) ≤ 13/12*(R^2*S):=by nlinarith
    have h3:=mul_le_mul_of_nonneg_right h2 hlT0
    linarith
  have pc:2*(R*S*(J*(lR-lT))) ≤ R^2*S*(lR-lT)/24+2*(R*S*lR):=by
    have hd:0 ≤ lR-lT:=by linarith
    have h1:J ≤ R/48+1:=by linarith
    have h2:0 ≤ R*S*(lR-lT):=mul_nonneg hRS0 hd
    have h3:0 ≤ R*S*lT:=mul_nonneg hRS0 hlT0
    have h4:=mul_le_mul_of_nonneg_left h1 h2
    nlinarith
  have hrhs:(9/16*lR+25/96*lq+25/24*l2+6*lR/R)*(R^2*S) =
      R^2*S*(25/24*lT+lR/24)+6*(R*S*lR):=by
    rw [hlT]; field_simp; ring
  rw [hrhs,hlB] at *
  nlinarith
abbrev sizeBound:A004432Det.SizeBound:=by
  intro q R hq _hRp _hRi hq4 _hR5 f _hf
  have hq0:=hq.large
  have hq4div:=hq.four
  have hT1:=one_le_Tof hq0 hq4
  have hTR:=Tof_le hq0 hq4
  have hR0:(0:ℝ) < R:=by linarith
  have hS1:1 ≤ Sof R:=by
    have h:(12:ℝ) ≤ R:=by
      obtain ⟨hu,-,-,hRu⟩:=params hq0 hq4
      linarith
    have:12 ≤ R:=by exact_mod_cast h
    unfold Sof; omega
  have hSpos:(0:ℝ) < Sof R:=by exact_mod_cast hS1
  have hS12:(Sof R:ℝ)*12 ≤ R:=by exact_mod_cast Nat.div_mul_le_self R 12
  have hJ48:(Jof R:ℝ)*48 ≤ R+47:=by
    have:(R+47)/48*48 ≤ R+47:=Nat.div_mul_le_self _ _
    exact_mod_cast this
  have hNR:((R*Sof R:ℕ):ℝ)=R*Sof R:=by push_cast; ring
  have hNpos:(0:ℝ) < ((R*Sof R:ℕ):ℝ):=by rw [hNR]; positivity
  have hlogfac:Real.log ((R*Sof R).factorial:ℝ) ≤
      (R:ℝ)*Sof R*Real.log ((R*Sof R:ℕ):ℝ):=by
    have h:((R*Sof R).factorial:ℝ) ≤ ((R*Sof R:ℕ):ℝ)^(R*Sof R):=by
      exact_mod_cast Nat.factorial_le_pow _
    calc Real.log ((R*Sof R).factorial:ℝ)
        ≤ Real.log (((R*Sof R:ℕ):ℝ)^(R*Sof R)):=Real.log_le_log (by positivity) h
      _ = (R:ℝ)*Sof R*Real.log ((R*Sof R:ℕ):ℝ):=by
          rw [Real.log_pow,hNR]
  have hlN:Real.log ((R*Sof R:ℕ):ℝ) ≤ 2*Real.log R:=by
    have h:((R*Sof R:ℕ):ℝ) ≤ (R:ℝ)^2:=by
      rw [hNR]
      have:(Sof R:ℝ) ≤ R:=by linarith
      nlinarith
    calc Real.log ((R*Sof R:ℕ):ℝ) ≤ Real.log ((R:ℝ)^2):=Real.log_le_log hNpos h
      _ = 2*Real.log R:=by rw [Real.log_pow]; norm_num
  have hsumb:∑ i:Row R,Real.log (rowBound q R i) =
      ((∑ i:Row R,((i.1:ℕ)+(i.2:ℕ)):ℕ):ℝ)*Real.log (Tof q R) +
        (R:ℝ)*Sof R*((Jof R:ℝ)*(Real.log R-Real.log (Tof q R))):=by
    simp only [log_rowBound hq0 hq4,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul]
    simp [Row,Finset.sum_add_distrib]
    ring
  have hsum2:2*((∑ i:Row R,((i.1:ℕ)+(i.2:ℕ)):ℕ):ℝ) ≤
      (R:ℝ)*Sof R*(R+Sof R):=by
    exact_mod_cast two_mul_sum_le R (Sof R)
  exact final_arith hR0 hSpos hS12 hJ48 (Real.log_nonneg hT1)
    (Real.log_le_log (by linarith) hTR) hlN hsum2 hlogfac hsumb (log_Delta_le hq0 hq4div hq4 f)
    (log_Tof hq0 hq4)
end A004432Det.Size
end
section
open Matrix
namespace A004432Det.Divisibility
abbrev det_eq_one_of_fst_unitriangular {K:Type*} [CommRing K] {R S:ℕ}
    (U:Matrix (Fin R × Fin S) (Fin R × Fin S) K) (hdiag:∀ i,U i i=1)
    (hlow:∀ i j,i ≠ j → ¬ (j.1 < i.1) → U i j=0):U.det=1:=by
  classical
  let e:Fin R × Fin S ≃ Lex (Fin R × Fin S):=toLex
  rw [← det_reindex_self e U]
  have htri:(reindex e e U).IsLowerTriangular:=by
    intro i j hij
    have hij':i < j:=hij
    simp only [reindex_apply,submatrix_apply]
    apply hlow
    · intro h
      exact (ne_of_lt hij') (e.symm.injective h)
    · intro h
      have h1:(ofLex j).1 < (ofLex i).1:=h
      rcases Prod.Lex.lt_iff.mp hij' with h2 | ⟨h2,-⟩
      · exact absurd (h1.trans h2) (lt_irrefl _)
      · exact absurd (h2 ▸ h1) (lt_irrefl _)
  rw [det_of_isLowerTriangular _ htri]
  refine Finset.prod_eq_one fun i _ => ?_
  simp only [reindex_apply,submatrix_apply]
  exact hdiag _
abbrev det_submatrix_mul_of_fst_unitriangular {K:Type*} [CommRing K] {R S:ℕ} {ι:Type*}
    (U:Matrix (Fin R × Fin S) (Fin R × Fin S) K) (hdiag:∀ i,U i i=1)
    (hlow:∀ i j,i ≠ j → ¬ (j.1 < i.1) → U i j=0)
    (M:Matrix (Fin R × Fin S) ι K) (f:Fin R × Fin S → ι) :
    ((U*M).submatrix id f).det=(M.submatrix id f).det:=by
  have h:(U*M).submatrix id f=U*M.submatrix id f:=by
    ext i j
    simp [Matrix.mul_apply]
  rw [h,det_mul,det_eq_one_of_fst_unitriangular U hdiag hlow,one_mul]
abbrev pow_sum_dvd_det {K:Type*} [CommRing K] {m:Type*} [Fintype m] [DecidableEq m]
    (A:Matrix m m K) (x:K) (e:m → ℕ) (h:∀ i j,x^e i∣A i j) :
    x^(∑ i,e i)∣A.det:=by
  rw [det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  rw [Units.smul_def,zsmul_eq_mul]
  apply Dvd.dvd.mul_left
  rw [← Equiv.sum_comp σ e,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => h (σ i) i
end A004432Det.Divisibility
end
section
open Polynomial QuadraticAlgebra Finset
namespace A004432Det.Divisibility
section poly
variable {K:Type*} [CommRing K]
abbrev iterate_derivative_add' (k:ℕ) (a b:K[X]) :
    derivative^[k] (a+b)=derivative^[k] a+derivative^[k] b:=by
  simp_rw [← Module.End.pow_apply,map_add]
abbrev pow_dvd_eval_iterate_derivative (p:ℕ) {z t:K} (hz:(p:K)∣z^p-t) :
    ∀ (h k:ℕ) (G:K[X]),(p:K)^h∣(derivative^[k] (G*(X^p-C t)^h)).eval z:=by
  intro h
  induction h with
  | zero => intro k G; simp
  | succ h ih =>
    intro k
    induction k with
    | zero =>
      intro G
      simp only [Function.iterate_zero,id_eq,eval_mul,eval_pow,eval_sub,eval_X,eval_C]
      exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hz _) _
    | succ k ihk =>
      intro G
      have hd:derivative (G*(X^p-C t)^(h+1)) =
          derivative G*(X^p-C t)^(h+1) +
            C (p:K)*((G*C ((h+1:ℕ):K)*X^(p-1))*(X^p-C t)^h):=by
        rw [derivative_mul,derivative_pow,derivative_sub,derivative_X_pow,derivative_C,
          Nat.add_one_sub_one]
        ring
      rw [Function.iterate_succ_apply,hd,iterate_derivative_add',iterate_derivative_C_mul,
        eval_add,eval_mul,eval_C]
      exact dvd_add (ihk _) (by rw [pow_succ']; exact mul_dvd_mul_left _ (ih k _))
abbrev expand_row (p r s h:ℕ) (hph:p*h ≤ r) (t:K) :
    C (t^s)*X^(r-p*h)*(X^p-C t)^h =
      ∑ i∈range (h+1),C ((-1)^i*(h.choose i:K)*t^(s+i))*X^(r-p*i):=by
  rw [show (X^p-C t:K[X]) = -C t+X^p by ring,add_pow,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hih:i ≤ h:=Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hpi:p*i ≤ p*h:=Nat.mul_le_mul_left p hih
  have hsplit:r-p*i=(r-p*h)+p*(h-i):=by
    rw [Nat.mul_sub]
    generalize p*i=a at *
    generalize p*h=b at *
    omega
  rw [hsplit]
  simp only [map_mul,map_pow,map_neg,map_one,map_natCast,pow_add,pow_mul]
  ring
abbrev eval_iterate_derivative_row (p r s h k:ℕ) (hph:p*h ≤ r) (z t:K) :
    (derivative^[k] (C (t^s)*X^(r-p*h)*(X^p-C t)^h)).eval z =
      ∑ i ∈ range (h+1),(-1)^i*(h.choose i:K) *
        (((r-p*i).descFactorial k:ℕ)*z^(r-p*i-k)*t^(s+i)):=by
  rw [expand_row p r s h hph,iterate_derivative_sum,eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [iterate_derivative_C_mul,iterate_derivative_X_pow_eq_natCast_mul,eval_mul,eval_C,
    eval_mul,eval_natCast,eval_pow,eval_X]
  ring
end poly
def hgt (p S r s:ℕ):ℕ:=min (r/p) (S-1-s)
abbrev mul_hgt_le (p S r s:ℕ):p*hgt p S r s ≤ r :=
  (Nat.mul_le_mul_left p (min_le_left _ _)).trans (Nat.mul_div_le r p)
def Umat (K:Type*) [CommRing K] (R S p:ℕ):Matrix (Fin R × Fin S) (Fin R × Fin S) K :=
  fun a b =>
    if (a.2:ℕ) ≤ b.2∧(b.2:ℕ)-a.2 ≤ hgt p S a.1 a.2∧(b.1:ℕ)+p*((b.2:ℕ)-a.2)=a.1
    then (-1)^((b.2:ℕ)-a.2)*((hgt p S a.1 a.2).choose ((b.2:ℕ)-a.2):K) else 0
abbrev Umat_diag (K:Type*) [CommRing K] (R S p:ℕ) (a:Fin R × Fin S) :
    Umat K R S p a a=1:=by
  simp [Umat]
abbrev Umat_low (K:Type*) [CommRing K] (R S p:ℕ) (hp:0 < p) (a b:Fin R × Fin S)
    (hab:a ≠ b) (hlt:¬ (b.1 < a.1)):Umat K R S p a b=0:=by
  unfold Umat
  rw [if_neg]
  rintro ⟨h1,-,h3⟩
  rcases Nat.eq_zero_or_pos ((b.2:ℕ)-a.2) with h0 | h0
  · apply hab
    rw [h0,mul_zero,add_zero] at h3
    exact Prod.ext (Fin.ext h3.symm) (Fin.ext (by omega))
  · apply hlt
    have:0 < p*((b.2:ℕ)-a.2):=Nat.mul_pos hp h0
    show (b.1:ℕ) < a.1
    omega
variable (q R:ℕ)
noncomputable def Mtil (p:ℕ):Matrix (Row R) (Col q R) (OK (cq q)):=fun rs zk =>
  (derivative^[zk.2] (C (star (node q R zk.1)^(rs.2:ℕ)) *
      X^((rs.1:ℕ)-p*hgt p (Sof R) rs.1 rs.2) *
      (X^p-C (star (node q R zk.1)))^hgt p (Sof R) rs.1 rs.2)).eval (node q R zk.1)
abbrev sum_fst_Umat_mul (p:ℕ) (rs:Row R) (zk:Col q R) (y:Fin (Sof R)) :
    ∑ x : Fin R,Umat (OK (cq q)) R (Sof R) p rs (x,y)*M q R (x,y) zk =
      if (rs.2:ℕ) ≤ y∧(y:ℕ)-rs.2 ≤ hgt p (Sof R) rs.1 rs.2 then
        (-1) ^ ((y:ℕ)-rs.2)*((hgt p (Sof R) rs.1 rs.2).choose ((y:ℕ)-rs.2):OK (cq q)) *
          ((((rs.1:ℕ)-p*((y:ℕ)-rs.2)).descFactorial zk.2:ℕ) *
            node q R zk.1^((rs.1:ℕ)-p*((y:ℕ)-rs.2)-zk.2) *
            star (node q R zk.1)^(y:ℕ))
      else 0:=by
  obtain ⟨r,s⟩:=rs
  set h:=hgt p (Sof R) r s
  split_ifs with hc
  · have hle:p*((y:ℕ)-s) ≤ r :=
      (Nat.mul_le_mul_left p hc.2).trans (mul_hgt_le p (Sof R) r s)
    have hlt:(r:ℕ)-p*((y:ℕ)-s) < R:=by omega
    rw [sum_eq_single ⟨(r:ℕ)-p*((y:ℕ)-s),hlt⟩]
    · rw [Umat,if_pos ⟨hc.1,hc.2,by simp only; omega⟩]
      rfl
    · intro x _ hx
      rw [Umat,if_neg,zero_mul]
      rintro ⟨-,-,h3⟩
      apply hx
      ext
      simp only at h3 ⊢
      omega
    · simp
  · refine sum_eq_zero fun x _ => ?_
    rw [Umat,if_neg (fun h' => hc ⟨h'.1,h'.2.1⟩),zero_mul]
abbrev Umat_mul_M (p:ℕ):Umat (OK (cq q)) R (Sof R) p*M q R=Mtil q R p:=by
  refine Matrix.ext fun rs zk => ?_
  obtain ⟨r,s⟩:=rs
  set h:=hgt p (Sof R) r s with hh
  rw [Matrix.mul_apply,Fintype.sum_prod_type,sum_comm]
  simp_rw [sum_fst_Umat_mul q R p (r,s) zk]
  rw [Mtil,eval_iterate_derivative_row p r s h zk.2 (mul_hgt_le p (Sof R) r s)]
  set F:ℕ → OK (cq q):=fun y =>
    if (s : ℕ) ≤ y∧y-s ≤ h then
      (-1) ^ (y-s)*(h.choose (y-s):OK (cq q)) *
        ((((r:ℕ)-p*(y-s)).descFactorial zk.2:ℕ) *
          node q R zk.1^((r:ℕ)-p*(y-s)-zk.2)*star (node q R zk.1)^y)
    else 0 with hF
  have hS:(s:ℕ)+(h+1) ≤ Sof R:=by
    have:h ≤ Sof R-1-s:=min_le_right _ _
    have:=s.isLt
    omega
  refine (Fin.sum_univ_eq_sum_range F (Sof R)).trans ?_
  have hsub:Ico (s:ℕ) (s+(h+1)) ⊆ range (Sof R):=by
    intro y hy
    simp only [mem_Ico] at hy
    simp only [mem_range]
    omega
  rw [← sum_subset hsub]
  · rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
    refine sum_congr rfl fun i hi => ?_
    have hi':i ≤ h:=Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [hF]
    simp only [Nat.add_sub_cancel_left,le_add_iff_nonneg_right,zero_le,true_and,hi',if_true]
  · intro y _ hy
    simp only [mem_Ico,not_and,not_lt] at hy
    rw [hF]
    simp only
    rw [if_neg]
    rintro ⟨h1,h2⟩
    have:=hy h1
    omega
abbrev minor_eq_det_Mtil {p:ℕ} (hp:0 < p) (f:Row R → Col q R) :
    minor q R f=((Mtil q R p).submatrix id f).det:=by
  rw [minor,← Umat_mul_M q R p,det_submatrix_mul_of_fst_unitriangular _ (Umat_diag _ _ _ p)
    (Umat_low _ _ _ p hp)]
abbrev pow_dvd_minor {p:ℕ} (hp:p.Prime) (hi:IsInert (cq q) p) (f:Row R → Col q R) :
    (p:OK (cq q))^(∑ i:Row R,hgt p (Sof R) i.1 i.2)∣minor q R f:=by
  classical
  rw [minor_eq_det_Mtil q R hp.pos]
  refine pow_sum_dvd_det _ _ (fun i:Row R => hgt p (Sof R) i.1 i.2) fun i j => ?_
  exact pow_dvd_eval_iterate_derivative p (frobenius_dvd hp hi _) _ _ _
abbrev pow_two_mul_dvd_norm_minor {p:ℕ} (hp:p.Prime) (hi:IsInert (cq q) p)
    (f:Row R → Col q R) :
    (p:ℤ)^(2 * ∑ i:Row R,hgt p (Sof R) i.1 i.2)∣QuadraticAlgebra.norm (minor q R f):=by
  obtain ⟨y,hy⟩:=pow_dvd_minor q R hp hi f
  rw [hy,map_mul,map_pow,QuadraticAlgebra.norm_natCast,← pow_mul]
  exact dvd_mul_right _ _
end A004432Det.Divisibility
end
section
open Finset
namespace A004432Det.Divisibility
abbrev two_mul_sum_range_id_real (n:ℕ):2 * ∑ j∈range n,(j:ℝ)=n*((n:ℝ)-1):=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    ring
abbrev two_mul_sum_min_ge (k S:ℕ) :
    2*(S:ℝ)*k-(k:ℝ)^2-k ≤ 2 * ∑ j∈range S,((min k j:ℕ):ℝ):=by
  rcases le_total S k with hSk | hkS
  · have:∑ j∈range S,((min k j:ℕ):ℝ) = ∑ j∈range S,(j:ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_right (by have:=mem_range.mp hj; omega)]
    rw [this,two_mul_sum_range_id_real]
    have:(S:ℝ) ≤ k:=by exact_mod_cast hSk
    nlinarith
  · rw [← sum_range_add_sum_Ico _ hkS]
    have h1:∑ j∈range k,((min k j:ℕ):ℝ) = ∑ j∈range k,(j:ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_right (by have:=mem_range.mp hj; omega)]
    have h2:∑ j∈Ico k S,((min k j:ℕ):ℝ) = ∑ j∈Ico k S,(k:ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_left (mem_Ico.mp hj).1]
    rw [h1,h2,mul_add,two_mul_sum_range_id_real,sum_const,Nat.card_Ico,nsmul_eq_mul,
      Nat.cast_sub hkS]
    ring_nf
    exact le_refl _
abbrev floor_sum_ge (p:ℕ) (hp:0 < p) (R:ℕ) :
    (R:ℝ)*((R:ℝ)-p) ≤ 2*p * ∑ r∈range R,((r/p:ℕ):ℝ):=by
  induction R using Nat.strong_induction_on with
  | _ R ih =>
    rcases lt_or_ge R p with hRp | hRp
    · have h0:0 ≤ ∑ r∈range R,((r/p:ℕ):ℝ):=sum_nonneg fun _ _ => Nat.cast_nonneg _
      have:((R:ℝ)-p) < 0:=by
        have:(R:ℝ) < p:=by exact_mod_cast hRp
        linarith
      have hR0:(0:ℝ) ≤ R:=Nat.cast_nonneg _
      have hp0:(0:ℝ) ≤ p:=Nat.cast_nonneg _
      nlinarith
    · obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le hRp
      have hm:m < p+m:=by omega
      have ihm:=ih m hm
      rw [sum_range_add]
      have hzero:∑ x∈range p,((x/p:ℕ):ℝ)=0 :=
        sum_eq_zero fun x hx => by rw [Nat.div_eq_of_lt (mem_range.mp hx),Nat.cast_zero]
      have hstep:∀ x:ℕ,(((p+x)/p:ℕ):ℝ)=((x/p:ℕ):ℝ)+1:=fun x => by
        rw [add_comm p x,Nat.add_div_right x hp,Nat.cast_add,Nat.cast_one]
      rw [hzero,sum_congr rfl fun x _ => hstep x,sum_add_distrib,sum_const,card_range,
        nsmul_eq_mul,mul_one,Nat.cast_add]
      nlinarith
abbrev sum_range_sq_le (R:ℕ):∑ r∈range R,((r:ℝ))^2 ≤ (R:ℝ)^3/3:=by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    push_cast
    have:(0:ℝ) ≤ R:=Nat.cast_nonneg _
    nlinarith
abbrev sum_range_le (R:ℕ):∑ r∈range R,(r:ℝ) ≤ (R:ℝ)^2/2:=by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    push_cast
    have:(0:ℝ) ≤ R:=Nat.cast_nonneg _
    nlinarith
abbrev two_mul_sum_hgt_ge (p R S:ℕ) (hp:0 < p) :
    (S : ℝ)*R*(R-p)/p-(R:ℝ)^3/(3*p^2)-(R:ℝ)^2/(2*p) ≤
      2 * ∑ i:Fin R × Fin S,(hgt p S i.1 i.2:ℝ):=by
  have hp':(0:ℝ) < p:=by exact_mod_cast hp
  have hrow:∀ r:Fin R,∑ s:Fin S,(hgt p S r s:ℝ) =
      ((∑ j∈range S,min ((r:ℕ)/p) j:ℕ):ℝ):=by
    intro r
    rw [← Nat.cast_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun s => hgt p S r s) S]
    exact sum_range_reflect (fun j => min ((r:ℕ)/p) j) S
  have hper:∀ r:ℕ,2*(S:ℝ)*((r/p:ℕ):ℝ)-((r:ℝ)/p)^2-(r:ℝ)/p ≤
      2*((∑ j∈range S,min (r/p) j:ℕ):ℝ):=by
    intro r
    have hk0:(0:ℝ) ≤ ((r/p:ℕ):ℝ):=Nat.cast_nonneg _
    have hk:((r/p:ℕ):ℝ) ≤ (r:ℝ)/p:=Nat.cast_div_le
    generalize r/p=k at hk hk0 ⊢
    have h1:=two_mul_sum_min_ge k S
    rw [Nat.cast_sum]
    nlinarith
  rw [Fintype.sum_prod_type]
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (fun r => ((∑ j∈range S,min (r/p) j:ℕ):ℝ)) R]
  have hfl:(R:ℝ)*(R-p) ≤ 2*p * ∑ r∈range R,((r/p:ℕ):ℝ) :=
    floor_sum_ge p hp R
  have hsum:=sum_le_sum fun r (_:r∈range R) => hper r
  rw [← mul_sum] at hsum
  have e1:∑ r∈range R,(2*(S:ℝ)*((r/p:ℕ):ℝ)-((r:ℝ)/p)^2-(r:ℝ)/p) =
      2 * S * ∑ r∈range R,((r/p:ℕ):ℝ)-(∑ r∈range R,(r:ℝ)^2)/p^2 -
        (∑ r∈range R,(r:ℝ))/p:=by
    rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_div,sum_div]
    simp only [div_pow]
  rw [e1] at hsum
  have a1:(S:ℝ)*R*(R-p)/p ≤ 2*S * ∑ r∈range R,((r/p:ℕ):ℝ):=by
    rw [div_le_iff₀ hp']
    have:(0:ℝ) ≤ S:=Nat.cast_nonneg _
    nlinarith
  have a2:(∑ r∈range R,(r:ℝ)^2)/p^2 ≤ (R:ℝ)^3/(3*p^2):=by
    rw [show (R:ℝ)^3/(3*p^2)=(R:ℝ)^3/3/p^2 by ring]
    exact div_le_div_of_nonneg_right (sum_range_sq_le R) (by positivity)
  have a3:(∑ r∈range R,(r:ℝ))/p ≤ (R:ℝ)^2/(2*p):=by
    rw [show (R:ℝ)^2/(2*p)=(R:ℝ)^2/2/p by ring]
    exact div_le_div_of_nonneg_right (sum_range_le R) hp'.le
  linarith
end A004432Det.Divisibility
end
section
namespace A004432Det.Primes
open Real
abbrev log_four_eq:log 4=2*log 2:=by
  rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
  norm_num
abbrev log_four_lt_three_halves:log 4 < 3/2:=by
  rw [log_four_eq]
  linarith [log_two_lt_d9]
abbrev log_three_lt:log 3 < 5/3*log 2:=by
  have h:log ((3:ℝ)^3) < log ((2:ℝ)^5) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow,Real.log_pow] at h
  push_cast at h
  linarith
abbrev log_five_lt:log 5 < 7/3*log 2:=by
  have h:log ((5:ℝ)^3) < log ((2:ℝ)^7) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow,Real.log_pow] at h
  push_cast at h
  linarith
abbrev three_halves_lt_log_seven:3/2 < log 7:=by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h3:exp 3 < 49:=by
    have he:exp 3=exp 1^3:=by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he]
    have h1:=exp_one_lt_d9
    have h0:=(exp_pos 1).le
    calc exp 1^3 < (2.7182818286:ℝ)^3:=by gcongr
      _ < 49:=by norm_num
  have hsq:exp (3/2)^2=exp 3:=by
    rw [← Real.exp_nat_mul]
    norm_num
  nlinarith [exp_pos (3/2)]
end A004432Det.Primes
end
section
namespace A004432Det.Primes
open Real Finset
abbrev theta_lt_three_halves_mul {x:ℝ} (hx:0 < x):Chebyshev.theta x < 3/2*x :=
  (Chebyshev.theta_le_log4_mul_x hx.le).trans_lt
    (mul_lt_mul_of_pos_right log_four_lt_three_halves hx)
abbrev sum_log_le_theta {s:Finset ℕ} {n:ℕ} (hs:s ⊆ Nat.primesLE n) :
    ∑ p∈s,log (p:ℝ) ≤ Chebyshev.theta n:=by
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  exact sum_le_sum_of_subset_of_nonneg hs fun p _ _ => log_natCast_nonneg p
abbrev sum_log_lt_three_halves_mul {s:Finset ℕ} {n:ℕ} (hs:s ⊆ Nat.primesLE n)
    (hn:0 < n):∑ p∈s,log (p:ℝ) < 3/2*n :=
  (sum_log_le_theta hs).trans_lt (theta_lt_three_halves_mul (by exact_mod_cast hn))
end A004432Det.Primes
end
section
namespace A004432Det.Primes
open Real Finset
noncomputable def sumLogDivSqBound:ℝ :=
  log 2/4+log 3/9+log 5/25+(log 5+1)/10
abbrev sumLogDivSqBound_lt:sumLogDivSqBound < 2/3:=by
  unfold sumLogDivSqBound
  linarith [log_three_lt,log_five_lt,log_two_lt_d9]
abbrev two_mul_log_div_sq_le {n:ℝ} (hn:7 ≤ n) :
    2*(log n/n^2) ≤ (log (n-2)+1)/(n-2)-(log n+1)/n:=by
  have ha:0 < n-2:=by linarith
  have hn0:0 < n:=by linarith
  have h1:(n-2)*log n-2 ≤ (n-2)*log (n-2):=by
    have h:=Real.log_le_sub_one_of_pos (div_pos hn0 ha)
    rw [Real.log_div hn0.ne' ha.ne'] at h
    have h':n/(n-2)-1=2/(n-2):=by field_simp; ring
    rw [h'] at h
    have h'':=mul_le_mul_of_nonneg_left h ha.le
    rw [mul_div_cancel₀ _ ha.ne'] at h''
    nlinarith
  have hl:3/2 ≤ log n :=
    (three_halves_lt_log_seven.trans_le (Real.log_le_log (by norm_num) hn)).le
  have h2:n ≤ (n-2)*log n:=by nlinarith
  have key:(n-2)*((n-2)*(2*log n+(log n+1)*n)) ≤
      (n-2)*((log (n-2)+1)*n^2):=by
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg n)]
  have key':(n-2)*(2*log n+(log n+1)*n) ≤ (log (n-2)+1)*n^2 :=
    le_of_mul_le_mul_left key ha
  have hq:(2*log n+(log n+1)*n)/n^2 ≤ (log (n-2)+1)/(n-2):=by
    rw [div_le_div_iff₀ (by positivity) ha]
    linarith
  have he:(2*log n+(log n+1)*n)/n^2=2*(log n/n^2)+(log n+1)/n:=by
    field_simp
  linarith
abbrev sum_odd_tail_le (K:ℕ) :
    ∑ k ∈ range K,log ((2*k+7:ℕ):ℝ)/((2*k+7:ℕ):ℝ)^2 ≤
      (log 5+1)/10:=by
  set G:ℕ → ℝ:=fun k => (log ((2*k+5:ℕ):ℝ)+1)/((2*k+5:ℕ):ℝ) with hG
  have hstep:∀ k,2*(log ((2*k+7:ℕ):ℝ)/((2*k+7:ℕ):ℝ)^2) ≤
      G k-G (k+1):=by
    intro k
    have h7:(7:ℝ) ≤ ((2*k+7:ℕ):ℝ):=by push_cast; linarith [k.cast_nonneg (α:=ℝ)]
    have h:=two_mul_log_div_sq_le h7
    have e1:((2*k+7:ℕ):ℝ)-2=((2*k+5:ℕ):ℝ):=by push_cast; ring
    have e2:((2*(k+1)+5:ℕ):ℝ)=((2*k+7:ℕ):ℝ):=by push_cast; ring
    rw [e1] at h
    simp only [hG,e2]
    exact h
  have htel:=Finset.sum_range_sub' G K
  have hGK:0 ≤ G K:=by
    simp only [hG]
    have:(1:ℝ) ≤ ((2*K+5:ℕ):ℝ):=by push_cast; linarith [K.cast_nonneg (α:=ℝ)]
    exact div_nonneg (by linarith [Real.log_nonneg this]) (by linarith)
  have hG0:G 0=(log 5+1)/5:=by norm_num [hG]
  have hsum:=Finset.sum_le_sum fun k (_:k∈range K) => hstep k
  rw [← Finset.mul_sum,htel,hG0] at hsum
  linarith
abbrev sum_log_div_sq_le {s:Finset ℕ} (hs:∀ p∈s,p.Prime) :
    ∑ p∈s,log (p:ℝ)/(p:ℝ)^2 ≤ sumLogDivSqBound:=by
  set f:ℕ → ℝ:=fun p => log (p:ℝ)/(p:ℝ)^2 with hf
  have hf0:∀ p,0 ≤ f p:=fun p => div_nonneg (log_natCast_nonneg p) (sq_nonneg _)
  set K:=s.sup id+1
  set img:=(range K).image (fun k => 2*k+7)
  have hsub:s ⊆ {2,3,5} ∪ img:=by
    intro p hp
    have hpp:=hs p hp
    have hle:p ≤ s.sup id:=Finset.le_sup (f:=id) hp
    rcases hpp.eq_two_or_odd' with h2 | hodd
    · simp [h2]
    · by_cases h35:p=3∨p=5
      · rcases h35 with h | h <;> simp [h]
      · have h7:7 ≤ p:=by
          have h2le:=hpp.two_le
          obtain ⟨j,hj⟩:=hodd
          push Not at h35
          have h4:p ≠ 4:=by omega
          have h6:p ≠ 6:=by omega
          omega
        apply Finset.mem_union_right
        simp only [img,Finset.mem_image,Finset.mem_range]
        obtain ⟨j,hj⟩:=hodd
        refine ⟨(p-7)/2,by omega,by omega⟩
  have hdisj:Disjoint ({2,3,5}:Finset ℕ) img:=by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [img,Finset.mem_image] at hb
    obtain ⟨k,_,rfl⟩:=hb
    simp at ha
  have hinj:Set.InjOn (fun k => 2*k+7) (range K:Set ℕ):=by
    intro a _ b _ h
    simp only at h
    omega
  calc ∑ p∈s,f p ≤ ∑ p ∈ {2,3,5} ∪ img,f p :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hf0 p
    _ = ∑ p∈({2,3,5}:Finset ℕ),f p + ∑ p∈img,f p:=sum_union hdisj
    _ = (log 2/4+log 3/9+log 5/25) +
          ∑ k∈range K,log ((2*k+7:ℕ):ℝ)/((2*k+7:ℕ):ℝ)^2:=by
        rw [sum_image hinj]
        simp only [hf]
        norm_num
        ring
    _ ≤ (log 2/4+log 3/9+log 5/25)+(log 5+1)/10:=by
        linarith [sum_odd_tail_le K]
    _ = sumLogDivSqBound:=by unfold sumLogDivSqBound; ring
abbrev sum_log_div_sq_lt_two_thirds {s:Finset ℕ} (hs:∀ p∈s,p.Prime) :
    ∑ p∈s,log (p:ℝ)/(p:ℝ)^2 < 2/3 :=
  (sum_log_div_sq_le hs).trans_lt sumLogDivSqBound_lt
end A004432Det.Primes
end
section
open Finset Real
namespace A004432Det.Divisibility
abbrev norm_pos_of_ne_zero {c:ℕ} (hc:1 ≤ c) {z:OK c} (hz:z ≠ 0) :
    0 < QuadraticAlgebra.norm z:=by
  rw [QuadraticAlgebra.norm_def]
  have hc':(1:ℤ) ≤ c:=by exact_mod_cast hc
  rcases eq_or_ne z.im 0 with him | him
  · have hre:z.re ≠ 0:=by
      intro hre
      exact hz (QuadraticAlgebra.ext hre him)
    rw [him]
    simp only [mul_zero,sub_zero,add_zero]
    exact mul_self_pos.mpr hre
  · have h1:0 < z.im*z.im:=mul_self_pos.mpr him
    have hcpos:(0:ℤ) < c:=by omega
    nlinarith only [mul_pos hcpos h1,sq_nonneg z.re]
variable (q R:ℕ)
abbrev divisibility_of_subset (hq:AnalyticSetting q) (hq4:q^4 < R)
    (f:Row R → Col q R) (hf:minor q R f ≠ 0) (P:Finset ℕ) (hPR:P ⊆ Nat.primesLE R)
    (hPi:∀ p∈P,IsInert (cq q) p) :
    (∑ p∈P,Real.log p/p)-(∑ p∈P,Real.log p/p)/(2*Sof R)-79/18 ≤
      Real.log (Delta q R f)/((R:ℝ)^2*Sof R):=by
  classical
  have hPp:∀ p∈P,p.Prime:=fun p hp => Nat.prime_of_mem_primesLE (hPR hp)
  have hR:144 ≤ R:=by
    have h1:32768 ≤ q:=hq.large
    have:144 ≤ q^4:=le_trans (by norm_num) (Nat.pow_le_pow_left h1 4)
    omega
  have hS0:0 < Sof R:=by unfold Sof; omega
  have hS13:R ≤ 13*Sof R:=by unfold Sof; omega
  set S:=Sof R with hSdef
  set H:ℕ → ℕ:=fun p => ∑ i:Row R,hgt p (Sof R) i.1 i.2 with hH
  set N:=QuadraticAlgebra.norm (minor q R f) with hN
  have hc:1 ≤ cq q:=by unfold cq; have:=hq.large; omega
  have hNpos:0 < N:=norm_pos_of_ne_zero hc hf
  have hdvd:∏ p∈P,(p:ℤ)^(2*H p)∣N:=by
    refine Finset.prod_dvd_of_coprime ?_ fun p hp => pow_two_mul_dvd_norm_minor q R (hPp p hp)
      (hPi p hp) f
    intro p hp p' hp' hne
    exact (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hPp p hp) (hPp p' hp')).mpr hne)).pow
  have hle:∏ p∈P,(p:ℤ)^(2*H p) ≤ N:=Int.le_of_dvd hNpos hdvd
  have hpow:∀ p∈P,(0:ℝ) < (p:ℝ)^(2*H p):=fun p hp =>
    pow_pos (by exact_mod_cast (hPp p hp).pos) _
  have hlog:∑ p∈P,2*(H p:ℝ)*Real.log p ≤ Real.log (Delta q R f):=by
    have e:∑ p∈P,2*(H p:ℝ)*Real.log p=Real.log (∏ p∈P,(p:ℝ)^(2*H p)):=by
      rw [Real.log_prod (fun p hp => (hpow p hp).ne')]
      refine sum_congr rfl fun p _ => ?_
      rw [Real.log_pow]
      push_cast
      ring
    rw [e,Delta]
    refine Real.log_le_log (prod_pos hpow) ?_
    rw [← hN]
    exact_mod_cast hle
  have hR0:(0:ℝ) < R:=by exact_mod_cast (show 0 < R by omega)
  have hSr:(0:ℝ) < S:=by exact_mod_cast hS0
  have hterm:∀ p∈P,
      (S : ℝ)*R^2*(Real.log p/p)-S*R*Real.log p-(R:ℝ)^3/3*(Real.log p/p^2)
        - (R:ℝ)^2/2*(Real.log p/p) ≤ 2*(H p:ℝ)*Real.log p:=by
    intro p hp
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hPp p hp).pos
    have hlogp:0 ≤ Real.log p:=Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)
    have h13:=two_mul_sum_hgt_ge p R S (hPp p hp).pos
    have hHc:(H p:ℝ) = ∑ i:Fin R × Fin S,(hgt p S i.1 i.2:ℝ):=by
      rw [hH]
      push_cast
      rfl
    rw [← hHc] at h13
    have e : (S:ℝ)*R^2*(Real.log p/p)-S*R*Real.log p -
        (R:ℝ)^3/3*(Real.log p/p^2)-(R:ℝ)^2/2*(Real.log p/p) =
        ((S:ℝ)*R*(R-p)/p-(R:ℝ)^3/(3*p^2)-(R:ℝ)^2/(2*p)) *
          Real.log p:=by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right h13 hlogp
  have hsum:=sum_le_sum hterm
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,
    ← mul_sum] at hsum
  have hθ:∑ p∈P,Real.log p < 3/2*R :=
    A004432Det.Primes.sum_log_lt_three_halves_mul hPR (by omega)
  have hB:∑ p∈P,Real.log p/(p:ℝ)^2 < 2/3 :=
    A004432Det.Primes.sum_log_div_sq_lt_two_thirds hPp
  have hI:0 ≤ ∑ p∈P,Real.log p/p:=sum_nonneg fun p hp =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)) (Nat.cast_nonneg _)
  set I:=∑ p∈P,Real.log p/p
  set θ:=∑ p∈P,Real.log p
  set B:=∑ p∈P,Real.log p/(p:ℝ)^2
  have t1:(S:ℝ)*R*θ ≤ S*R*(3/2*R) :=
    mul_le_mul_of_nonneg_left hθ.le (by positivity)
  have t2:(R:ℝ)^3/3*B ≤ (R:ℝ)^3/3*(2/3) :=
    mul_le_mul_of_nonneg_left hB.le (by positivity)
  have t3:(R:ℝ)^3 ≤ (R:ℝ)^2*(13*S):=by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hS13) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have e:(I-I/(2*S)-79/18)*((R:ℝ)^2*S) =
      S*R^2*I-(R:ℝ)^2/2*I-79/18*R^2*S:=by
    field_simp
  rw [e]
  nlinarith
end A004432Det.Divisibility
namespace A004432Det
abbrev divisibilityBound:DivisibilityBound:=by
  classical
  intro q R hq _ _ hq4 _ f hf
  unfold Iinert
  exact Divisibility.divisibility_of_subset q R hq hq4 f hf _ (filter_subset _ _)
    fun p hp => (mem_filter.mp hp).2
end A004432Det
end
section
namespace A004432Det.Primes
open Nat hiding log
open Real Finset
abbrev log_factorial_eq_sum (m:ℕ) :
    log ((m !:ℕ):ℝ) = ∑ p∈primesLE m,((m !).factorization p:ℝ)*log (p:ℝ):=by
  rw [Real.log_nat_eq_sum_factorization]
  refine Finsupp.sum_of_support_subset _ ?_ _ (fun p _ => by simp)
  intro p hp
  rw [Nat.support_factorization,Nat.mem_primeFactors] at hp
  exact mem_primesLE.mpr ⟨(Nat.Prime.dvd_factorial hp.1).mp hp.2.1,hp.1⟩
abbrev factorization_factorial_mul_le {p:ℕ} (hp:p.Prime) (m:ℕ) :
    (p-1)*(m !).factorization p ≤ m:=by
  have:=Fact.mk hp
  rw [Nat.factorization_def _ hp,sub_one_mul_padicValNat_factorial]
  exact Nat.sub_le _ _
abbrev div_le_factorization_factorial {p:ℕ} (hp:p.Prime) (m:ℕ) :
    m/p ≤ (m !).factorization p:=by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hb:Nat.log p m < m+1:=Nat.lt_succ_of_lt (Nat.log_lt_self p hm.ne')
  rw [Nat.factorization_factorial hp hb]
  have h1:1∈Ico 1 (m+1):=by simp; omega
  have:=Finset.single_le_sum (f:=fun i => m/p^i) (fun _ _ => Nat.zero_le _) h1
  simpa using this
abbrev factorization_factorial_mul_log_le {p:ℕ} (hp:p.Prime) (m:ℕ) :
    ((m !).factorization p:ℝ)*log (p:ℝ) ≤
      m*(log (p:ℝ)/p)+2*m*(log (p:ℝ)/(p:ℝ)^2):=by
  have hp2:(2:ℝ) ≤ p:=by exact_mod_cast hp.two_le
  have hp1:(0:ℝ) < (p:ℝ)-1:=by linarith
  have hl:0 ≤ log (p:ℝ):=log_natCast_nonneg p
  have hv:((p:ℝ)-1)*((m !).factorization p:ℝ) ≤ m:=by
    have:=(Nat.cast_le (α:=ℝ)).mpr (factorization_factorial_mul_le hp m)
    rwa [Nat.cast_mul,Nat.cast_sub hp.one_le,Nat.cast_one] at this
  have hdiv:((m !).factorization p:ℝ) ≤ m/((p:ℝ)-1):=by
    rw [le_div_iff₀ hp1]; linarith
  have hfrac:(m:ℝ)/((p:ℝ)-1) ≤ m/p+2*m/(p:ℝ)^2:=by
    have hm:(0:ℝ) ≤ m:=m.cast_nonneg
    have hp0:(0:ℝ) < p:=by linarith
    rw [div_add_div _ _ hp0.ne' (by positivity),div_le_div_iff₀ hp1 (by positivity)]
    nlinarith [mul_nonneg hm (sub_nonneg.mpr hp2),mul_nonneg (mul_nonneg hm hp0.le)
      (sub_nonneg.mpr hp2)]
  calc ((m !).factorization p:ℝ)*log (p:ℝ) ≤ (m/p+2*m/(p:ℝ)^2)*log p :=
        mul_le_mul_of_nonneg_right (hdiv.trans hfrac) hl
    _ = m*(log (p:ℝ)/p)+2*m*(log (p:ℝ)/(p:ℝ)^2):=by ring
abbrev mul_log_div_sub_le {p:ℕ} (hp:p.Prime) (m:ℕ) :
    m*(log (p:ℝ)/p)-log (p:ℝ) ≤ ((m !).factorization p:ℝ)*log (p:ℝ):=by
  have hp0:(0:ℝ) < p:=by exact_mod_cast hp.pos
  have hl:0 ≤ log (p:ℝ):=log_natCast_nonneg p
  have hfl:(m:ℝ)/p-1 ≤ ((m/p:ℕ):ℝ):=by
    rw [← Nat.floor_div_eq_div (K:=ℝ)]
    exact (Nat.sub_one_lt_floor _).le
  have hv:(m:ℝ)/p-1 ≤ ((m !).factorization p:ℝ) :=
    hfl.trans (by exact_mod_cast div_le_factorization_factorial hp m)
  calc m*(log (p:ℝ)/p)-log (p:ℝ)=((m:ℝ)/p-1)*log p:=by ring
    _ ≤ ((m !).factorization p:ℝ)*log (p:ℝ):=mul_le_mul_of_nonneg_right hv hl
abbrev mul_log_sub_le_log_factorial (m:ℕ) :
    (m:ℝ)*log m-m ≤ log ((m !:ℕ):ℝ):=by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm0:(0:ℝ) < m:=by exact_mod_cast hm
  have hf0:(0:ℝ) < (m !:ℕ):=by exact_mod_cast m.factorial_pos
  have h:=Real.pow_div_factorial_le_exp (m:ℝ) hm0.le m
  have h':=Real.log_le_log (by positivity) h
  rw [Real.log_exp,Real.log_div (by positivity) hf0.ne',Real.log_pow] at h'
  linarith
abbrev log_factorial_le_mul_log (m:ℕ):log ((m !:ℕ):ℝ) ≤ m*log m:=by
  have hf0:(0:ℝ) < (m !:ℕ):=by exact_mod_cast m.factorial_pos
  have h:((m !:ℕ):ℝ) ≤ (m:ℝ)^m:=by exact_mod_cast Nat.factorial_le_pow m
  have:=Real.log_le_log hf0 h
  rwa [Real.log_pow] at this
abbrev log_sub_lt_sum_log_div {m:ℕ} (hm:1 ≤ m) :
    log (m:ℝ)-7/3 < ∑ p∈primesLE m,log (p:ℝ)/p:=by
  have hm0:(0:ℝ) < m:=by exact_mod_cast hm
  have hB:=sum_log_div_sq_lt_two_thirds (s:=primesLE m) fun p hp => prime_of_mem_primesLE hp
  have hsum:log ((m !:ℕ):ℝ) ≤
      m * ∑ p∈primesLE m,log (p:ℝ)/p +
        2*m * ∑ p∈primesLE m,log (p:ℝ)/(p:ℝ)^2:=by
    rw [log_factorial_eq_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p hp =>
      factorization_factorial_mul_log_le (prime_of_mem_primesLE hp) m
  have hlow:=mul_log_sub_le_log_factorial m
  have:(m:ℝ)*(log m-7/3) < m * ∑ p∈primesLE m,log (p:ℝ)/p:=by
    nlinarith
  exact lt_of_mul_lt_mul_left this hm0.le
abbrev sum_log_div_lt_log_add {m:ℕ} (hm:1 ≤ m) :
    ∑ p∈primesLE m,log (p:ℝ)/p < log (m:ℝ)+3/2:=by
  have hm0:(0:ℝ) < m:=by exact_mod_cast hm
  have hθ:=sum_log_lt_three_halves_mul (s:=primesLE m) (n:=m) (subset_refl _) hm
  have hsum:m * ∑ p∈primesLE m,log (p:ℝ)/p - ∑ p∈primesLE m,log (p:ℝ) ≤
      log ((m !:ℕ):ℝ):=by
    rw [log_factorial_eq_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun p hp => mul_log_div_sub_le (prime_of_mem_primesLE hp) m
  have hup:=log_factorial_le_mul_log m
  have:(m:ℝ) * ∑ p∈primesLE m,log (p:ℝ)/p < m*(log m+3/2):=by
    nlinarith
  exact lt_of_mul_lt_mul_left this hm0.le
end A004432Det.Primes
end
section
namespace A004432Det.Primes
abbrev lemmaTwoA:A004432Det.LemmaTwoA:=fun _ hm =>
  ⟨log_sub_lt_sum_log_div (by omega),sum_log_div_lt_log_add (by omega)⟩
end A004432Det.Primes
end
namespace A004432Det
abbrev inert_weight_bound {n R:ℕ} (hn:8192 ≤ n) (hR:R.Prime)
    (hi:IsInert n R) (hlo:(4*n)^4 < R) (hhi:R ≤ (4*n)^5) :
    Iinert (4*n) R-Iinert (4*n) R/(2*(Sof R:ℝ))-79/18 ≤
      9/16*Real.log R+25/96*Real.log (4*n:ℕ)+25/24*Real.log 2+6*Real.log R/R:=by
  have hq:AnalyticSetting (4*n):=⟨by omega,dvd_mul_right _ _⟩
  have he:IsInert (cq (4*n)) R:=by simpa [cq] using hi
  obtain ⟨f,hf⟩:=nonvanishing _ _ hq hR he hlo hhi
  exact (divisibilityBound _ _ hq hR he hlo hhi f hf).trans (Size.sizeBound _ _ hq hR he hlo hhi f hf)
end A004432Det
namespace A004432DetComparison
open Real
end A004432DetComparison
namespace A004432PrimeMass
open Classical Finset Real
def Inert (n p:ℕ):Prop:=∀ r:ZMod p,r^2 ≠ -(n:ZMod p)+0*r
def Split (n p:ℕ):Prop :=
  p.Prime∧2 < p ∧ ∃ r:ZMod p,r ≠ 0∧r^2+(n:ZMod p)=0
noncomputable def weight (p:ℕ):ℝ:=log (p:ℝ)/p
noncomputable def total (R:ℕ):ℝ:=∑ p∈Nat.primesLE R,weight p
open Classical in
noncomputable def inertMass (n R:ℕ):ℝ :=
  ∑ p∈(Nat.primesLE R).filter (Inert n),weight p
open Classical in
noncomputable def splitIndicator (n p:ℕ):ℝ:=if Split n p then 1 else 0
noncomputable def splitInterval (n L R:ℕ):ℝ :=
  ∑ p∈Ioc L R,weight p*splitIndicator n p
private abbrev weight_nonneg (p:ℕ):0 ≤ weight p :=
  div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg p)
abbrev split_or_dvd {p n:ℕ} (hp:p.Prime) (hodd:2 < p) (hi:¬Inert n p) :
    Split n p∨p∣n:=by
  classical
  unfold Inert at hi
  push Not at hi
  obtain ⟨r,hr⟩:=hi
  have hr':r^2 = -(n:ZMod p):=by simpa using hr
  by_cases hz:r=0
  · right
    apply (ZMod.natCast_eq_zero_iff n p).mp
    simpa [hz] using hr'.symm
  · exact Or.inl ⟨hp,hodd,r,hz,eq_neg_iff_add_eq_zero.mp hr'⟩
private abbrev factor_log_le {n:ℕ} (hn:0 < n) :
    (∑ p∈n.primeFactors,log (p:ℝ)) ≤ log n:=by
  have hpos:0 < ∏ p∈n.primeFactors,p :=
    Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp hp).1.pos
  have hle:=Nat.le_of_dvd hn n.prod_primeFactors_dvd
  have hlog:=Real.log_le_log (show 0 < ((∏ p∈n.primeFactors,p:ℕ):ℝ) by
    exact_mod_cast hpos) (show ((∏ p∈n.primeFactors,p:ℕ):ℝ) ≤ n by
    exact_mod_cast hle)
  rw [Nat.cast_prod,Real.log_prod] at hlog
  · exact hlog
  · intro p hp
    exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero
open Classical in
private noncomputable def exceptional (n R:ℕ):Finset ℕ :=
  (Nat.primesLE R).filter fun p => ¬Inert n p ∧ ¬Split n p
abbrev exceptional_weight {n:ℕ} (hn:0 < n) (R:ℕ) :
    (∑ p∈exceptional n R,weight p) ≤ log n/4+1:=by
  classical
  let E:=exceptional n R
  let H:=E.filter (fun p => 3 < p)
  let L:=E.filter (fun p => ¬3 < p)
  have hex {p} (hp:p∈E):p∈Nat.primesLE R ∧ ¬Inert n p ∧ ¬Split n p :=
    Finset.mem_filter.mp hp
  have hsub:H ⊆ n.primeFactors:=by
    intro p hp
    obtain ⟨hE,hp3⟩:=Finset.mem_filter.mp hp
    obtain ⟨hpR,hi,hs⟩:=hex hE
    have hprime:=Nat.prime_of_mem_primesLE hpR
    exact Nat.mem_primeFactors.mpr
      ⟨hprime,(split_or_dvd hprime (by omega) hi).resolve_left hs,hn.ne'⟩
  have hH:(∑ p∈H,weight p) ≤ log n/4:=by
    calc
      _ ≤ ∑ p∈H,log (p:ℝ)/4:=by
        apply Finset.sum_le_sum
        intro p hp
        have hp4:4 ≤ p:=(Finset.mem_filter.mp hp).2
        exact div_le_div_of_nonneg_left (log_natCast_nonneg p) (by norm_num) (by exact_mod_cast hp4)
      _ = (∑ p∈H,log (p:ℝ))/4:=(Finset.sum_div _ _ _).symm
      _ ≤ (∑ p∈n.primeFactors,log (p:ℝ))/4:=by
        exact div_le_div_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => log_natCast_nonneg p)
          (by norm_num)
      _ ≤ log n/4:=div_le_div_of_nonneg_right (factor_log_le hn) (by norm_num)
  have hlow:L ⊆ ({2,3}:Finset ℕ):=by
    intro p hp
    obtain ⟨hpE,hp3⟩:=Finset.mem_filter.mp hp
    have hp2:=(Nat.prime_of_mem_primesLE (hex hpE).1).two_le
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have hL:=Finset.sum_le_sum_of_subset_of_nonneg hlow fun p _ _ => weight_nonneg p
  have hsmall:(∑ p∈({2,3}:Finset ℕ),weight p) ≤ 1:=by
    norm_num [weight] <;> linarith [Real.log_two_lt_d9,Real.log_three_lt_d9]
  have heq:(∑ p∈H,weight p)+(∑ p∈L,weight p)=∑ p∈E,weight p :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  change (∑ p∈E,weight p) ≤ _
  rw [←heq]
  exact add_le_add hH (hL.trans hsmall)
abbrev split_interval_filter (n L R:ℕ) :
    splitInterval n L R = ∑ p∈(Ioc L R).filter (Split n),weight p:=by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h:Split n p <;> simp [splitIndicator,h]
abbrev inert_le_total (n R:ℕ):inertMass n R ≤ total R:=by
  classical
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun p _ _ => weight_nonneg p
abbrev interval_total_eq {L R:ℕ} (hle:L ≤ R) :
    (∑ p∈(Ioc L R).filter Nat.Prime,weight p)=total R-total L:=by
  classical
  let P:=Nat.primesLE R
  have hhi:P.filter (fun p => L<p)=(Ioc L R).filter Nat.Prime:=by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,Finset.mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2,h.1.1⟩,h.1.2⟩,fun h => ⟨⟨h.1.2,h.2⟩,h.1.1⟩⟩
  have hlo:P.filter (fun p => ¬L<p)=Nat.primesLE L:=by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,not_lt]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hle,h.2⟩,h.1⟩⟩
  have he:=Finset.sum_filter_add_sum_filter_not P (fun p => L<p) weight
  rw [hhi,hlo] at he
  exact eq_sub_iff_add_eq.mpr he
abbrev full_interval_of_no_inert {n L R:ℕ} (hn:0 < n) (hnL:n ≤ L) (hL:2 ≤ L)
    (h:¬∃ p,p.Prime∧Inert n p∧L < p∧p ≤ R) :
    (∑ p∈(Ioc L R).filter Nat.Prime,weight p)=splitInterval n L R:=by
  classical
  rw [split_interval_filter]
  have heq:(Ioc L R).filter Nat.Prime=(Ioc L R).filter (Split n):=by
    ext p
    simp only [Finset.mem_filter,Finset.mem_Ioc]
    constructor
    · rintro ⟨hp,hprime⟩
      have hi:¬Inert n p:=fun he => h ⟨p,hprime,he,hp.1,hp.2⟩
      have hnd:¬p∣n:=fun hd => (lt_of_le_of_lt hnL hp.1).not_ge (Nat.le_of_dvd hn hd)
      exact ⟨hp,(split_or_dvd hprime (hL.trans_lt hp.1) hi).resolve_right hnd⟩
    · exact fun hp => ⟨hp.1,hp.2.1⟩
  rw [heq]
end A004432PrimeMass
namespace A004432PrimeMass
open Finset Real
end A004432PrimeMass
namespace A095811DetBridge
open Finset Real A004432PrimeMass
private theorem determinant_errors_small {R S I:ℝ} (hR:1000000 ≤ R) (hS:R ≤ 16*S)
    (hI:I ≤ Real.log R+3/2) :
    I/(2*S)+6*Real.log R/R ≤ 1/20:=by
  have hR₀:0 < R:=by linarith
  have hS₀:0 < 2*S:=by linarith
  have hs₀:=Real.sqrt_pos.mpr hR₀
  have hsq:=Real.sq_sqrt hR₀.le
  have hs:1000 ≤ Real.sqrt R:=Real.le_sqrt_of_sq_le (by norm_num; exact hR)
  have hy:Real.log R ≤ 2*Real.sqrt R:=by
    have hlog':=Real.log_le_sub_one_of_pos hs₀
    rw [Real.log_sqrt hR₀.le] at hlog'
    linarith
  have hfrac:I/(2*S) ≤ (8*(Real.log R+3/2))/R:=by
    rw [div_le_div_iff₀ hS₀ hR₀]
    have hr:=mul_le_mul_of_nonneg_right hI hR₀.le
    have hr':=mul_le_mul_of_nonneg_left hS (by linarith [Real.log_nonneg (by linarith:(1:ℝ) ≤ R)]:0 ≤ Real.log R+3/2)
    nlinarith only [hr,hr']
  calc
    I/(2*S)+6*Real.log R/R ≤ (8*(Real.log R+3/2))/R+6*Real.log R/R :=
      add_le_add_left hfrac _
    _ ≤ 1/20:=by
      rw [← add_div,div_le_iff₀ hR₀]
      have hr:=mul_le_mul_of_nonneg_right hs hs₀.le
      nlinarith only [hy,hs,hsq,hr]
private theorem log_le_pow2 {p:ℝ} (hp:0 < p) (k:ℕ) :
    Real.log p ≤ (k:ℝ)*Real.log 2+p/(2:ℝ)^k-1:=by
  have h2k:(0:ℝ) < (2:ℝ)^k:=by positivity
  have h1:=Real.log_le_sub_one_of_pos (div_pos hp h2k)
  rw [Real.log_div hp.ne' h2k.ne',Real.log_pow] at h1
  linarith
private theorem log_ge_pow2 {p:ℝ} (hp:0 < p) (k:ℕ) :
    (k:ℝ)*Real.log 2+1-(2:ℝ)^k/p ≤ Real.log p:=by
  have h2k:(0:ℝ) < (2:ℝ)^k:=by positivity
  have h1:=Real.log_le_sub_one_of_pos (div_pos h2k hp)
  rw [Real.log_div h2k.ne' hp.ne',Real.log_pow] at h1
  linarith
private theorem log_ge_of_nat (N k num den:ℕ) (hN:0 < N) (hden:0 < den)
    (hcheck:num*(10000000000*N)+den*(10000000000*2^k) ≤
      den*(k*6931471803+10000000000)*N) :
    (num:ℝ)/(den:ℝ) ≤ Real.log (N:ℝ):=by
  have h2lo:(6931471803:ℝ)/10000000000 < Real.log 2:=by
    have:=Real.log_two_gt_d9; norm_num at this ⊢; linarith
  have hNR:(0:ℝ) < (N:ℝ):=by exact_mod_cast hN
  have hdenR:(0:ℝ) < (den:ℝ):=by exact_mod_cast hden
  have h:=log_ge_pow2 hNR k
  have hk0:(0:ℝ) ≤ (k:ℝ):=Nat.cast_nonneg k
  have hcheckR:(num:ℝ)*(10000000000*(N:ℝ))+(den:ℝ)*(10000000000*(2:ℝ)^k) ≤
      (den:ℝ)*((k:ℝ)*6931471803+10000000000)*(N:ℝ):=by
    exact_mod_cast hcheck
  have hrat:(num:ℝ)/(den:ℝ) ≤ (k:ℝ)*((6931471803:ℝ)/10000000000)+1-(2:ℝ)^k/(N:ℝ):=by
    rw [show (k:ℝ)*((6931471803:ℝ)/10000000000)+1-(2:ℝ)^k/(N:ℝ) =
        (((k:ℝ)*6931471803+10000000000)*(N:ℝ)-10000000000*(2:ℝ)^k)/(10000000000*(N:ℝ)) by
      field_simp]
    rw [div_le_div_iff₀ hdenR (by positivity)]
    linarith
  have hmul:(k:ℝ)*((6931471803:ℝ)/10000000000) ≤ (k:ℝ)*Real.log 2 :=
    mul_le_mul_of_nonneg_left h2lo.le hk0
  linarith
private theorem log_le_of_nat (N k num den:ℕ) (hN:0 < N) (hden:0 < den)
    (hcheck:den*(k*6931471808*2^k+10000000000*N) ≤
      (num+den)*(10000000000*2^k)) :
    Real.log (N:ℝ) ≤ (num:ℝ)/(den:ℝ):=by
  have h2hi:Real.log 2 < (6931471808:ℝ)/10000000000:=by
    have:=Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have hNR:(0:ℝ) < (N:ℝ):=by exact_mod_cast hN
  have hdenR:(0:ℝ) < (den:ℝ):=by exact_mod_cast hden
  have h2k:(0:ℝ) < (2:ℝ)^k:=by positivity
  have h:=log_le_pow2 hNR k
  have hk0:(0:ℝ) ≤ (k:ℝ):=Nat.cast_nonneg k
  have hcheckR:(den:ℝ)*((k:ℝ)*6931471808*(2:ℝ)^k+10000000000*(N:ℝ)) ≤
      ((num:ℝ)+(den:ℝ))*(10000000000*(2:ℝ)^k):=by
    exact_mod_cast hcheck
  have hrat:(k:ℝ)*((6931471808:ℝ)/10000000000)+(N:ℝ)/(2:ℝ)^k-1 ≤ (num:ℝ)/(den:ℝ):=by
    rw [show (k:ℝ)*((6931471808:ℝ)/10000000000)+(N:ℝ)/(2:ℝ)^k-1 =
        ((k:ℝ)*6931471808*(2:ℝ)^k+10000000000*(N:ℝ)-10000000000*(2:ℝ)^k)/(10000000000*(2:ℝ)^k) by
      field_simp]
    rw [div_le_div_iff₀ (by positivity) hdenR]
    linarith
  have hmul:(k:ℝ)*Real.log 2 ≤ (k:ℝ)*((6931471808:ℝ)/10000000000) :=
    mul_le_mul_of_nonneg_left h2hi.le hk0
  linarith
private theorem weight_le_of_ge {p a:ℕ} (ha:3 ≤ a) (hp:a ≤ p) (k:ℕ) {B:ℝ}
    (hB:((k:ℝ)*Real.log 2+(a:ℝ)/(2:ℝ)^k-1)/(a:ℝ) ≤ B)
    (hlog:1 ≤ (k:ℝ)*Real.log 2+(a:ℝ)/(2:ℝ)^k-1) :
    weight p ≤ B:=by
  unfold weight
  have haR:(3:ℝ) ≤ (a:ℝ):=by exact_mod_cast ha
  have hpR:(a:ℝ) ≤ (p:ℝ):=by exact_mod_cast hp
  have ha0:(0:ℝ) < (a:ℝ):=by linarith
  have hp0:(0:ℝ) < (p:ℝ):=by linarith
  rw [div_le_iff₀ hp0]
  have h1:=Real.log_le_sub_one_of_pos (div_pos hp0 ha0)
  rw [Real.log_div hp0.ne' ha0.ne'] at h1
  have h2:=log_le_pow2 ha0 k
  set L:=(k:ℝ)*Real.log 2+(a:ℝ)/(2:ℝ)^k-1
  have hBa:L ≤ B*(a:ℝ):=(div_le_iff₀ ha0).mp hB
  have hstep:Real.log (p:ℝ) ≤ (L-1)+(p:ℝ)/(a:ℝ):=by linarith
  have hmul:(L-1)*(a:ℝ)+(p:ℝ) ≤ (L-1)*(p:ℝ)+(p:ℝ):=by
    have:0 ≤ L-1:=by linarith
    nlinarith
  have hkey:((L-1)+(p:ℝ)/(a:ℝ))*(a:ℝ) ≤ L*(p:ℝ):=by
    field_simp
    linarith
  have hkey2:L*(p:ℝ) ≤ (B*(a:ℝ))*(p:ℝ) :=
    mul_le_mul_of_nonneg_right hBa hp0.le
  have hkey3:((L-1)+(p:ℝ)/(a:ℝ))*(a:ℝ) ≤ (B*(p:ℝ))*(a:ℝ):=by
    linarith
  have hkey4:(L-1)+(p:ℝ)/(a:ℝ) ≤ B*(p:ℝ) :=
    le_of_mul_le_mul_right hkey3 ha0
  linarith
private theorem weight_le_085 {p:ℕ} (hp:47 ≤ p):weight p ≤ 0.085:=by
  have h2:Real.log 2 < 0.6931471808:=Real.log_two_lt_d9
  have h2lo:0.6931471803 < Real.log 2:=Real.log_two_gt_d9
  exact weight_le_of_ge (a:=47) (by decide) hp 5 (by norm_num; linarith) (by norm_num; linarith)
private theorem weight_le_036 {p:ℕ} (hp:138 ≤ p):weight p ≤ 0.036:=by
  have h2:Real.log 2 < 0.6931471808:=Real.log_two_lt_d9
  have h2lo:0.6931471803 < Real.log 2:=Real.log_two_gt_d9
  exact weight_le_of_ge (a:=138) (by decide) hp 7 (by norm_num; linarith) (by norm_num; linarith)
private theorem weight_le_0006 {p:ℕ} (hp:18000 ≤ p):weight p ≤ 0.0006:=by
  have h2:Real.log 2 < 0.6931471808:=Real.log_two_lt_d9
  have h2lo:0.6931471803 < Real.log 2:=Real.log_two_gt_d9
  exact weight_le_of_ge (a:=18000) (by decide) hp 14 (by norm_num; linarith) (by norm_num; linarith)
private theorem weight_le_38 {p:ℕ} (hp:p.Prime):weight p ≤ 0.38:=by
  have h2:Real.log 2 < 0.6931471808:=Real.log_two_lt_d9
  have h2lo:0.6931471803 < Real.log 2:=Real.log_two_gt_d9
  rcases eq_or_lt_of_le hp.two_le with rfl | hgt
  · unfold weight; norm_num; linarith
  · exact weight_le_of_ge (a:=3) (by decide) (by omega) 2 (by norm_num; linarith) (by norm_num; linarith)
private def S14:Finset ℕ:={2,3,5,7,11,13,17,19,23,29,31,37,41,43}
private theorem S14_card:S14.card=14:=by decide
private theorem S14_sum_le:(∑ p∈S14,weight p) ≤ 2.74:=by
  have h2:Real.log 2 < 0.6931471808:=Real.log_two_lt_d9
  have w2:weight 2 ≤ 0.347:=by unfold weight; norm_num; linarith
  have w3:weight 3 ≤ 0.379:=by
    unfold weight; have h:=log_le_pow2 (show (0:ℝ) < 3 by norm_num) 2; norm_num at h ⊢; linarith
  have w5:weight 5 ≤ 0.328:=by
    unfold weight; have h:=log_le_pow2 (show (0:ℝ) < 5 by norm_num) 2; norm_num at h ⊢; linarith
  have w7:weight 7 ≤ 0.280:=by
    unfold weight; have h:=log_le_pow2 (show (0:ℝ) < 7 by norm_num) 3; norm_num at h ⊢; linarith
  have w11:weight 11 ≤ 0.224:=by
    unfold weight; have h:=log_le_pow2 (show (0:ℝ) < 11 by norm_num) 3; norm_num at h ⊢; linarith
  have w13:weight 13 ≤ 0.199:=by
    unfold weight; have h:=log_le_pow2 (show (0:ℝ) < 13 by norm_num) 4; norm_num at h ⊢; linarith
  have w17:weight 17 ≤ 0.167:=by
    unfold weight; have h:=log_le_pow2 (show (0:ℝ) < 17 by norm_num) 4; norm_num at h ⊢; linarith
  have w19:weight 19 ≤ 0.156:=by
    unfold weight; have h:=log_le_pow2 (show (0:ℝ) < 19 by norm_num) 4; norm_num at h ⊢; linarith
  have w23:weight 23 ≤ 0.139:=by
    unfold weight; have h:=log_le_pow2 (show (0:ℝ) < 23 by norm_num) 5; norm_num at h ⊢; linarith
  have w29:weight 29 ≤ 0.117:=by
    unfold weight; have h:=log_le_pow2 (show (0:ℝ) < 29 by norm_num) 5; norm_num at h ⊢; linarith
  have w31:weight 31 ≤ 0.111:=by
    unfold weight; have h:=log_le_pow2 (show (0:ℝ) < 31 by norm_num) 5; norm_num at h ⊢; linarith
  have w37:weight 37 ≤ 0.098:=by
    unfold weight; have h:=log_le_pow2 (show (0:ℝ) < 37 by norm_num) 5; norm_num at h ⊢; linarith
  have w41:weight 41 ≤ 0.092:=by
    unfold weight; have h:=log_le_pow2 (show (0:ℝ) < 41 by norm_num) 5; norm_num at h ⊢; linarith
  have w43:weight 43 ≤ 0.089:=by
    unfold weight; have h:=log_le_pow2 (show (0:ℝ) < 43 by norm_num) 5; norm_num at h ⊢; linarith
  dsimp only [S14]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  linarith
private theorem S14_mem_ge_085:∀ p∈S14,0.085 ≤ weight p:=by
  have h2lo:0.6931471803 < Real.log 2:=Real.log_two_gt_d9
  intro p hp
  dsimp only [S14] at hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold weight; norm_num; linarith
  · unfold weight; have h:=log_ge_pow2 (show (0:ℝ) < 3 by norm_num) 1; norm_num at h ⊢; linarith
  · unfold weight; have h:=log_ge_pow2 (show (0:ℝ) < 5 by norm_num) 2; norm_num at h ⊢; linarith
  · unfold weight; have h:=log_ge_pow2 (show (0:ℝ) < 7 by norm_num) 3; norm_num at h ⊢; linarith
  · unfold weight; have h:=log_ge_pow2 (show (0:ℝ) < 11 by norm_num) 3; norm_num at h ⊢; linarith
  · unfold weight; have h:=log_ge_pow2 (show (0:ℝ) < 13 by norm_num) 4; norm_num at h ⊢; linarith
  · unfold weight; have h:=log_ge_pow2 (show (0:ℝ) < 17 by norm_num) 4; norm_num at h ⊢; linarith
  · unfold weight; have h:=log_ge_pow2 (show (0:ℝ) < 19 by norm_num) 4; norm_num at h ⊢; linarith
  · unfold weight; have h:=log_ge_pow2 (show (0:ℝ) < 23 by norm_num) 4; norm_num at h ⊢; linarith
  · unfold weight; have h:=log_ge_pow2 (show (0:ℝ) < 29 by norm_num) 5; norm_num at h ⊢; linarith
  · unfold weight; have h:=log_ge_pow2 (show (0:ℝ) < 31 by norm_num) 5; norm_num at h ⊢; linarith
  · unfold weight; have h:=log_ge_pow2 (show (0:ℝ) < 37 by norm_num) 5; norm_num at h ⊢; linarith
  · unfold weight; have h:=log_ge_pow2 (show (0:ℝ) < 41 by norm_num) 5; norm_num at h ⊢; linarith
  · unfold weight; have h:=log_ge_pow2 (show (0:ℝ) < 43 by norm_num) 5; norm_num at h ⊢; linarith
private theorem sum_weight_card_le_14 {E:Finset ℕ} (hpr:∀ p∈E,p.Prime)
    (hcard:E.card ≤ 14):(∑ p∈E,weight p) ≤ 2.74:=by
  classical
  have h1:(∑ p∈E,weight p)=(∑ p∈E ∩ S14,weight p)+(∑ p∈E \ S14,weight p):=by
    rw [← Finset.sum_union disjoint_inf_sdiff]
    congr 1; ext x; simp; tauto
  have h2:(∑ p∈S14,weight p)=(∑ p∈E ∩ S14,weight p)+(∑ p∈S14 \ E,weight p):=by
    rw [← Finset.sum_union (by rw [Finset.inter_comm]; exact disjoint_inf_sdiff)]
    congr 1; ext x; simp; tauto
  have hcard_le:(E \ S14).card ≤ (S14 \ E).card:=by
    have hE:=Finset.card_inter_add_card_sdiff E S14
    have hS:=Finset.card_inter_add_card_sdiff S14 E
    rw [Finset.inter_comm] at hS
    have hS14:=S14_card
    omega
  have hge47:∀ p∈E \ S14,47 ≤ p:=by
    intro p hp
    obtain ⟨hpE,hpS⟩:=Finset.mem_sdiff.mp hp
    have hprime:=hpr p hpE
    by_contra! hlt
    have hmem:∀ q:ℕ,q < 47 → q.Prime → q∈S14:=by decide
    exact hpS (hmem p hlt hprime)
  have hle_out:(∑ p∈E \ S14,weight p) ≤ ((E \ S14).card:ℝ)*0.085:=by
    calc (∑ p∈E \ S14,weight p) ≤ ∑ _p∈E \ S14,(0.085:ℝ) :=
          Finset.sum_le_sum fun p hp => weight_le_085 (hge47 p hp)
      _ = ((E \ S14).card:ℝ)*0.085:=by simp
  have hge_in:((S14 \ E).card:ℝ)*0.085 ≤ ∑ p∈S14 \ E,weight p:=by
    calc ((S14 \ E).card:ℝ)*0.085 = ∑ _p∈S14 \ E,(0.085:ℝ):=by simp
      _ ≤ ∑ p∈S14 \ E,weight p :=
          Finset.sum_le_sum fun p hp => S14_mem_ge_085 p (Finset.mem_sdiff.mp hp).1
  have hcardR:((E \ S14).card:ℝ) ≤ ((S14 \ E).card:ℝ):=by exact_mod_cast hcard_le
  have hS14_ub:=S14_sum_le
  linarith
private def firstOdd10:List ℕ:=[3,5,7,11,13,17,19,23,29,31]
private theorem firstOdd10_gap_fin:∀ i:Fin 9,∀ q:Fin 32,(q:ℕ).Prime →
    firstOdd10[i.val]'(by change _ < 10; omega) < q →
    firstOdd10[i.val+1]'(by change _ < 10; omega) ≤ q:=by decide
private theorem firstOdd10_le31:∀ i:Fin 9,
    firstOdd10[i.val+1]'(by change _ < 10; omega) ≤ 31:=by decide
private theorem firstOdd10_prod :
    (∏ i:Fin 10,firstOdd10[i.val]'(by change _ < 10; omega))=100280245065:=by decide
private theorem odd_primeFactors_le_nine {D:ℕ} (hD0:0 < D) (hDlt:D < 100280245065) :
    ((Nat.primeFactors D).filter (· ≠ 2)).card ≤ 9:=by
  by_contra! hge10
  let S:=(Nat.primeFactors D).filter (· ≠ 2)
  let L:=S.sort (· ≤ ·)
  have hLlen:10 ≤ L.length:=by
    rw [Finset.length_sort]; exact hge10
  have hLmem:∀ p∈L,p.Prime∧2 < p:=by
    intro p hp
    have hpS:p∈S:=(Finset.mem_sort (· ≤ ·)).mp hp
    have hpf:=(Finset.mem_filter.mp hpS).1
    have hne2:=(Finset.mem_filter.mp hpS).2
    have hpr:=(Nat.mem_primeFactors.mp hpf).1
    exact ⟨hpr,by have:=hpr.two_le; omega⟩
  have hLpw:L.Pairwise (· < ·):=by
    have h1:=Finset.pairwise_sort S (· ≤ ·)
    have hnd:=Finset.sort_nodup (r:=(· ≤ ·)) S
    exact (List.Pairwise.and h1 hnd).imp (fun h => lt_of_le_of_ne h.1 h.2)
  have hgap:∀ i:Fin 9,∀ q:ℕ,q.Prime →
      firstOdd10[i.val]'(by change _ < 10; omega) < q →
      firstOdd10[i.val+1]'(by change _ < 10; omega) ≤ q:=by
    intro i q hq hgt
    by_cases h32:q < 32
    · exact firstOdd10_gap_fin i ⟨q,h32⟩ hq hgt
    · have:=firstOdd10_le31 i; omega
  have hidx:∀ i:ℕ,(hi:i < 10) → firstOdd10[i]'(by change _ < 10; omega) ≤ L[i]'(by omega):=by
    intro i
    induction i with
    | zero =>
      intro _
      have:=(hLmem (L[0]'(by omega)) (List.getElem_mem _)).2
      change 3 ≤ _; omega
    | succ k ih =>
      intro hk
      have hprev:=ih (by omega)
      have hlt:L[k]'(by omega) < L[k+1]'(by omega) :=
        List.pairwise_iff_getElem.mp hLpw k (k+1) (by omega) (by omega) (by omega)
      have hq:=(hLmem (L[k+1]'(by omega)) (List.getElem_mem _)).1
      exact hgap ⟨k,by omega⟩ _ hq (lt_of_le_of_lt hprev hlt)
  have hprod10:(∏ i:Fin 10,firstOdd10[i.val]'(by change _ < 10; omega)) ≤
      (∏ i:Fin 10,L[i.val]'(by omega)) :=
    Finset.prod_le_prod' fun i _ => hidx i.val i.isLt
  have htake:(∏ i:Fin 10,L[i.val]'(by omega))=(L.take 10).prod:=by
    rw [← List.prod_ofFn]
    congr 1
    apply List.ext_getElem
    · simp [L.length_take,min_eq_left hLlen]
    · intro i hi1 hi2
      rw [List.getElem_ofFn,List.getElem_take]
  have htake_le:(L.take 10).prod ≤ L.prod:=by
    conv_rhs => rw [← List.take_append_drop 10 L]
    rw [List.prod_append]
    have hpos:0 < (L.drop 10).prod:=List.prod_pos fun x hx =>
      (hLmem x (List.mem_of_mem_drop hx)).1.pos
    exact Nat.le_mul_of_pos_right _ hpos
  have hLprod:L.prod = ∏ p∈S,p:=by
    have hperm:L.Perm S.toList:=Finset.sort_perm_toList (r:=(· ≤ ·)) S
    rw [hperm.prod_eq,Finset.prod_toList]
  have hSdvd:(∏ p∈S,p)∣D:=by
    have hsub:S ⊆ D.primeFactors:=Finset.filter_subset _ _
    have hd1:(∏ p∈S,p)∣(∏ p∈D.primeFactors,p):=Finset.prod_dvd_prod_of_subset _ _ _ hsub
    exact hd1.trans (Nat.prod_primeFactors_dvd D)
  have hSleD:(∏ p∈S,p) ≤ D:=Nat.le_of_dvd hD0 hSdvd
  have hval:=firstOdd10_prod
  omega
private theorem density_of_base {D D0:ℕ} {H C:ℝ}
    (hD0:10 ≤ D0) (hD:D0 ≤ D) (hHC:0 ≤ H*C)
    (hlog_ge:2 ≤ Real.log ((4*D0:ℕ):ℝ))
    (hbase:H*C*Real.log ((4*D0:ℕ):ℝ) ≤ Real.sqrt (D0:ℝ)) :
    H*C*Real.log ((4*D:ℕ):ℝ) ≤ Real.sqrt (D:ℝ):=by
  have hD0R:(0:ℝ) < (D0:ℝ):=by exact_mod_cast (show 0 < D0 by omega)
  have hDR:(0:ℝ) < (D:ℝ):=by exact_mod_cast (show 0 < D by omega)
  have hs0:0 < Real.sqrt (D0:ℝ):=Real.sqrt_pos.mpr hD0R
  have hs:0 < Real.sqrt (D:ℝ):=Real.sqrt_pos.mpr hDR
  set u:=Real.sqrt (D:ℝ)/Real.sqrt (D0:ℝ)
  have hu1:1 ≤ u:=by
    rw [le_div_iff₀ hs0,one_mul]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hD)
  have hu_sq:u^2=(D:ℝ)/(D0:ℝ):=by
    dsimp [u]; rw [div_pow,Real.sq_sqrt hDR.le,Real.sq_sqrt hD0R.le]
  have h4eq:((4*D:ℕ):ℝ)=((4*D0:ℕ):ℝ)*u^2:=by
    rw [hu_sq]; push_cast; field_simp
  have hlogD:Real.log ((4*D:ℕ):ℝ)=Real.log ((4*D0:ℕ):ℝ)+2*Real.log u:=by
    rw [h4eq,Real.log_mul (by positivity) (by positivity),Real.log_pow]
    norm_num
  have hlogu:Real.log u ≤ u-1:=Real.log_le_sub_one_of_pos (by linarith)
  have hlog_le:Real.log ((4*D:ℕ):ℝ) ≤ Real.log ((4*D0:ℕ):ℝ)*u:=by
    nlinarith
  calc H*C*Real.log ((4*D:ℕ):ℝ)
      ≤ H*C*(Real.log ((4*D0:ℕ):ℝ)*u):=mul_le_mul_of_nonneg_left hlog_le hHC
    _ = (H*C*Real.log ((4*D0:ℕ):ℝ))*u:=by ring
    _ ≤ Real.sqrt (D0:ℝ)*u:=mul_le_mul_of_nonneg_right hbase (by linarith)
    _ = Real.sqrt (D:ℝ):=by dsimp [u]; field_simp
private theorem split_mul_four_iff {m p:ℕ} (hp:p.Prime) (hp2:2 < p) :
    (∃ t:ZMod p,t ≠ 0∧t^2+(m:ZMod p)=0) ↔
    (∃ t:ZMod p,t ≠ 0∧t^2+((4*m:ℕ):ZMod p)=0):=by
  have:Fact p.Prime:=⟨hp⟩
  have h2ne:(2:ZMod p) ≠ 0:=by
    intro h
    have hd:p∣2:=(ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact absurd (Nat.le_of_dvd (by decide) hd) (by omega)
  constructor
  · rintro ⟨t,ht0,ht⟩
    refine ⟨2*t,mul_ne_zero h2ne ht0,?_⟩
    push_cast
    linear_combination 4*ht
  · rintro ⟨t, ht0,ht⟩
    refine ⟨t*(2:ZMod p)⁻¹,mul_ne_zero ht0 (inv_ne_zero h2ne),?_⟩
    push_cast at ht
    have hinv:(2:ZMod p)*(2:ZMod p)⁻¹ = 1:=mul_inv_cancel₀ h2ne
    calc (t * (2 : ZMod p)⁻¹)^2+(m:ZMod p)
        = (t^2+4*(m:ZMod p))*((2:ZMod p)⁻¹)^2:=by
          have:(4:ZMod p)*((2:ZMod p)⁻¹)^2=1:=by
            calc (4:ZMod p)*((2:ZMod p)⁻¹)^2
                = ((2:ZMod p)*(2:ZMod p)⁻¹)^2:=by ring
              _ = 1:=by rw [hinv,one_pow]
          linear_combination -(m:ZMod p)*this
      _ = 0:=by rw [ht,zero_mul]
set_option maxHeartbeats 800000 in
private theorem contra_core {D m h:ℕ} (hm:1431306240 ≤ m) (hD_eq:D=m∨D=4*m)
    (hh_pos:0 < h) (hh_le:h ≤ 120)
    (hC28:(h:ℝ)*28*Real.log ((4*D:ℕ):ℝ) ≤ Real.sqrt (D:ℝ))
    (hlog_lo:22.43 ≤ Real.log ((4*D:ℕ):ℝ))
    (hcard:∀ X:ℕ,Real.sqrt (D:ℝ)/4 ≤ (X:ℝ) → ∀ P:Finset ℕ,
      (∀ p∈P,p.Prime∧2 < p∧p ≤ X ∧
        ∃ t:ZMod p,t ≠ 0∧t^2+(D:ZMod p)=0) →
      (P.card:ℝ) ≤ Real.pi*(h:ℝ)*((X:ℝ)/Real.sqrt (D:ℝ)))
    (hpair4:∀ P:Finset ℕ,(∀ p∈P,p.Prime∧2 < p∧4*p^4 < m ∧
      ∃ t:ZMod p,t ≠ 0∧t^2+(m:ZMod p)=0) → P.card ≤ 4)
    (hsingle29:∀ P:Finset ℕ,(∀ p∈P,p.Prime∧2 < p∧4*p^2 < m ∧
      ∃ t:ZMod p,t ≠ 0∧t^2+(m:ZMod p)=0) → P.card ≤ 29)
    (hsingle60:D=4*m → ∀ P:Finset ℕ,(∀ p∈P,p.Prime∧2 < p∧4*p^2 < 4*m ∧
      ∃ t:ZMod p,t ≠ 0∧t^2+((4*m:ℕ):ZMod p)=0) → P.card ≤ 60) :
    False:=by
  classical
  let q:=4*D
  let s:=Real.sqrt (D:ℝ)
  let t:=Real.log (q:ℝ)
  have hDge:1431306240 ≤ D:=by rcases hD_eq with rfl | rfl <;> omega
  have hD0:0 < D:=by omega
  have hDR:0 < (D:ℝ):=by exact_mod_cast hD0
  have hs0:0 < s:=Real.sqrt_pos.mpr hDR
  have hDq:D ≤ q:=by dsimp [q]; omega
  have hq4:q ≤ q^4:=Nat.le_pow (by decide)
  have hq45:q^4 ≤ q^5:=Nat.pow_le_pow_right (hD0.trans_le hDq) (by decide)
  have hDqR:(D:ℝ) ≤ q:=by exact_mod_cast hDq
  have hs37k:(37000:ℝ) ≤ s:=Real.le_sqrt_of_sq_le (by exact_mod_cast (show 37000^2 ≤ D by omega))
  have hsN:s ≤ D:=Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hD0))
  have hlowR:s ≤ ((q^4:ℕ):ℝ):=hsN.trans (by exact_mod_cast hDq.trans hq4)
  have he:Real.exp 1 ≤ s/2:=by linarith [Real.exp_one_lt_three]
  have ht:22.43 ≤ t:=hlog_lo
  have ht0:0 < t:=by linarith
  have hpi:Real.pi < 3.1416:=Real.pi_lt_d4
  have hpi0:0 < Real.pi:=Real.pi_pos
  have hlog2:Real.log 2 < 0.6931471808:=Real.log_two_lt_d9
  have habel_of_C:∀ {C:ℝ},0 < C → (h:ℝ)*C*t ≤ s →
      ∀ {a b:ℝ},s/2 ≤ a → a ≤ b →
      splitInterval D ⌊a⌋₊ ⌊b⌋₊ ≤ (Real.pi/(C*t)) *
        (Real.log a+(Real.log b^2-Real.log a^2)/2):=by
    intro C hC hCs a b ha hab
    have hae:Real.exp 1 ≤ a:=he.trans ha
    have hEq:splitInterval D ⌊a⌋₊ ⌊b⌋₊ =
        ∑ k∈Ioc ⌊a⌋₊ ⌊b⌋₊,(Real.log (k:ℝ)/k)*A004432Spacing.splitInd D k:=rfl
    rw [hEq]
    have hB := A004432Spacing.affine_weight_bound (A004432Spacing.splitInd D)
      (fun p => by unfold A004432Spacing.splitInd; split_ifs <;> norm_num)
      (A:=0) (B:=Real.pi/(C*t)) hae hab (by
        intro u hu
        have hu0:0 < u:=(Real.exp_pos 1).trans_le (hae.trans hu.1)
        have hfl_ge:s/4 ≤ (⌊u⌋₊:ℝ):=by
          have hlt:=Nat.lt_floor_add_one u
          linarith [ha,hu.1,hs37k]
        let P:=(Icc 0 ⌊u⌋₊).filter (A004432Spacing.OddSplit D)
        have hP (p:ℕ) (hp:p∈P):=Finset.mem_filter.mp hp
        have H:=hcard ⌊u⌋₊ hfl_ge P
          (fun p hp => ⟨(hP p hp).2.1,(hP p hp).2.2.1,(Finset.mem_Icc.mp (hP p hp).1).2,
            (hP p hp).2.2.2⟩)
        have hc:(∑ k∈Icc 0 ⌊u⌋₊,A004432Spacing.splitInd D k)=(P.card:ℝ):=by
          simp [A004432Spacing.splitInd,P,Finset.sum_boole]
        rw [hc,zero_add]
        have hfl_le:(⌊u⌋₊:ℝ) ≤ u:=Nat.floor_le hu0.le
        have hstep1:Real.pi*(h:ℝ)*((⌊u⌋₊:ℝ)/s) ≤ Real.pi*(h:ℝ)*(u/s) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hfl_le hs0.le) (by positivity)
        have hstep2:Real.pi*(h:ℝ)*(u/s) ≤ Real.pi/(C*t)*u:=by
          have hCt:0 < C*t:=by positivity
          rw [show Real.pi*(h:ℝ)*(u/s)=(Real.pi*u)*((h:ℝ)/s) by ring,
              show Real.pi/(C*t)*u=(Real.pi*u)*(1/(C*t)) by ring]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_div_iff₀ hs0 hCt,one_mul]
          linarith
        exact H.trans (hstep1.trans hstep2))
    simpa [zero_mul,zero_add] using hB
  have hlogpow (j:ℕ):Real.log ((q^j:ℕ):ℝ)=(j:ℝ)*t:=by
    rw [Nat.cast_pow,Real.log_pow]
  have h45R:((q^4:ℕ):ℝ) ≤ ((q^5:ℕ):ℝ):=by exact_mod_cast hq45
  have hSaux:=habel_of_C (C:=28) (by norm_num) hC28 (by linarith) h45R
  rw [Nat.floor_natCast,Nat.floor_natCast,hlogpow,hlogpow] at hSaux
  have h45_cast:((4:ℕ):ℝ)=4∧((5:ℕ):ℝ)=5:=by norm_num
  rw [h45_cast.1,h45_cast.2] at hSaux
  have hSaux_lt:splitInterval D (q^4) (q^5) < t-23/6:=by
    have hcoeff:Real.pi/(28*t) ≤ 3.1416/(28*t) :=
      div_le_div_of_nonneg_right hpi.le (by positivity)
    have hpos:0 ≤ 4*t+((5*t)^2-(4*t)^2)/2:=by nlinarith
    have hmul:=mul_le_mul_of_nonneg_right hcoeff hpos
    have hsimp:3.1416/(28*t)*(4*t+((5*t)^2-(4*t)^2)/2) =
        3.1416/28*(4+9/2*t):=by field_simp; ring
    linarith
  have h2q:2 ≤ q^4:=by omega
  have hA:5*t-7/3 < total (q^5):=by
    have h:=(A004432Det.Primes.lemmaTwoA (q^5) (h2q.trans hq45)).1
    rw [hlogpow] at h; norm_num only [Nat.cast_ofNat] at h; exact h
  have hB:total (q^4) < 4*t+3/2:=by
    have h:=(A004432Det.Primes.lemmaTwoA (q^4) h2q).2
    rw [hlogpow] at h; norm_num only [Nat.cast_ofNat] at h; exact h
  have hgap:splitInterval D (q^4) (q^5) < total (q^5)-total (q^4):=by linarith only [hSaux_lt,hA,hB]
  obtain ⟨R,hRp,hRi,hRlo,hRhi⟩ :
      ∃ R,R.Prime∧Inert D R∧q^4 < R∧R ≤ q^5:=by
    by_contra hno
    have hfull:=full_interval_of_no_inert hD0 (hDq.trans hq4) h2q hno
    exact (ne_of_lt hgap) (hfull.symm.trans (interval_total_eq hq45))
  let y:=Real.log (R:ℝ)
  let I:=inertMass D R
  let L:=⌊s/2⌋₊
  let S:=splitInterval D L R
  have hRlow:1000000 ≤ R:=by
    have hq_ge:1000000 ≤ q:=by dsimp [q]; omega
    exact le_trans hq_ge (le_trans hq4 hRlo.le)
  have hR0:0 < (R:ℝ):=by exact_mod_cast hRp.pos
  have hlow':((q^4:ℕ):ℝ) ≤ R:=by exact_mod_cast hRlo.le
  have hRloglo:=Real.log_le_log (show 0 < ((q^4:ℕ):ℝ) by
    exact_mod_cast hD0.trans_le (hDq.trans hq4)) hlow'
  have hRloghi:=Real.log_le_log hR0 (show (R:ℝ) ≤ ((q^5:ℕ):ℝ) by exact_mod_cast hRhi)
  rw [hlogpow] at hRloglo hRloghi
  have hylo:4*t ≤ y:=by simpa only [Nat.cast_ofNat] using hRloglo
  have hyhi:y ≤ 5*t:=by simpa only [Nat.cast_ofNat] using hRloghi
  have hpR:=A004432Det.Primes.lemmaTwoA R (by omega)
  have hwidth:(R:ℝ) ≤ 16*((R/12:ℕ):ℝ):=by
    exact_mod_cast (show R ≤ 16*(R/12) by omega)
  have herr:=determinant_errors_small (show (1000000:ℝ) ≤ R by exact_mod_cast hRlow)
    hwidth ((inert_le_total D R).trans hpR.2.le)
  have hdet:I-I/(2*((R/12:ℕ):ℝ))-79/18 ≤
      9/16*y+25/96*t+25/24*Real.log 2+6*y/R:=by
    have hmass:A004432Det.Iinert (4*D) R=I:=by
      change inertMass ((4*D)/4) R=inertMass D R
      rw [show (4*D)/4=D by omega]
    have bound:=A004432Det.inert_weight_bound (by omega:8192 ≤ D) hRp hRi hRlo hRhi
    rw [hmass] at bound
    simpa [y,t,q,A004432Det.Sof] using bound
  let P:=Nat.primesLE R
  let E_ram:=P.filter (fun p => ¬ Inert D p ∧ ¬ Split D p)
  let S_small:=(P.filter (Split D)).filter (fun p => p ≤ L)
  have htotal_decomp:total R ≤ I+S+(∑ p∈E_ram,weight p)+(∑ p∈S_small,weight p):=by
    have hcover:(∑ p∈P,weight p) ≤ (∑ p∈P.filter (Inert D),weight p) +
        (∑ p∈P.filter (Split D),weight p)+(∑ p∈E_ram,weight p):=by
      simp only [E_ram,Finset.sum_filter,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro p _
      have hw:0 ≤ weight p:=div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
      by_cases hi:Inert D p <;> by_cases hs:Split D p <;> simp [hi,hs,hw]
    have hsplit_part:(∑ p∈P.filter (Split D),weight p) =
        (∑ p∈S_small,weight p)+(∑ p∈(P.filter (Split D)).filter (fun p => ¬ p ≤ L),weight p) :=
      (Finset.sum_filter_add_sum_filter_not (P.filter (Split D)) (fun p => p ≤ L) weight).symm
    have hbig_sub:(P.filter (Split D)).filter (fun p => ¬ p ≤ L) ⊆ (Ioc L R).filter (Split D):=by
      intro p hp
      simp only [P,Finset.mem_filter,Nat.mem_primesLE,Finset.mem_Ioc] at hp ⊢
      exact ⟨⟨by omega,hp.1.1.1⟩,hp.1.2⟩
    have hbig_le:(∑ p∈(P.filter (Split D)).filter (fun p => ¬ p ≤ L),weight p) ≤ S:=by
      change _ ≤ splitInterval D L R
      rw [split_interval_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg hbig_sub fun p _ _ =>
        div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
    have hIeq:(∑ p∈P.filter (Inert D),weight p)=I:=rfl
    have hteq:(∑ p∈P,weight p)=total R:=rfl
    rw [hIeq,hteq] at hcover
    linarith
  let S_lo:=S_small.filter (fun p => 4*p^4 < m)
  let S_rest:=S_small.filter (fun p => ¬ 4*p^4 < m)
  let S_mid:=S_rest.filter (fun p => 4*p^2 < m)
  let S_hi:=S_rest.filter (fun p => ¬ 4*p^2 < m)
  have hS_split:(∑ p∈S_small,weight p) =
      (∑ p∈S_lo,weight p)+(∑ p∈S_mid,weight p)+(∑ p∈S_hi,weight p):=by
    have h1:=(Finset.sum_filter_add_sum_filter_not S_small (fun p => 4*p^4 < m) weight).symm
    have h2:=(Finset.sum_filter_add_sum_filter_not S_rest (fun p => 4*p^2 < m) weight).symm
    linarith
  have hsplit_to_m:∀ p∈S_small,p.Prime∧2 < p∧4*p^2 < D ∧
      (∃ t:ZMod p,t ≠ 0∧t^2+(m:ZMod p)=0) ∧
      (∃ t:ZMod p,t ≠ 0∧t^2+(D:ZMod p)=0):=by
    intro p hp
    have hp':=Finset.mem_filter.mp hp
    have hsp:=(Finset.mem_filter.mp hp'.1).2
    have hpL:p ≤ L:=hp'.2
    obtain ⟨hpr,hp2,r,hr0,hreq⟩:=hsp
    have hpR':(p:ℝ) ≤ s/2 :=
      (show (p:ℝ) ≤ (L:ℝ) by exact_mod_cast hpL).trans (Nat.floor_le (by positivity))
    have h4leR:(4:ℝ)*(p:ℝ)^2 ≤ (D:ℝ):=by
      have hsq:(2*(p:ℝ))^2 ≤ s^2:=pow_le_pow_left₀ (by positivity) (by linarith) 2
      rw [Real.sq_sqrt hDR.le] at hsq
      linarith
    have h4leN:4*p^2 ≤ D:=by exact_mod_cast h4leR
    have h4ne:4*p^2 ≠ D:=by
      intro heq
      have hpd:p∣D:=by rw [← heq]; exact ⟨4*p,by ring⟩
      have hDz:(D:ZMod p)=0:=(ZMod.natCast_eq_zero_iff D p).mpr hpd
      rw [hDz,add_zero] at hreq
      have:Fact p.Prime:=⟨hpr⟩
      exact hr0 (eq_zero_of_pow_eq_zero hreq)
    have hresD:∃ t:ZMod p,t ≠ 0∧t^2+(D:ZMod p)=0:=⟨r,hr0,hreq⟩
    have hresm:∃ t:ZMod p,t ≠ 0∧t^2+(m:ZMod p)=0:=by
      rcases hD_eq with rfl | rfl
      · exact hresD
      · exact (split_mul_four_iff hpr hp2).mpr hresD
    exact ⟨hpr,hp2,lt_of_le_of_ne h4leN h4ne,hresm,hresD⟩
  have hSlo_card:S_lo.card ≤ 4:=by
    apply hpair4 S_lo
    intro p hp
    obtain ⟨hpS,hp4⟩:=Finset.mem_filter.mp hp
    obtain ⟨hpr,hp2,_,hrm,_⟩:=hsplit_to_m p hpS
    exact ⟨hpr,hp2,hp4,hrm⟩
  have hSmid_card:S_mid.card ≤ 29:=by
    apply hsingle29 S_mid
    intro p hp
    obtain ⟨hpR',hp2m⟩:=Finset.mem_filter.mp hp
    obtain ⟨hpS,_⟩:=Finset.mem_filter.mp hpR'
    obtain ⟨hpr,hp2,_,hrm,_⟩:=hsplit_to_m p hpS
    exact ⟨hpr,hp2,hp2m,hrm⟩
  have hSmid_wt:(∑ p∈S_mid,weight p) ≤ 1.044:=by
    have hge138:∀ p∈S_mid,138 ≤ p:=by
      intro p hp
      have hnot4:=(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      by_contra! hlt
      have:4*p^4 ≤ 4*137^4:=by
        have hp137:p ≤ 137:=by omega
        exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hp137 4)
      omega
    calc (∑ p∈S_mid,weight p) ≤ ∑ _p∈S_mid,(0.036:ℝ) :=
          Finset.sum_le_sum fun p hp => weight_le_036 (hge138 p hp)
      _ = (S_mid.card:ℝ)*0.036:=by simp
      _ ≤ 29*0.036:=mul_le_mul_of_nonneg_right (by exact_mod_cast hSmid_card) (by norm_num)
      _ = 1.044:=by norm_num
  have hShi_wt:(∑ p∈S_hi,weight p) ≤ 0.036:=by
    rcases hD_eq with hDm | hD4m
    · have hempty:S_hi = ∅:=by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        obtain ⟨hpR',hnot2⟩:=Finset.mem_filter.mp hp
        obtain ⟨hpS,_⟩:=Finset.mem_filter.mp hpR'
        have hltD:=(hsplit_to_m p hpS).2.2.1
        rw [hDm] at hltD
        exact hnot2 hltD
      rw [hempty,Finset.sum_empty]; norm_num
    · have hShi_card:S_hi.card ≤ 60:=by
        apply hsingle60 hD4m S_hi
        intro p hp
        obtain ⟨hpR',_⟩:=Finset.mem_filter.mp hp
        obtain ⟨hpS,_⟩:=Finset.mem_filter.mp hpR'
        obtain ⟨hpr,hp2,hltD,_,hrD⟩:=hsplit_to_m p hpS
        rw [hD4m] at hltD hrD
        exact ⟨hpr,hp2,hltD,hrD⟩
      have hge18k:∀ p∈S_hi,18000 ≤ p:=by
        intro p hp
        have hnot2:=(Finset.mem_filter.mp hp).2
        by_contra! hlt
        have:4*p^2 ≤ 4*17999^2:=by
          have:p ≤ 17999:=by omega
          exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left this 2)
        omega
      calc (∑ p∈S_hi,weight p) ≤ ∑ _p∈S_hi,(0.0006:ℝ) :=
            Finset.sum_le_sum fun p hp => weight_le_0006 (hge18k p hp)
        _ = (S_hi.card:ℝ)*0.0006:=by simp
        _ ≤ 60*0.0006:=mul_le_mul_of_nonneg_right (by exact_mod_cast hShi_card) (by norm_num)
        _ = 0.036:=by norm_num
  have hlogs_eq:Real.log (s/2)=t/2-2*Real.log 2:=by
    dsimp [t,q,s]
    have hmul:((4*D:ℕ):ℝ)=(4:ℝ)*(D:ℝ):=by push_cast; ring
    rw [hmul,Real.log_mul (by norm_num) hDR.ne',Real.log_div hs0.ne' (by norm_num),
        Real.log_sqrt hDR.le,show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    ring
  have hlogs_lo:0.43*t ≤ Real.log (s/2):=by linarith only [hlogs_eq,hlog2,ht]
  have hlogs_hi:Real.log (s/2) ≤ t/2:=by linarith only [hlogs_eq,Real.log_pos (by norm_num:(1:ℝ) < 2)]
  have hchord:y^2 ≤ (9*y-20*t)*t:=by nlinarith only [hylo,hyhi]
  have hnum_ub:Real.log (s/2)+(y^2-Real.log (s/2)^2)/2 ≤
      t/2+((9*y-20*t)*t-(0.43*t)^2)/2:=by
    have hsq_lo:(0.43*t)^2 ≤ Real.log (s/2)^2 :=
      pow_le_pow_left₀ (by positivity) hlogs_lo 2
    linarith only [hlogs_hi,hchord,hsq_lo]
  have hsplit_of_C:∀ {C:ℝ},0 < C → (h:ℝ)*C*t ≤ s →
      S ≤ (3.1416/C)*(1/2+(9*y-20.1849*t)/2):=by
    intro C hC hCs
    have hSc:=habel_of_C hC hCs (le_refl _) (show s/2 ≤ (R:ℝ) by linarith)
    rw [Nat.floor_natCast] at hSc
    have hnonneg:0 ≤ Real.log (s/2)+(y^2-Real.log (s/2)^2)/2:=by
      have:Real.log (s/2)^2 ≤ y^2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      linarith
    have hcoeff:Real.pi/(C*t) ≤ 3.1416/(C*t) :=
      div_le_div_of_nonneg_right hpi.le (by positivity)
    have h1:S ≤ 3.1416/(C*t)*(t/2+((9*y-20*t)*t-(0.43*t)^2)/2):=by
      calc S ≤ Real.pi/(C*t)*(Real.log (s/2)+(y^2-Real.log (s/2)^2)/2):=hSc
        _ ≤ 3.1416/(C*t)*(Real.log (s/2)+(y^2-Real.log (s/2)^2)/2) :=
            mul_le_mul_of_nonneg_right hcoeff hnonneg
        _ ≤ 3.1416/(C*t)*(t/2+((9*y-20*t)*t-(0.43*t)^2)/2) :=
            mul_le_mul_of_nonneg_left hnum_ub (by positivity)
    have hsimp:3.1416/(C*t)*(t/2+((9*y-20*t)*t-(0.43*t)^2)/2) =
        (3.1416/C)*(1/2+(9*y-20.1849*t)/2):=by field_simp; ring
    linarith
  have hpR1:y-7/3 < total R:=hpR.1
  have hI_ub:I ≤ 9/16*y+25/96*t+25/24*Real.log 2+79/18+1/20:=by
    have herr':I/(2*((R/12:ℕ):ℝ))+6*y/R ≤ 1/20:=herr
    linarith only [hdet,herr']
  by_cases hDsmall:D < 100280245065
  · have hEsub:E_ram ⊆ insert 2 ((Nat.primeFactors D).filter (· ≠ 2)):=by
      intro p hp
      have hp':=Finset.mem_filter.mp hp
      have hprime:p.Prime:=(Nat.mem_primesLE.mp hp'.1).2
      by_cases h2:p=2
      · exact Finset.mem_insert.mpr (Or.inl h2)
      · apply Finset.mem_insert_of_mem
        refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime,?_,hD0.ne'⟩,h2⟩
        by_contra hnd
        have hp2:2 < p:=by have:=hprime.two_le; omega
        have hne0:(-(D:ZMod p)) ≠ 0:=by
          intro hz
          exact hnd ((ZMod.natCast_eq_zero_iff D p).mp (neg_eq_zero.mp hz))
        by_cases hsq:IsSquare (-(D:ZMod p))
        · obtain ⟨r,hr⟩:=hsq
          have hr0:r ≠ 0:=by intro h0; rw [h0,mul_zero] at hr; exact hne0 hr
          apply hp'.2.2
          exact ⟨hprime,hp2,r,hr0,by rw [sq,← hr,neg_add_cancel]⟩
        · apply hp'.2.1
          intro r hr
          apply hsq
          exact ⟨r,by rw [← sq]; simpa using hr.symm⟩
    have hr9:=odd_primeFactors_le_nine hD0 hDsmall
    have hEcard:E_ram.card ≤ 10:=by
      calc E_ram.card ≤ (insert 2 ((Nat.primeFactors D).filter (· ≠ 2))).card:=Finset.card_le_card hEsub
        _ ≤ ((Nat.primeFactors D).filter (· ≠ 2)).card+1:=Finset.card_insert_le _ _
        _ ≤ 10:=by omega
    have hdisj:Disjoint E_ram S_lo:=by
      rw [Finset.disjoint_left]
      intro p hpE hpS
      have hns:=(Finset.mem_filter.mp hpE).2.2
      have hsp:=(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hpS).1).1).2
      exact hns hsp
    have hUcard:(E_ram ∪ S_lo).card ≤ 14:=by
      rw [Finset.card_union_of_disjoint hdisj]; omega
    have hUpr:∀ p∈E_ram ∪ S_lo,p.Prime:=by
      intro p hp
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact (Nat.mem_primesLE.mp (Finset.mem_filter.mp h1).1).2
      · exact (hsplit_to_m p (Finset.mem_filter.mp h2).1).1
    have hUwt:(∑ p∈E_ram,weight p)+(∑ p∈S_lo,weight p) ≤ 2.74:=by
      rw [← Finset.sum_union hdisj]
      exact sum_weight_card_le_14 hUpr hUcard
    have hS28:=hsplit_of_C (C:=28) (by norm_num) hC28
    have hrem_ub:(∑ p∈E_ram,weight p)+(∑ p∈S_small,weight p) ≤ 2.74+1.044+0.036:=by
      linarith only [hS_split,hUwt,hSmid_wt,hShi_wt]
    linarith only [hpR1,htotal_decomp,hI_ub,hrem_ub,hS28,hyhi,ht,hlog2]
  · have hDbig:100280245065 ≤ D:=by omega
    have hlogD1_ge:((2666:ℕ):ℝ)/((100:ℕ):ℝ) ≤ Real.log ((4*100280245065:ℕ):ℝ) :=
      log_ge_of_nat (4*100280245065) 39 2666 100 (by norm_num) (by decide) (by norm_num)
    have hlogD1_le:Real.log ((4*100280245065:ℕ):ℝ) ≤ ((2677:ℕ):ℝ)/((100:ℕ):ℝ) :=
      log_le_of_nat (4*100280245065) 39 2677 100 (by norm_num) (by decide) (by norm_num)
    have hsqD1:(316670:ℝ) ≤ Real.sqrt ((100280245065:ℕ):ℝ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hC64:(h:ℝ)*64*t ≤ s:=by
      have h120:(h:ℝ) ≤ 120:=by exact_mod_cast hh_le
      have hbase:(h:ℝ)*64*Real.log ((4*100280245065:ℕ):ℝ) ≤ Real.sqrt ((100280245065:ℕ):ℝ):=by
        have h1:(h:ℝ)*64*Real.log ((4*100280245065:ℕ):ℝ) ≤ (120*64)*(((2677:ℕ):ℝ)/((100:ℕ):ℝ)) :=
          mul_le_mul (by linarith only [h120]) hlogD1_le
            ((by norm_num:(0:ℝ) ≤ ((2666:ℕ):ℝ)/((100:ℕ):ℝ)).trans hlogD1_ge) (by norm_num)
        exact h1.trans ((by norm_num:((120*64)*(((2677:ℕ):ℝ)/((100:ℕ):ℝ)):ℝ) ≤ 316670).trans hsqD1)
      exact density_of_base (D0:=100280245065) (by norm_num) hDbig (by positivity)
        ((by norm_num:(2:ℝ) ≤ ((2666:ℕ):ℝ)/((100:ℕ):ℝ)).trans hlogD1_ge) hbase
    have ht_big:(2666/100:ℝ) ≤ t:=by
      have hle:((4*100280245065:ℕ):ℝ) ≤ ((4*D:ℕ):ℝ):=by
        exact_mod_cast (show 4*100280245065 ≤ 4*D by omega)
      have h1:=hlogD1_ge.trans (Real.log_le_log (by positivity) hle)
      exact (by norm_num:(2666/100:ℝ) ≤ ((2666:ℕ):ℝ)/((100:ℕ):ℝ)).trans h1
    have hS64:=hsplit_of_C (C:=64) (by norm_num) hC64
    have hW:=exceptional_weight hD0 R
    change (∑ p∈E_ram,weight p) ≤ Real.log (D:ℝ)/4+1 at hW
    have hlogD:Real.log (D:ℝ) ≤ t:=Real.log_le_log hDR hDqR
    have hSlo_wt:(∑ p∈S_lo,weight p) ≤ 1.52:=by
      calc (∑ p∈S_lo,weight p) ≤ ∑ _p∈S_lo,(0.38:ℝ) :=
            Finset.sum_le_sum fun p hp => weight_le_38 (hsplit_to_m p (Finset.mem_filter.mp hp).1).1
        _ = (S_lo.card:ℝ)*0.38:=by simp
        _ ≤ 4*0.38:=mul_le_mul_of_nonneg_right (by exact_mod_cast hSlo_card) (by norm_num)
        _ = 1.52:=by norm_num
    have hW_ub:(∑ p∈E_ram,weight p) ≤ t/4+1:=by linarith only [hW,hlogD]
    have hSm_ub:(∑ p∈S_small,weight p) ≤ 1.52+1.044+0.036:=by
      linarith only [hS_split,hSlo_wt,hSmid_wt,hShi_wt]
    have htot_ub:y-7/3 < I+S+(t/4+1)+(1.52+1.044+0.036):=by
      linarith only [hpR1,htotal_decomp,hW_ub,hSm_ub]
    linarith only [htot_ub,hI_ub,hS64,hylo,ht_big,hlog2]
theorem contra_large_mod8_3 {m h:ℕ} (hm:1431306240 < m) (hh_pos:0 < h) (hh_le:h ≤ 60)
    (hcard:∀ X:ℕ,Real.sqrt (m:ℝ)/4 ≤ (X:ℝ) → ∀ P:Finset ℕ,
      (∀ p∈P,p.Prime∧2 < p∧p ≤ X ∧
        ∃ t:ZMod p,t ≠ 0∧t^2+(m:ZMod p)=0) →
      (P.card:ℝ) ≤ Real.pi*(h:ℝ)*((X:ℝ)/Real.sqrt (m:ℝ)))
    (hpair4:∀ P:Finset ℕ,(∀ p∈P,p.Prime∧2 < p∧4*p^4 < m ∧
      ∃ t:ZMod p,t ≠ 0∧t^2+(m:ZMod p)=0) → P.card ≤ 4)
    (hsingle29:∀ P:Finset ℕ,(∀ p∈P,p.Prime∧2 < p∧4*p^2 < m ∧
      ∃ t:ZMod p,t ≠ 0∧t^2+(m:ZMod p)=0) → P.card ≤ 29) :
    False:=by
  have hlog0_ge:((2243:ℕ):ℝ)/((100:ℕ):ℝ) ≤ Real.log ((4*1431306240:ℕ):ℝ) :=
    log_ge_of_nat (4*1431306240) 32 2243 100 (by norm_num) (by decide) (by norm_num)
  have hlog0_le:Real.log ((4*1431306240:ℕ):ℝ) ≤ ((22514:ℕ):ℝ)/((1000:ℕ):ℝ) :=
    log_le_of_nat (4*1431306240) 32 22514 1000 (by norm_num) (by decide) (by norm_num)
  have hsq0:(37832:ℝ) ≤ Real.sqrt ((1431306240:ℕ):ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hC28:(h:ℝ)*28*Real.log ((4*m:ℕ):ℝ) ≤ Real.sqrt (m:ℝ):=by
    have hhR:(h:ℝ) ≤ 60:=by exact_mod_cast hh_le
    have hbase:(h:ℝ)*28*Real.log ((4*1431306240:ℕ):ℝ) ≤ Real.sqrt ((1431306240:ℕ):ℝ):=by
      have h1:(h:ℝ)*28*Real.log ((4*1431306240:ℕ):ℝ) ≤ (60*28)*(((22514:ℕ):ℝ)/((1000:ℕ):ℝ)) :=
        mul_le_mul (by linarith only [hhR]) hlog0_le
          ((by norm_num:(0:ℝ) ≤ ((2243:ℕ):ℝ)/((100:ℕ):ℝ)).trans hlog0_ge) (by norm_num)
      exact h1.trans ((by norm_num:((60*28)*(((22514:ℕ):ℝ)/((1000:ℕ):ℝ)):ℝ) ≤ 37832).trans hsq0)
    exact density_of_base (D0:=1431306240) (by norm_num) (by omega) (by positivity)
      ((by norm_num:(2:ℝ) ≤ ((2243:ℕ):ℝ)/((100:ℕ):ℝ)).trans hlog0_ge) hbase
  have hlog_lo:22.43 ≤ Real.log ((4*m:ℕ):ℝ):=by
    have hle:((4*1431306240:ℕ):ℝ) ≤ ((4*m:ℕ):ℝ):=by
      exact_mod_cast (show 4*1431306240 ≤ 4*m by omega)
    have h1:=hlog0_ge.trans (Real.log_le_log (by positivity) hle)
    exact (by norm_num:(22.43:ℝ) ≤ ((2243:ℕ):ℝ)/((100:ℕ):ℝ)).trans h1
  exact contra_core (by omega) (Or.inl rfl) hh_pos (by omega) hC28 hlog_lo hcard hpair4 hsingle29
    (fun h4 => by omega)
theorem contra_large_mod4 {m h:ℕ} (hm:1635778560 < m) (hh_pos:0 < h) (hh_le:h ≤ 120)
    (hcard:∀ X:ℕ,Real.sqrt ((4*m:ℕ):ℝ)/4 ≤ (X:ℝ) → ∀ P:Finset ℕ,
      (∀ p∈P,p.Prime∧2 < p∧p ≤ X ∧
        ∃ t:ZMod p,t ≠ 0∧t^2+((4*m:ℕ):ZMod p)=0) →
      (P.card:ℝ) ≤ Real.pi*(h:ℝ)*((X:ℝ)/Real.sqrt ((4*m:ℕ):ℝ)))
    (hpair4:∀ P:Finset ℕ,(∀ p∈P,p.Prime∧2 < p∧4*p^4 < m ∧
      ∃ t:ZMod p,t ≠ 0∧t^2+(m:ZMod p)=0) → P.card ≤ 4)
    (hsingle29:∀ P:Finset ℕ,(∀ p∈P,p.Prime∧2 < p∧4*p^2 < m ∧
      ∃ t:ZMod p,t ≠ 0∧t^2+(m:ZMod p)=0) → P.card ≤ 29)
    (hsingle60:∀ P:Finset ℕ,(∀ p∈P,p.Prime∧2 < p∧4*p^2 < 4*m ∧
      ∃ t:ZMod p,t ≠ 0∧t^2+((4*m:ℕ):ZMod p)=0) → P.card ≤ 60) :
    False:=by
  have hlog0_ge:((2394:ℕ):ℝ)/((100:ℕ):ℝ) ≤ Real.log ((4*6543114240:ℕ):ℝ) :=
    log_ge_of_nat (4*6543114240) 35 2394 100 (by norm_num) (by decide) (by norm_num)
  have hlog0_le:Real.log ((4*6543114240:ℕ):ℝ) ≤ ((24022:ℕ):ℝ)/((1000:ℕ):ℝ) :=
    log_le_of_nat (4*6543114240) 35 24022 1000 (by norm_num) (by decide) (by norm_num)
  have hsq0:(80889:ℝ) ≤ Real.sqrt ((6543114240:ℕ):ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hC28:(h:ℝ)*28*Real.log ((4*(4*m):ℕ):ℝ) ≤ Real.sqrt ((4*m:ℕ):ℝ):=by
    have hhR:(h:ℝ) ≤ 120:=by exact_mod_cast hh_le
    have hbase:(h:ℝ)*28*Real.log ((4*6543114240:ℕ):ℝ) ≤ Real.sqrt ((6543114240:ℕ):ℝ):=by
      have h1:(h:ℝ)*28*Real.log ((4*6543114240:ℕ):ℝ) ≤ (120*28)*(((24022:ℕ):ℝ)/((1000:ℕ):ℝ)) :=
        mul_le_mul (by linarith only [hhR]) hlog0_le
          ((by norm_num:(0:ℝ) ≤ ((2394:ℕ):ℝ)/((100:ℕ):ℝ)).trans hlog0_ge) (by norm_num)
      exact h1.trans ((by norm_num:((120*28)*(((24022:ℕ):ℝ)/((1000:ℕ):ℝ)):ℝ) ≤ 80889).trans hsq0)
    exact density_of_base (D0:=6543114240) (by norm_num) (by omega) (by positivity)
      ((by norm_num:(2:ℝ) ≤ ((2394:ℕ):ℝ)/((100:ℕ):ℝ)).trans hlog0_ge) hbase
  have hlog_lo:22.43 ≤ Real.log ((4*(4*m):ℕ):ℝ):=by
    have hle:((4*6543114240:ℕ):ℝ) ≤ ((4*(4*m):ℕ):ℝ):=by
      exact_mod_cast (show 4*6543114240 ≤ 4*(4*m) by omega)
    have h1:=hlog0_ge.trans (Real.log_le_log (by positivity) hle)
    exact (by norm_num:(22.43:ℝ) ≤ ((2394:ℕ):ℝ)/((100:ℕ):ℝ)).trans h1
  exact contra_core (by omega) (Or.inr rfl) hh_pos hh_le hC28 hlog_lo hcard hpair4 hsingle29
    (fun _ => hsingle60)
end A095811DetBridge
namespace CensusTheory
open Finset
open scoped Classical
def forms (D:ℕ):Set (ℕ × ℤ × ℕ) :=
    {q | 0 < q.1∧q.1 ≤ q.2.2∧q.2.1.natAbs ≤ q.1 ∧
      ((q.2.1.natAbs=q.1∨q.1=q.2.2) → 0 ≤ q.2.1) ∧
      (4:ℤ)*(q.1:ℤ)*(q.2.2:ℤ)-q.2.1^2=(D:ℤ) ∧
      Nat.gcd q.1 (Nat.gcd q.2.1.natAbs q.2.2)=1}
theorem forms_finite (D:ℕ):(forms D).Finite:=by
  apply ((Set.finite_Icc 0 D).prod ((Set.finite_Icc (-(D:ℤ)) D).prod (Set.finite_Icc 0 D))).subset
  rintro ⟨a,b,c⟩ ⟨ha,hac,hb,_,hD,_⟩
  change 4*(a:ℤ)*c-b^2=(D:ℤ) at hD
  change 0 < a at ha
  change b.natAbs ≤ a at hb
  change a ≤ c at hac
  have hc:(c:ℤ) ≤ D:=by
    have h1:b^2 ≤ (a:ℤ)^2:=sq_le_sq' (by omega) (by omega)
    nlinarith only [h1,hD,mul_le_mul_of_nonneg_left (show (a:ℤ) ≤ c by omega) (show (0:ℤ) ≤ a by omega),
      mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ a by omega) (show (0:ℤ) ≤ c by omega)]
  simp only [Set.mem_prod,Set.mem_Icc]
  omega
private theorem residue_four (x:ℤ) :
    x^2 % 4=0∧x%2=0∨x^2 % 4=1∧x%2=1:=by
  have hh:x%2=0∨x%2=1:=by omega
  rcases hh with h|h
  · have he:x^2=4*(x/2)^2:=by
      conv_lhs => rw [show x=2*(x/2) by omega]
      ring
    omega
  · have he:x^2=4*((x/2)^2+x/2)+1:=by
      conv_lhs => rw [show x=2*(x/2)+1 by omega]
      ring
    omega
private theorem h_center {a:ℤ} (ha:0 < a) (b:ℤ) :
    ∃ r:ℤ,-a < b-2*a*r∧b-2*a*r ≤ a:=by
  use (b+a-1)/(2*a)
  have he:=Int.emod_add_mul_ediv (b+a-1) (2*a)
  have h₀:=Int.emod_nonneg (b+a-1) (show 2*a≠0 by omega)
  have h₁:=Int.emod_lt_of_pos (b+a-1) (show 0<2*a by omega)
  constructor <;> omega
private def Pr (a b c:ℤ):Prop :=
  ∀ d:ℤ,d∣a → d∣b → d∣c → d∣1
private theorem pr_gcd {a b c:ℤ} (h:Pr a b c) :
    Int.gcd a (Int.gcd b c)=1:=by
  have ha:=Int.gcd_dvd_left a (Int.gcd b c)
  have hd:=Int.gcd_dvd_right a (Int.gcd b c)
  have he:=h _ ha (hd.trans (Int.gcd_dvd_left b c)) (hd.trans (Int.gcd_dvd_right b c))
  exact Nat.dvd_one.mp (by exact_mod_cast he)
private theorem shift_pr {a b c:ℤ} (h:Pr a b c) (r:ℤ) :
    Pr a (b-2*a*r) (c-b*r+a*r^2):=by
  intro d ha hb hc
  have hb':d∣b:=by
    have:=dvd_add hb (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha 2) r)
    rwa [sub_add_cancel] at this
  have hc':d∣c:=by
    have:=dvd_add (dvd_sub hc (dvd_mul_of_dvd_left ha (r^2))) (dvd_mul_of_dvd_left hb' r)
    rwa [add_sub_cancel_right,sub_add_cancel] at this
  exact h d ha hb' hc'
private theorem coprime_prime {p:ℕ} (hp:p.Prime) {t:ℤ} (ht:¬ (p:ℤ)∣t) :
    IsCoprime t (p:ℤ):=by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  have hd:=Int.gcd_dvd_right t (p:ℤ)
  rcases (Nat.dvd_prime hp).mp (by exact_mod_cast hd:Int.gcd t (p:ℤ)∣p) with h|h
  · exact h
  · exact False.elim (ht (h ▸ Int.gcd_dvd_left t (p:ℤ)))
private theorem split_aux {n:ℕ} (h4:n%4=0∨n%4=3)
    {a t:ℤ} (ha:0 < a) (ho:IsCoprime 2 a)
    (ht:IsCoprime t a) (hd:a∣t^2+(n:ℤ)) :
    ∃ b c:ℤ,b^2-4*a*c= -(n:ℤ)∧IsCoprime b a∧(a∣b-t) ∧ -a < b∧b ≤ a:=by
  have hodd:a%2=1:=by
    obtain ⟨u,v,huv⟩:=ho
    by_contra he
    have hh:(2:ℤ)∣a:=by omega
    have hi:=dvd_add (dvd_mul_of_dvd_right (dvd_refl (2:ℤ)) u) (dvd_mul_of_dvd_right hh v)
    rw [huv] at hi
    omega
  let z:ℤ:=n%4
  let w:=t+a*(t+z)
  have hw:w%2=z%2:=by
    dsimp only [w]
    rw [Int.add_emod,Int.mul_emod,hodd,one_mul,Int.add_emod t z]
    omega
  obtain ⟨r,hr⟩:=h_center ha w
  let b:=w-2*a*r
  have hb:b%2=z%2:=by unfold b; rw [mul_assoc]; omega
  have hdiv4:(4:ℤ)∣b^2+(n:ℤ):=by
    have:=residue_four b
    dsimp only [z] at hb
    omega
  let j:=t+z-2*r
  have he:b=t+a*j:=by dsimp only [b,w,j]; ring
  have hdiva:a∣b^2+(n:ℤ):=by
    rw [show b^2+(n:ℤ)=t^2+n+a*(2*t*j+a*j^2) by rw [he]; ring]
    exact dvd_add hd (dvd_mul_right _ _)
  have hc:IsCoprime (4:ℤ) a:=by
    rw [show (4:ℤ)=2^2 by decide]
    exact ho.pow_left
  obtain ⟨c,hc⟩:=hc.mul_dvd hdiv4 hdiva
  refine ⟨b,c,by linarith only [hc],?_,⟨j,by rw [he]; ring⟩,hr⟩
  obtain ⟨u,v,huv⟩:=ht
  exact ⟨u,v-u*j,by rw [he]; linear_combination huv⟩
private theorem pr_cop {a b:ℤ} (h:IsCoprime b a) (c:ℤ):Pr a b c:=by
  intro d ha hb _
  obtain ⟨u,v,h⟩:=h
  rw [← h]
  exact dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_right ha _)
private def Mark (p a b c x y t:ℤ):Prop :=
  a*x^2+b*x*y+c*y^2=p∧IsCoprime x y ∧
  p∣2*a*x+(b+t)*y∧p∣(b-t)*x+2*c*y
private theorem shear {p a b c x y t:ℤ} (h:Mark p a b c x y t) (r:ℤ) :
    Mark p a (b-2*a*r) (c-b*r+a*r^2) (x+r*y) y t:=by
  obtain ⟨hv,⟨u,v,huv⟩,⟨j,hj⟩,⟨k,hk⟩⟩:=h
  refine ⟨?_,⟨u,v-u*r,?_⟩,⟨j,?_⟩,⟨k-r*j,?_⟩⟩
  · linear_combination hv
  · linear_combination huv
  · linear_combination hj
  · linear_combination hk-r*hj
private theorem turn {p a b c x y t:ℤ} (h:Mark p a b c x y t) :
    Mark p c (-b) a (-y) x t:=by
  obtain ⟨hv,⟨u,v,huv⟩,⟨j,hj⟩,⟨k,hk⟩⟩:=h
  refine ⟨?_,⟨-v,u,?_⟩,⟨-k,?_⟩,⟨j,?_⟩⟩
  · linear_combination hv
  · linear_combination huv
  · linear_combination -hk
  · linear_combination hj
private def Candidate (n p a:ℕ) (t:ℤ):Prop :=
  0 < (a:ℤ) ∧ ∃ b c x y:ℤ,b^2-4*(a:ℤ)*c = -(n:ℤ) ∧
    Pr a b c∧Mark p a b c x y t
private def Rep (f:ℕ × ℤ × ℕ) (p:ℕ) (t:ℤ):Prop :=
  ∃ x y:ℤ,Mark p f.1 f.2.1 f.2.2 x y t
private theorem reduce {n p:ℕ} {t:ℤ} (hn:0 < n) (hex:∃ a:ℕ,Candidate n p a t) :
    ∃ f∈forms n,Rep f p t:=by
  classical
  let m:=Nat.find hex
  obtain ⟨ha,b,c,x,y,hD,hP,hval⟩:Candidate n p m t:=Nat.find_spec hex
  let a:=(m:ℤ)
  let r:=(b+a-1)/(2*a)
  let B:=b-2*a*r
  have hr:-a < B∧B ≤ a:=by
    have he:=Int.emod_add_mul_ediv (b+a-1) (2*a)
    have h₀:=Int.emod_nonneg (b+a-1) (show 2*a≠0 by dsimp [a]; omega)
    have h₁:=Int.emod_lt_of_pos (b+a-1) (show 0<2*a by dsimp [a]; omega)
    dsimp only [B,r]
    omega
  let C:=c-b*r+a*r^2
  let X:=x+r*y
  have hd:B^2-4*a*C = -(n:ℤ):=by
    dsimp only [B,C,a]
    linear_combination hD
  have hpr:Pr a B C:=shift_pr hP r
  have hv:Mark p a B C X y t:=shear hval r
  have hc:0 < C:=by
    by_contra! h
    have hh:0 < (n:ℤ):=by exact_mod_cast hn
    nlinarith only [hh,hd,sq_nonneg B,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a from ha.le) h]
  have hmin:a ≤ C:=by
    have hcand:Candidate n p C.toNat t:=by
      unfold Candidate
      rw [Int.toNat_of_nonneg hc.le]
      refine ⟨hc,-B,a,-y,X,?_,fun d h₁ h₂ h₃ => hpr d h₃ (dvd_neg.mp h₂) h₁,turn hv⟩
      linear_combination hd
    have h:=Nat.find_min' hex hcand
    change m ≤ C.toNat at h
    unfold a
    omega
  have done (b' x' y':ℤ) (hb:b'.natAbs ≤ m) (hs:b'.natAbs=m∨a=C → 0 ≤ b')
      (hd':b'^2-4*a*C= -(n:ℤ)) (hp':Pr a b' C) (hv':Mark p a b' C x' y' t) :
      ∃ f∈forms n,Rep f p t:=by
    refine ⟨(m,b',C.toNat),?_,x',y',?_⟩
    · simp only [forms,Set.mem_ofPred_eq]
      have hgc:Nat.gcd (m:ℤ).natAbs (Nat.gcd b'.natAbs C.natAbs)=1:=by
        simpa [a,Int.gcd] using pr_gcd hp'
      rw [Int.natAbs_natCast,show C.natAbs=C.toNat by omega] at hgc
      dsimp [a] at hs hmin hd'
      refine ⟨by omega,by omega,hb,fun h => hs (by omega),?_,hgc⟩
      rw [Int.toNat_of_nonneg hc.le]
      linarith only [hd']
    · change Mark p m b' (C.toNat:ℤ) x' y' t
      rwa [Int.toNat_of_nonneg hc.le]
  by_cases h:a=C∧B<0
  · have hh:=turn hv
    rw [← h.1] at hh
    have hp:Pr a (-B) C:=fun d h₁ h₂ h₃ => hpr d h₁ (dvd_neg.mp h₂) h₃
    refine done (-B) (-y) X (by dsimp [a] at hr; omega) (by intro; omega)
      (by rwa [neg_sq]) hp ?_
    rwa [← h.1]
  · exact done B X y (by dsimp [a] at hr; omega) (by dsimp [a] at h hr ⊢; omega) hd hpr hv
private theorem marked_form {n p:ℕ} (hn:0 < n) (h4:n%4=0∨n%4=3)
    {t:ℤ} (hp:0 < (p:ℤ)) (ho:IsCoprime 2 (p:ℤ)) (ht:IsCoprime t (p:ℤ))
    (hd:(p:ℤ)∣t^2+n) :
    ∃ f∈forms n,Rep f p t:=by
  obtain ⟨b,c,hD,hcop,hb,_⟩:=split_aux h4 hp ho ht hd
  refine reduce hn ⟨p,hp,b,c,1,0,hD,pr_cop hcop c,by simp [Mark,hb];exact ⟨1,0,by norm_num⟩⟩
private theorem same_mark {a b c p q x y u v t w:ℤ}
    (h:Mark p a b c x y t) (g:Mark q a b c u v w)
    (hz:x*v-y*u=0):p=q∧p∣t-w:=by
  obtain ⟨he,⟨j,k,hjk⟩,hl,hr⟩:=h
  obtain ⟨ge,⟨l,m,hlm⟩,gl,gr⟩:=g
  let d:=j*u+k*v
  have hd:u=d*x:=by
    dsimp [d]
    linear_combination -u*hjk-k*hz
  have hv:v=d*y:=by
    dsimp [d]
    linear_combination -v*hjk+j*hz
  have hd1:d∣1:=⟨l*x+m*y,by linear_combination -hlm+l*hd+m*hv⟩
  have hd2:d^2=1:=by
    have ha:d.natAbs∣1:=by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hd1
    have:=Nat.dvd_one.mp ha
    rcases (show d=1∨d= -1 by omega) with h|h <;> rw [h] <;> norm_num
  have hpq:p=q:=by
    rw [hd,hv] at ge
    linear_combination ge-d^2*he-p*hd2
  rw [← hpq] at gl gr ⊢
  have hu:p∣(t-w)*u:=by
    have H:=dvd_sub gr (dvd_mul_of_dvd_right hr d)
    rw [show (b-w)*u+2*c*v-d*((b-t)*x+2*c*y)=(t-w)*u by rw [hd,hv];ring] at H
    exact H
  have hw:p∣(t-w)*v:=by
    have H:=dvd_sub (dvd_mul_of_dvd_right hl d) gl
    rw [show d*(2*a*x+(b+t)*y)-(2*a*u+(b+w)*v)=(t-w)*v by rw [hd,hv];ring] at H
    exact H
  refine ⟨rfl,?_⟩
  rw [show t-w=l*((t-w)*u)+m*((t-w)*v) by linear_combination -(t-w)*hlm]
  exact dvd_add (dvd_mul_of_dvd_right hu l) (dvd_mul_of_dvd_right hw m)
private theorem interval_packing {ι:Type*} [Fintype ι] {B:ℝ} (f:ι → ℝ)
    (hn:∀ i,0 ≤ f i) (hb:∀ i,f i ≤ B)
    (hgap:∀ i j,i ≠ j → 1 ≤ |f i-f j|) :
    Fintype.card ι ≤ ⌊B⌋₊+1:=by
  let index (i:ι):Fin (⌊B⌋₊+1) :=
    ⟨⌊f i⌋₊,Nat.lt_succ_of_le (Nat.floor_mono (hb i))⟩
  have hinj:Function.Injective index:=by
    intro i j hij
    by_contra hne
    have he:⌊f i⌋₊=⌊f j⌋₊:=congrArg Fin.val hij
    have hi:=Nat.floor_le (hn i)
    have hj:=Nat.floor_le (hn j)
    have hti:=Nat.lt_floor_add_one (f i)
    have htj:=Nat.lt_floor_add_one (f j)
    rw [he] at hi hti
    have hlt:|f i-f j| < 1:=abs_lt.mpr ⟨by linarith,by linarith⟩
    exact (not_lt_of_ge (hgap i j hne)) hlt
  simpa using Fintype.card_le_of_injective index hinj
private theorem polar_any {u v:ℝ} (hu:0 < u)  :
    ∃ r t:ℝ,0 < r ∧ -(Real.pi/2) < t∧t < Real.pi/2 ∧
      r^2=u^2+v^2∧r*Real.cos t=u∧r*Real.sin t=v:=by
  let w:=1+(v/u)^2
  have hw:0 < w:=by unfold w; positivity
  have hs:0 < Real.sqrt w:=by positivity
  refine ⟨u*Real.sqrt w,Real.arctan (v/u),by positivity,
    Real.neg_pi_div_two_lt_arctan _,Real.arctan_lt_pi_div_two _,?_,?_,?_⟩
  · rw [mul_pow,Real.sq_sqrt hw.le]
    dsimp only [w]
    field_simp
  · rw [Real.cos_arctan]
    change u*Real.sqrt w*(1/Real.sqrt w) = _
    field_simp
  · rw [Real.sin_arctan]
    change u*Real.sqrt w*(v/u/Real.sqrt w) = _
    field_simp
private theorem polar_signed {u v:ℝ} (h:0 < u^2+v^2) :
    ∃ r t:ℝ,-(Real.pi/2) < t∧t ≤ Real.pi/2 ∧
      r^2=u^2+v^2∧r*Real.cos t=u∧r*Real.sin t=v:=by
  rcases lt_trichotomy 0 u with h|h|h
  · obtain ⟨r,t,_,ht,ht',he,hc,hs⟩:=polar_any (v:=v) h
    exact ⟨r,t,ht,ht'.le,he,hc,hs⟩
  · subst u
    exact ⟨v,Real.pi/2,by linarith [Real.pi_pos],le_rfl,by simp,by simp,by simp⟩
  · obtain ⟨r,t,_,ht,ht',he,hc,hs⟩:=polar_any (v:=-v) (neg_pos.mpr h)
    exact ⟨-r,t,ht,ht'.le,by simpa using he,by simp [hc],by simp [hs]⟩
private theorem circle {ι:Type*} (P:Finset ι) (u v:ι → ℝ) {A B:ℝ} (hA:0 < A) (hB:0 < B)
    (hB1:1 ≤ Real.pi*B)
    (hn:∀ i∈P,0 < u i^2+v i^2∧u i^2+v i^2 ≤ A*B)
    (hd:∀ i∈P,∀ j∈P,i ≠ j → A ≤ |u i*v j-v i*u j|) :
    (P.card:ℝ) ≤ Real.pi*B:=by
  classical
  rcases P.eq_empty_or_nonempty with h|⟨k,hk⟩
  · rw [h,Finset.card_empty,Nat.cast_zero]; positivity
  choose r t ht ht' he hcos hsin using
    fun i:P => polar_signed (v:=v i) (hn i i.property).1
  have hr2 (i:P):(r i)^2 ≤ A*B:=(he i).trans_le (hn i i.property).2
  have gap (i j:P) (hij:i ≠ j):1 ≤ B*|Real.sin (t j-t i)|:=by
    have hdet:=hd i i.property j j.property (fun e => hij (Subtype.ext e))
    rw [← hcos i,← hsin j,← hsin i,← hcos j,
      show r i*Real.cos (t i)*(r j*Real.sin (t j))-r i*Real.sin (t i)*(r j*Real.cos (t j)) =
        r i*r j*Real.sin (t j-t i) by rw [Real.sin_sub]; ring,
      abs_mul] at hdet
    have hb:|r i*r j| ≤ A*B:=by
      rw [abs_le]
      constructor <;> nlinarith only [hr2 i,hr2 j,sq_nonneg (r i-r j),sq_nonneg (r i+r j)]
    apply le_of_mul_le_mul_left _ hA
    rw [mul_one,← mul_assoc]
    exact hdet.trans (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
  have hi:(univ:Finset P).Nonempty:=⟨⟨k,hk⟩,mem_univ _⟩
  obtain ⟨l,_,hl⟩:=Finset.exists_min_image univ t hi
  let f (i:P):=B*(t i-t l)
  have h0 (i:P):0 ≤ f i:=mul_nonneg hB.le (sub_nonneg.mpr (hl i (mem_univ _)))
  have h1 (i:P):f i ≤ Real.pi*B-1:=by
    by_cases h:l=i
    · simp [f,h];linarith
    have hh:=gap l i h
    rw [← Real.sin_pi_sub] at hh
    have hpos:0 ≤ Real.pi-(t i-t l):=by linarith [ht l,ht' i]
    have hb:=hh.trans (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs hB.le)
    rw [abs_of_nonneg hpos] at hb
    dsimp [f]
    linarith
  have h2 (i j:P) (hij:i ≠ j):1 ≤ |f i-f j|:=by
    rw [abs_sub_comm,show f j-f i=B*(t j-t i) by dsimp only [f]; ring,abs_mul,abs_of_pos hB]
    exact (gap i j hij).trans (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs hB.le)
  have hs:=interval_packing f h0 h1 h2
  rw [Fintype.card_coe] at hs
  have hu:(P.card:ℝ) ≤ (⌊Real.pi*B-1⌋₊:ℝ)+1:=by exact_mod_cast hs
  linarith only [hu,Nat.floor_le (sub_nonneg.mpr hB1)]
private theorem form_count {ι:Type*} {n X:ℕ} (hn:0 < n)
    (hX:1 ≤ Real.pi*(2*(X:ℝ)/Real.sqrt n)) {d:ι → ℕ} {t:ι → ℤ}
    {f:ℕ × ℤ × ℕ} (hf:f∈forms n) (P:Finset ι)
    (hp:∀ i∈P,0 < d i∧d i ≤ X) (hr:∀ i∈P,Rep f (d i) (t i))
    (hinj:∀ i∈P,∀ j∈P,d i=d j → (d i:ℤ)∣t i-t j → i=j) :
    (P.card:ℝ) ≤ Real.pi*(2*(X:ℝ)/Real.sqrt n):=by
  classical
  rcases f with ⟨A,b,C⟩
  let a:=(A:ℤ)
  let c:=(C:ℤ)
  change ∀ i∈P,∃ x y:ℤ,Mark (d i) a b c x y (t i) at hr
  choose! x y he using hr
  have ha:0 < a:=by dsimp [a];exact_mod_cast (show 0<A from hf.1)
  have hD:b^2-4*a*c= -(n:ℤ):=by
    have:=(show 4*(A:ℤ)*C-b^2=(n:ℤ) from hf.2.2.2.2.1)
    dsimp [a,c]; linarith
  have hs:0 < Real.sqrt (n:ℝ):=by positivity
  let z:=fun i => 2*a*x i+b*y i
  apply circle P (fun i => (z i:ℝ)) (fun i => (y i:ℝ)*Real.sqrt n)
    (A:=2*(a:ℝ)*Real.sqrt n) (by positivity) (pos_of_mul_pos_right (zero_lt_one.trans_le hX) Real.pi_pos.le) hX
  · intro i hi
    have hh:(z i)^2+(y i)^2*(n:ℤ)=4*a*(d i:ℤ):=by
      dsimp only [z]
      linear_combination 4*a*(he i hi).1+(y i)^2*hD
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    have hh':(z i:ℝ)^2+(y i:ℝ)^2*(n:ℝ)=4*(a:ℝ)*(d i:ℝ):=by exact_mod_cast hh
    rw [hh']
    have hi0:=(hp i hi).1
    have hiX:(d i:ℝ) ≤ (X:ℝ):=by exact_mod_cast (hp i hi).2
    rw [show 2*(a:ℝ)*Real.sqrt n*(2*X/Real.sqrt n)=4*a*X by field_simp; ring]
    exact ⟨by positivity,mul_le_mul_of_nonneg_left hiX (by positivity)⟩
  · intro i hi j hj hij
    have hh:1 ≤ |x i*y j-y i*x j|:=by
      by_contra! h
      obtain ⟨eq,dv⟩:=same_mark (he i hi) (he j hj) (abs_eq_zero.mp (le_antisymm (by omega) (abs_nonneg _)))
      exact hij (hinj i hi j hj (by exact_mod_cast eq) dv)
    have hdet:2*a ≤ |z i*y j-y i*z j|:=by
      rw [show z i*y j-y i*z j=2*a*(x i*y j-y i*x j) by dsimp only [z]; ring,
        abs_mul,abs_of_pos (by positivity:0 < 2*a)]
      exact le_mul_of_one_le_right (by positivity) hh
    have hdet':2*(a:ℝ) ≤ |(z i:ℝ)*y j-(y i:ℝ)*z j|:=by exact_mod_cast hdet
    rw [show (z i:ℝ)*((y j:ℝ)*Real.sqrt n)-(y i:ℝ)*Real.sqrt n*z j =
      ((z i:ℝ)*y j-(y i:ℝ)*z j)*Real.sqrt n by ring,abs_mul,abs_of_pos hs]
    exact mul_le_mul_of_nonneg_right hdet' hs.le
theorem count_marks {ι:Type*} {D X:ℕ} (hD:0 < D) (h4:D%4=0∨D%4=3)
    (hX:1 ≤ Real.pi*(2*(X:ℝ)/Real.sqrt D)) (P:Finset ι) (d:ι → ℕ) (t:ι → ℤ)
    (hp : ∀ i∈P,0 < d i∧d i ≤ X∧IsCoprime 2 (d i:ℤ)∧IsCoprime (t i) (d i:ℤ) ∧
        (d i:ℤ)∣(t i)^2+D)
    (hinj:∀ i∈P,∀ j∈P,d i=d j → (d i:ℤ)∣t i-t j → i=j) :
    (P.card:ℝ) ≤ ((forms D).ncard:ℝ)*(Real.pi*(2*(X:ℝ)/Real.sqrt D)):=by
  classical
  have hex:∀ i∈P,∃ f∈forms D,Rep f (d i) (t i):=by
    intro i hi
    obtain ⟨hi0,_,ho,ht,hd⟩:=hp i hi
    exact marked_form hD h4 (by exact_mod_cast hi0) ho ht hd
  choose! F hF hR using hex
  let L:=(forms_finite D).toFinset
  have hh (f:ℕ × ℤ × ℕ) (hf:f∈L) :
      ((P.filter (fun i => F i=f)).card:ℝ) ≤ Real.pi*(2*(X:ℝ)/Real.sqrt D):=by
    apply form_count hD hX (d:=d) (t:=t) ((Set.Finite.mem_toFinset _).mp hf)
    · intro i hi
      obtain ⟨h0,h1,_⟩:=hp i (mem_filter.mp hi).1
      exact ⟨h0,h1⟩
    · intro i hi
      obtain ⟨hi,hif⟩:=mem_filter.mp hi
      rw [← hif]
      exact hR i hi
    · intro i hi j hj
      exact hinj i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
  rw [Finset.card_eq_sum_card_fiberwise (s:=P) (f:=F) (t:=L)
    (fun i hi => (Set.Finite.mem_toFinset _).mpr (hF i hi)),Nat.cast_sum]
  apply (Finset.sum_le_sum hh).trans
  rw [Finset.sum_const,nsmul_eq_mul,Set.ncard_eq_toFinset_card _ (forms_finite D)]
private theorem odd_cop {p:ℕ} (hp:p.Prime) (ho:p ≠ 2):IsCoprime 2 (p:ℤ):=by
  apply coprime_prime hp
  intro hd
  exact ho ((Nat.dvd_prime Nat.prime_two).mp (by exact_mod_cast hd) |>.resolve_left hp.ne_one)
theorem count_split {D X:ℕ} (hD:0 < D) (h4:D%4=0∨D%4=3)
    (hX:Real.sqrt (D:ℝ)/4 ≤ (X:ℝ)) (P:Finset ℕ)
    (hp:∀ p∈P,p.Prime∧2 < p∧p ≤ X ∧
      ∃ t:ZMod p,t ≠ 0∧t^2+(D:ZMod p)=0) :
    (P.card:ℝ) ≤ Real.pi*((forms D).ncard:ℝ)*((X:ℝ)/Real.sqrt (D:ℝ)):=by
  classical
  have hx:1 ≤ Real.pi*(2*(X:ℝ)/Real.sqrt D):=by
    have hs:0 < Real.sqrt (D:ℝ):=by positivity
    have h:(1:ℝ)/2 ≤ 2*(X:ℝ)/Real.sqrt D:=(le_div_iff₀ hs).mpr (by linarith)
    nlinarith only [Real.pi_gt_three,mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  have hex:∀ i∈P,∃ t:ℤ,¬ (i:ℤ)∣t∧(i:ℤ)∣t^2+D:=by
    intro i hi
    obtain ⟨hpi,ho,_,t,ht,he⟩:=hp i hi
    let:Fact i.Prime:=⟨hpi⟩
    refine ⟨t.val,?_,?_⟩
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using ht
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using he
  choose! T hT hDiv using hex
  let z (i:ℕ × Bool):=if i.2 then T i.1 else -(T i.1)
  have hf (i:ℕ × Bool) (hi:i∈P ×ˢ (univ:Finset Bool)) :
      0 < i.1∧i.1 ≤ X∧IsCoprime 2 (i.1:ℤ)∧IsCoprime (z i) (i.1:ℤ) ∧
      (i.1:ℤ)∣(z i)^2+D:=by
    have hi':=(mem_product.mp hi).1
    obtain ⟨hpi,ho,hx,_⟩:=hp _ hi'
    have ht:=coprime_prime hpi (hT _ hi')
    refine ⟨hpi.pos,hx,odd_cop hpi (by omega),?_⟩
    dsimp [z]
    split
    · exact ⟨ht,hDiv _ hi'⟩
    · rw [neg_sq]
      exact ⟨ht.neg_left,hDiv _ hi'⟩
  have h:=count_marks hD h4 hx (P ×ˢ (univ:Finset Bool)) Prod.fst z hf (by
    rintro ⟨p,b⟩ hi ⟨q,c⟩ hj eq hd
    change p=q at eq
    subst q
    have hi':=(mem_product.mp hi).1
    have hp':=hp p hi'
    have hh:¬ (p:ℤ)∣2*T p:=fun h =>
      hT p hi' ((odd_cop hp'.1 (by have:=hp'.2.1; omega)).symm.dvd_of_dvd_mul_left h)
    cases b <;> cases c <;> simp only [z,Bool.false_eq_true,if_false,if_true] at hd ⊢
    · exfalso
      exact hh (dvd_neg.mp (by rw [show -(2*T p)= -T p-T p by ring];exact hd))
    · exfalso
      exact hh (by rw [show 2*T p=T p- -T p by ring];exact hd))
  rw [card_product,Finset.card_univ,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] at h
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]
private theorem lift_all {D:ℕ} (T:ℕ → ℤ) (a:ℕ)
    (ha:0 < a) (ho:Odd a)
    (hT:∀ p:ℕ,p.Prime → p∣a → IsCoprime (T p) (p:ℤ)∧(p:ℤ)∣(T p)^2+D) :
    ∃ t:ℤ,IsCoprime t (a:ℤ)∧(a:ℤ)∣t^2+D ∧
      ∀ p:ℕ,p.Prime → p∣a → (p:ℤ)∣t-T p:=by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases h:a=1
    · subst a
      exact ⟨0,⟨0,1,by norm_num⟩,by simp,fun p hp hd => False.elim (hp.ne_one (Nat.dvd_one.mp hd))⟩
    obtain ⟨p,hp,hpa⟩:=Nat.exists_prime_and_dvd h
    obtain ⟨b,rfl⟩:=hpa
    have hb:0 < b:=Nat.pos_of_ne_zero (fun e => by simp [e] at ha)
    have hpb:b < p*b:=by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hb
    have hob:Odd b:=(Nat.odd_mul.mp ho).2
    have hop:IsCoprime 2 (p:ℤ) :=
      odd_cop hp (by have:=Nat.odd_iff.mp (Nat.odd_mul.mp ho).1; omega)
    obtain ⟨t,ht,hd,hs⟩:=ih b hpb hb hob
      (fun q hq hqb => hT q hq (dvd_mul_of_dvd_right hqb _))
    obtain ⟨htp,hdp⟩:=hT p hp (dvd_mul_right _ _)
    have he:∃ w:ℤ,(b:ℤ)∣w-t∧(p:ℤ)∣w-T p∧(↑(p*b):ℤ)∣w^2+D:=by
      by_cases hdiv:p∣b
      · have hb':(p:ℤ)∣b:=by exact_mod_cast hdiv
        have htp':IsCoprime t (p:ℤ):=by
          obtain ⟨u,v,huv⟩:=ht
          obtain ⟨s,hs⟩:=hb'
          exact ⟨u,v*s,by rw [hs] at huv;linear_combination huv⟩
        obtain ⟨u,v,huv⟩:=hop.mul_left htp'
        obtain ⟨k,hk⟩:=hd
        refine ⟨t-u*k*b,⟨-u*k,by ring⟩,?_,?_⟩
        · rw [show t-u*k*b-T p=t-T p-u*k*b by ring]
          exact dvd_sub (hs p hp hdiv) (dvd_mul_of_dvd_right hb' _)
        · obtain ⟨l,hl⟩:=hb'
          rw [Nat.cast_mul]
          refine ⟨v*k+u^2*k^2*l,?_⟩
          linear_combination hk-k*b*huv+u^2*k^2*b*hl
      · have hc:=coprime_prime hp (show ¬(p:ℤ)∣b by exact_mod_cast hdiv)
        obtain ⟨j,k,hjk⟩:=(show IsCoprime (b:ℤ) p from hc)
        let w:=t+(T p-t)*j*b
        have hwb:(b:ℤ)∣w-t:=⟨(T p-t)*j,by dsimp [w];ring⟩
        have hwp:(p:ℤ)∣w-T p:=⟨(t-T p)*k,by dsimp [w];linear_combination (T p-t)*hjk⟩
        refine ⟨w,hwb,hwp,?_⟩
        rw [Nat.cast_mul]
        apply hc.symm.mul_dvd
        · rw [show w^2+(D:ℤ)=(T p)^2+D+(w-T p)*(w+T p) by ring]
          exact dvd_add hdp (dvd_mul_of_dvd_left hwp _)
        · rw [show w^2+(D:ℤ)=t^2+D+(w-t)*(w+t) by ring]
          exact dvd_add hd (dvd_mul_of_dvd_left hwb _)
    obtain ⟨w,hw,hw',hwd⟩:=he
    have transport {a u v:ℤ} (h:IsCoprime u a) (he:a∣v-u):IsCoprime v a:=by
      obtain ⟨j,k,hjk⟩:=h
      obtain ⟨l,hl⟩:=he
      exact ⟨j,k-j*l,by linear_combination hjk+j*hl⟩
    refine ⟨w,?_,hwd,?_⟩
    · rw [Nat.cast_mul]
      exact (transport htp hw').mul_right (transport ht hw)
    · intro q hq hqpb
      rcases hq.dvd_mul.mp hqpb with hqp|hqb
      · have hqp':=((Nat.dvd_prime hp).mp hqp).resolve_left hq.ne_one
        subst q
        exact hw'
      · rw [show w-T q=w-t+(t-T q) by ring]
        exact dvd_add ((show (q:ℤ)∣b by exact_mod_cast hqb).trans hw) (hs q hq hqb)
private theorem build_form {D a:ℕ} (ha:0 < a) (hlt:4*a^2<D)
    {b c:ℤ} (he:b^2+D=4*(a:ℤ)*c) (hp:Pr a b c) :
    ∃ f∈forms D,f.1=a∧2*(a:ℤ)∣f.2.1-b:=by
  obtain ⟨r,hlo,hhi⟩:=h_center (by exact_mod_cast ha:0<(a:ℤ)) b
  let B:=b-2*a*r
  let C:=c-b*r+a*r^2
  have hd:4*(a:ℤ)*C-B^2=D:=by
    dsimp [B,C]
    linear_combination -he
  have hc:(a:ℤ)<C:=by
    by_contra! h
    have hh:4*(a:ℤ)^2<D:=by exact_mod_cast hlt
    nlinarith only [hd,hh,sq_nonneg B,mul_le_mul_of_nonneg_left h (Int.natCast_nonneg a)]
  have hg:Nat.gcd (a:ℤ).natAbs (Nat.gcd B.natAbs C.natAbs)=1:=by
    simpa [B,C,Int.gcd] using pr_gcd (shift_pr hp r)
  rw [Int.natAbs_natCast,show C.natAbs=C.toNat by omega] at hg
  refine ⟨(a,B,C.toNat),?_,rfl,⟨-r,?_⟩⟩
  · simp only [forms,Set.mem_ofPred_eq]
    refine ⟨ha,by omega,by dsimp [B];omega,?_,?_,hg⟩
    · dsimp [B];omega
    · rwa [Int.toNat_of_nonneg (by omega:0 ≤ C)]
  · change B-b=2*(a:ℤ)*(-r)
    dsimp [B];ring
private theorem odd_form {D a:ℕ} (h4:D%4=0∨D%4=3) (ho:Odd a)
    (hlt:4*a^2<D) {t:ℤ} (ht:IsCoprime t (a:ℤ)) (hd:(a:ℤ)∣t^2+D) :
    ∃ f∈forms D,f.1=a∧(a:ℤ)∣f.2.1-t:=by
  have ha:0<a:=by have:=Nat.odd_iff.mp ho;omega
  have hc:IsCoprime 2 (a:ℤ):=by exact_mod_cast (Nat.coprime_two_left.mpr ho).isCoprime
  obtain ⟨b,c,hb,hp,hbt,_⟩:=split_aux h4 (by exact_mod_cast ha) hc ht hd
  obtain ⟨f,hf,hfa,hfb⟩:=build_form ha hlt (b:=b) (c:=c) (by linarith) (pr_cop hp c)
  refine ⟨f,hf,hfa,?_⟩
  rw [show f.2.1-t=f.2.1-b+(b-t) by ring]
  exact dvd_add ((dvd_mul_left _ _).trans hfb) hbt
private theorem even_form {m a:ℕ} (h4:m%4=1∨m%4=2) (ho:Odd a)
    (hlt:4*a^2 < m) {t:ℤ} (ht:IsCoprime t (a:ℤ)) (hd:(a:ℤ)∣t^2+m) :
    ∃ f∈forms (4*m),f.1=2*a∧(a:ℤ)∣f.2.1-2*t:=by
  have ha:0<a:=by have:=Nat.odd_iff.mp ho;omega
  have hc:IsCoprime 2 (a:ℤ):=by exact_mod_cast (Nat.coprime_two_left.mpr ho).isCoprime
  let j:=t+(m:ℤ)
  let u:=t+(a:ℤ)*j
  have hu:u%2=(m:ℤ)%2:=by
    have ha2:(a:ℤ)%2=1:=by have:=Nat.odd_iff.mp ho; omega
    dsimp [u,j]
    rw [Int.add_emod,Int.mul_emod,ha2,one_mul,Int.add_emod t (m:ℤ)]
    omega
  have hu4:(u^2+(m:ℤ))%4=2:=by have:=residue_four u;omega
  have hdiv:(a:ℤ)∣u^2+m:=by
    rw [show u^2+(m:ℤ)=t^2+m+a*(2*t*j+a*j^2) by dsimp [u];ring]
    exact dvd_add hd (dvd_mul_right _ _)
  obtain ⟨c,he⟩:=hc.mul_dvd (show (2:ℤ)∣u^2+m by omega) hdiv
  have hc2:c%2=1:=by
    have h:(a:ℤ)*c%2=1:=by rw [he,mul_assoc] at hu4;omega
    rw [Int.mul_emod] at h
    by_contra! h'
    rw [show c%2=0 by omega] at h
    norm_num at h
  have hcu:IsCoprime u (a:ℤ):=by
    obtain ⟨x,y,hxy⟩:=ht
    exact ⟨x,y-x*j,by dsimp [u];linear_combination hxy⟩
  have hpr:Pr ((↑(2*a)):ℤ) (2*u) c:=by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    have h2:IsCoprime (2:ℤ) c:=⟨-(c/2),1,by omega⟩
    obtain ⟨x,y,hxy⟩:=hc.mul_left hcu
    obtain ⟨v,w,hvw⟩:=h2
    intro d h1 h2 h3
    have hda:d∣(a:ℤ):=by
      rw [show (a:ℤ)=v*(2*a)+w*a*c by linear_combination -(a:ℤ)*hvw]
      exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h3 _)
    exact pr_cop ⟨x,y,hxy⟩ c d hda h2 h3
  obtain ⟨f,hf,hfa,hfb⟩:=build_form (show 0<2*a by omega)
    (show 4*(2*a)^2<4*m by nlinarith) (b:=2*u) (c:=c)
    (by push_cast;linear_combination 4*he) hpr
  refine ⟨f,hf,hfa,?_⟩
  obtain ⟨r,hr⟩:=hfb
  push_cast at hr
  exact ⟨4*r+2*j,by dsimp [u] at hr;linear_combination hr⟩
private theorem count_at {m a e:ℕ} (F:Finset (ℕ × ℤ × ℕ)) (ho:Odd a)
    (hs:∀ p:ℕ,p.Prime → p∣a → ∃ t:ZMod p,t ≠ 0∧t^2+(m:ZMod p)=0)
    (hm:∀ t:ℤ,IsCoprime t (a:ℤ) → (a:ℤ)∣t^2+m →
      ∃ f∈F,f.1=e*a∧(a:ℤ)∣f.2.1-(e:ℤ)*t)
    (he:e=1∨e=2):2^a.primeFactors.card ≤ (F.filter (fun f => f.1=e*a)).card:=by
  classical
  have ha:0 < a:=by have:=Nat.odd_iff.mp ho;omega
  have ht:∀ p:ℕ,p.Prime → p∣a →
      ∃ t:ℤ,IsCoprime t (p:ℤ)∧(p:ℤ)∣t^2+m:=by
    intro p hp hpa
    obtain ⟨t,ht,hd⟩:=hs p hp hpa
    let:Fact p.Prime:=⟨hp⟩
    refine ⟨t.val,coprime_prime hp ?_,?_⟩
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using ht
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using hd
  choose! T hT hd using ht
  let z (S:Finset ℕ) (p:ℕ):=if p∈S then T p else -T p
  have hex (S:Finset ℕ):∃ f∈F,f.1=e*a ∧
      ∀ p∈a.primeFactors,(p:ℤ)∣f.2.1-e*z S p:=by
    have H (p:ℕ) (hp:p.Prime) (hpa:p∣a) :
        IsCoprime (z S p) (p:ℤ)∧(p:ℤ)∣(z S p)^2+m:=by
      unfold z
      split
      · exact ⟨hT p hp hpa,hd p hp hpa⟩
      · rw [neg_sq]
        exact ⟨(hT p hp hpa).neg_left,hd p hp hpa⟩
    obtain ⟨t,ht,hd,hz⟩:=lift_all (z S) a ha ho H
    obtain ⟨f,hf,hfa,hft⟩:=hm t ht hd
    refine ⟨f,hf,hfa,?_⟩
    intro p hp
    obtain ⟨hp,hpa,_⟩:=Nat.mem_primeFactors.mp hp
    rw [show f.2.1-e*z S p=f.2.1-e*t+e*(t-z S p) by ring]
    exact dvd_add ((show (p:ℤ)∣a by exact_mod_cast hpa).trans hft)
      (dvd_mul_of_dvd_right (hz p hp hpa) _)
  choose g hg hg' hz using hex
  rw [← Finset.card_powerset]
  apply Finset.card_le_card_of_injOn g
  · intro S _
    exact mem_filter.mpr ⟨hg S,hg' S⟩
  have sub (S U:Finset ℕ) (hS:S∈a.primeFactors.powerset) (eq:g S=g U):S ⊆ U:=by
    intro p hp
    by_contra hn
    have hpa:=mem_powerset.mp hS hp
    have h1:=hz S p hpa
    have h2:=hz U p hpa
    rw [eq] at h1
    simp only [z,if_pos hp,if_neg hn] at h1 h2
    have h3:=dvd_sub h2 h1
    rw [show (g U).2.1-e*(-T p)-((g U).2.1-e*T p)=(e:ℤ)*(2*T p) by ring] at h3
    obtain ⟨hp',hd',_⟩:=Nat.mem_primeFactors.mp hpa
    have hc:IsCoprime 2 (p:ℤ):=odd_cop hp' (by
      intro h
      subst p
      have:=Nat.odd_iff.mp ho
      omega)
    have he':(p:ℤ)∣2*T p:=by
      rcases he with rfl|rfl
      · simpa using h3
      · exact hc.symm.dvd_of_dvd_mul_left (by simpa using h3)
    have hdiv:=hc.symm.dvd_of_dvd_mul_left he'
    obtain ⟨u,v,huv⟩:=hT p hp' hd'
    have hbad:(p:ℤ)∣1:=huv ▸ dvd_add (dvd_mul_of_dvd_right hdiv u) (dvd_mul_left _ v)
    exact hp'.ne_one (Nat.dvd_one.mp (by exact_mod_cast hbad))
  intro S hS U hU eq
  exact Finset.Subset.antisymm (sub S U hS eq) (sub U S hU eq.symm)
private theorem sum_bound {e:ℕ} (he:0 < e) (A:Finset ℕ)
    (F:Finset (ℕ × ℤ × ℕ))
    (hf:∀ a∈A,2^a.primeFactors.card ≤ (F.filter (fun f => f.1=e*a)).card) :
    ∑ a∈A,2^a.primeFactors.card ≤ F.card:=by
  let G (a:ℕ):=F.filter (fun f => f.1=e*a)
  have hd:(A:Set ℕ).PairwiseDisjoint G:=by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro f hfa hfb
    exact hab (Nat.eq_of_mul_eq_mul_left he
      ((mem_filter.mp hfa).2.symm.trans (mem_filter.mp hfb).2))
  apply (Finset.sum_le_sum hf).trans
  change (∑ a∈A,(G a).card) ≤ F.card
  rw [← card_biUnion hd]
  apply Finset.card_le_card
  intro f h
  obtain ⟨_,_,hf⟩:=mem_biUnion.mp h
  exact (mem_filter.mp hf).1
private theorem odd_count {D:ℕ} (h4:D % 4=0∨D % 4=3)
    (A : Finset ℕ) (hA:∀ a∈A,Odd a∧4*a^2 < D ∧
      ∀ p:ℕ,p.Prime → p∣a → ∃ t:ZMod p,t ≠ 0∧t^2+(D:ZMod p)=0) :
    ∑ a ∈ A,2^a.primeFactors.card ≤
      ((forms_finite D).toFinset.filter (fun f => Odd f.1)).card:=by
  apply sum_bound (e:=1) (by decide)
  intro a ha
  obtain ⟨ho,hlt,hs⟩:=hA a ha
  apply count_at _ ho hs _ (Or.inl rfl)
  intro t ht hd
  obtain ⟨f,hf,hfa,hft⟩:=odd_form h4 ho hlt ht hd
  exact ⟨f,mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hf,hfa.symm ▸ ho⟩,
    by simpa using hfa,by simpa using hft⟩
theorem card_forms_ge_sum_pow_two {D:ℕ} (_hD:4 < D) (h4:D % 4=0∨D % 4=3)
    (A : Finset ℕ) (hA:∀ a∈A,Odd a∧4*a^2 < D ∧
      ∀ p:ℕ,p.Prime → p∣a → ∃ t:ZMod p,t ≠ 0∧t^2+(D:ZMod p)=0) :
    ∑ a∈A,2^a.primeFactors.card ≤ (forms D).ncard:=by
  rw [Set.ncard_eq_toFinset_card _ (forms_finite D)]
  exact (odd_count h4 A hA).trans (card_filter_le _ _)
theorem card_forms_four_ge_two_mul_sum_pow_two {m:ℕ} (_hm:4 < m) (h4:m % 4=1∨m % 4=2)
    (A : Finset ℕ) (hA:∀ a∈A,Odd a∧4*a^2 < m ∧
      ∀ p:ℕ,p.Prime → p∣a → ∃ t:ZMod p,t ≠ 0∧t^2+(m:ZMod p)=0) :
    2*(∑ a∈A,2^a.primeFactors.card) ≤ (forms (4*m)).ncard:=by
  let F:=(forms_finite (4*m)).toFinset
  rw [Set.ncard_eq_toFinset_card _ (forms_finite (4*m)),two_mul,
    ← card_filter_add_card_filter_not (s:=F) (fun f => Odd f.1)]
  apply Nat.add_le_add
  · apply odd_count (by omega)
    intro a ha
    obtain ⟨ho,hlt,hs⟩:=hA a ha
    refine ⟨ho,by omega,?_⟩
    intro p hp hpa
    obtain ⟨t,ht,hd⟩:=hs p hp hpa
    let:Fact p.Prime:=⟨hp⟩
    have h2:(2:ZMod p) ≠ 0:=by
      have hh:¬p∣2:=by
        intro h
        have:=((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one
        have:=Nat.odd_iff.mp ho
        subst p
        omega
      exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 2 p).mp hh)
    exact ⟨2*t,mul_ne_zero h2 ht,by push_cast;linear_combination 4*hd⟩
  · apply sum_bound (e:=2) (by decide)
    intro a ha
    obtain ⟨ho,hlt,hs⟩:=hA a ha
    apply count_at _ ho hs _ (Or.inr rfl)
    intro t ht hd
    obtain ⟨f,hf,hfa,hft⟩:=even_form h4 ho hlt ht hd
    have hn:¬Odd f.1:=by rw [hfa,Nat.odd_iff];omega
    exact ⟨f,mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hf,hn⟩,hfa,by simpa using hft⟩
end CensusTheory
namespace CensusTheory
open Finset
open scoped Classical
private theorem eq_of_dvd {p q:ℕ} (hp:p.Prime) (hq:q.Prime) (h:p∣q):p=q :=
  ((Nat.dvd_prime hq).mp h).resolve_left hp.ne_one
private theorem singles {m:ℕ} (hm:4 < m) (P:Finset ℕ)
    (hp : ∀ p∈P,p.Prime∧2 < p∧4*p^2 < m ∧
        ∃ t:ZMod p,t ≠ 0∧t^2+(m:ZMod p)=0) :
    (∀ a∈insert 1 P,Odd a∧4*a^2 < m ∧
      ∀ p:ℕ,p.Prime → p∣a → ∃ t:ZMod p,t ≠ 0∧t^2+(m:ZMod p)=0) ∧
    (∑ a∈insert 1 P,2^a.primeFactors.card)=1+2*P.card:=by
  constructor
  · intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact ⟨by decide,by simpa using hm,fun p h d => False.elim (h.ne_one (Nat.dvd_one.mp d))⟩
    obtain ⟨h,ho,hlt,hs⟩:=hp a ha
    refine ⟨h.odd_of_ne_two (by omega),hlt,?_⟩
    intro p hp hpa
    rwa [eq_of_dvd hp h hpa]
  · have hnot:1 ∉ P:=fun h => (hp 1 h).1.ne_one rfl
    rw [sum_insert hnot]
    have eq:∑ p∈P,(2:ℕ)^p.primeFactors.card = ∑ _p∈P,(2:ℕ):=by
      apply sum_congr rfl
      intro p h
      simp [(hp p h).1.primeFactors]
    rw [eq]
    simp [mul_comm]
private theorem pair_weight {P:Finset ℕ} (hp:∀ p∈P,p.Prime) :
    let Q:=(P ×ˢ P).image (fun z => z.1*z.2)
    2*P.card^2 ≤ ∑ a∈Q,2^a.primeFactors.card:=by
  classical
  intro Q
  let f (z:ℕ × ℕ):=z.1*z.2
  have hh (a:ℕ) (ha:a∈Q) :
      2*((P ×ˢ P).filter (fun z => f z=a)).card ≤ 2^a.primeFactors.card:=by
    obtain ⟨⟨p,q⟩,hpq,rfl⟩:=mem_image.mp ha
    obtain ⟨h1,h2⟩:=mem_product.mp hpq
    have h:=hp p h1
    have g:=hp q h2
    have sub:((P ×ˢ P).filter (fun z => f z=p*q)) ⊆ {(p,q),(q,p)}:=by
      rintro ⟨r,s⟩ hmem
      obtain ⟨hm,he⟩:=mem_filter.mp hmem
      change r*s=p*q at he
      have hr:=hp r (mem_product.mp hm).1
      have hr':r∣p*q:=⟨s,he.symm⟩
      rcases hr.dvd_mul.mp hr' with hp'|hq'
      · have:=eq_of_dvd hr h hp'
        subst r
        have:=Nat.eq_of_mul_eq_mul_left h.pos he
        subst s
        simp
      · have:=eq_of_dvd hr g hq'
        subst r
        rw [mul_comm p q] at he
        have:=Nat.eq_of_mul_eq_mul_left g.pos he
        subst s
        simp
    have H:=Nat.mul_le_mul_left 2 (card_le_card sub)
    apply H.trans
    change 2*({(p,q),(q,p)}:Finset (ℕ × ℕ)).card ≤ 2^(p*q).primeFactors.card
    rw [Nat.primeFactors_mul h.ne_zero g.ne_zero,h.primeFactors,g.primeFactors]
    by_cases e:p=q
    · subst q; simp
    · simp [e]
  apply le_trans _ (sum_le_sum hh)
  rw [← Finset.mul_sum,← Finset.card_eq_sum_card_fiberwise
    (s:=P ×ˢ P) (t:=Q) (f:=f) (fun z hz => mem_image.mpr ⟨z,hz,rfl⟩),card_product,sq]
theorem smooth_upper {m n:ℕ} (hm:4 < m)
    (h : (m%8=3∧(forms m).ncard ≤ 2*n) ∨
      ((m%4=1∨m%4=2)∧(forms (4*m)).ncard ≤ 4*n))
    (A : Finset ℕ) (hA:∀ a∈A,Odd a∧4*a^2 < m ∧
      ∀ p:ℕ,p.Prime → p∣a → ∃ t:ZMod p,t ≠ 0∧t^2+(m:ZMod p)=0) :
    (∑ a∈A,2^a.primeFactors.card) ≤ 2*n:=by
  rcases h with ⟨h3,hc⟩|⟨h4,hc⟩
  · exact (card_forms_ge_sum_pow_two hm (by omega) A hA).trans hc
  · have:=card_forms_four_ge_two_mul_sum_pow_two hm h4 A hA
    omega
theorem single_count {m:ℕ} (hm:4 < m)
    (h : (m%8=3∧(forms m).ncard ≤ 60) ∨
      ((m%4=1∨m%4=2)∧(forms (4*m)).ncard ≤ 120))
    (P : Finset ℕ) (hp:∀ p∈P,p.Prime∧2 < p∧4*p^2 < m ∧
      ∃ t:ZMod p,t ≠ 0∧t^2+(m:ZMod p)=0):P.card ≤ 29:=by
  obtain ⟨ha,he⟩:=singles hm P hp
  have H:=smooth_upper (n:=30) hm h _ ha
  omega
theorem pair_count {m:ℕ} (hm:4 < m)
    (h : (m%8=3∧(forms m).ncard ≤ 60) ∨
      ((m%4=1∨m%4=2)∧(forms (4*m)).ncard ≤ 120))
    (P : Finset ℕ) (hp:∀ p∈P,p.Prime∧2 < p∧4*p^4 < m ∧
      ∃ t:ZMod p,t ≠ 0∧t^2+(m:ZMod p)=0):P.card ≤ 4:=by
  have hp' (p:ℕ) (h:p∈P):=(hp p h).1
  obtain ⟨ha,he⟩:=singles hm P (fun p h => by
    obtain ⟨hh,ht,hl,hr⟩:=hp p h
    exact ⟨hh,ht,lt_of_le_of_lt (Nat.mul_le_mul_left 4
      (Nat.pow_le_pow_right hh.pos (by decide:2 ≤ 4))) hl,hr⟩)
  let Q:=(P ×ˢ P).image (fun z => z.1*z.2)
  have hw:2*P.card^2 ≤ ∑ a∈Q,2^a.primeFactors.card:=pair_weight hp'
  have heq:Disjoint (insert 1 P) Q:=by
    apply disjoint_left.mpr
    intro a h1 h2
    obtain ⟨⟨p,q⟩,hmem,rfl⟩:=mem_image.mp h2
    obtain ⟨h1',h2'⟩:=mem_product.mp hmem
    have hpp:=hp' p h1'
    have hqq:=hp' q h2'
    have hd:p < p*q:=by simpa using Nat.mul_lt_mul_of_pos_left hqq.one_lt hpp.pos
    rcases mem_insert.mp h1 with h|h
    · change p*q=1 at h
      have:=hpp.one_lt
      omega
    · exact (ne_of_lt hd) (eq_of_dvd hpp (hp' (p*q) h) (dvd_mul_right _ _))
  have H:=smooth_upper (n:=30) hm h (insert 1 P ∪ Q) (by
    intro a h
    rcases mem_union.mp h with h|h
    · exact ha a h
    obtain ⟨⟨p,q⟩,hmem,rfl⟩:=mem_image.mp h
    obtain ⟨h1,h2⟩:=mem_product.mp hmem
    obtain ⟨h1',h1o,h1l,h1s⟩:=hp p h1
    obtain ⟨h2',h2o,h2l,h2s⟩:=hp q h2
    refine ⟨(h1'.odd_of_ne_two (by omega)).mul (h2'.odd_of_ne_two (by omega)),?_,?_⟩
    · change 4*(p*q)^2 < m
      nlinarith only [h1l,h2l,sq_nonneg ((p:ℤ)^2-q^2)]
    · intro r hr hrpq
      rcases hr.dvd_mul.mp hrpq with h|h
      · rwa [eq_of_dvd hr h1' h]
      · rwa [eq_of_dvd hr h2' h])
  rw [sum_union heq,he] at H
  by_contra! h
  have:=Nat.pow_le_pow_left (show 5 ≤ P.card by omega) 2
  omega
theorem single_count_four {m:ℕ} (hm:4 < m)
    (_h4:m % 4=1∨m % 4=2) (hcard:(forms (4*m)).ncard ≤ 120)
    (P : Finset ℕ) (hp:∀ p∈P,p.Prime∧2 < p∧4*p^2 < 4*m ∧
      ∃ t:ZMod p,t ≠ 0∧t^2+(↑(4*m):ZMod p)=0):P.card ≤ 60:=by
  obtain ⟨ha,he⟩:=singles (m:=4*m) (by omega) P hp
  have H:=card_forms_ge_sum_pow_two (by omega) (by omega) _ ha
  omega
end CensusTheory
namespace CensusTheory
private def bitsRow (a:ℕ):ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let r:=bitsRow a i
    if i.gcd a == 1 then
      r ||| (1 <<< (13*((a-i*i%a)%a)))
    else r
private def repeatRow:ℕ → ℕ → ℕ → ℕ
  | 0,_,x => x
  | n+1,k,x =>
    if 9000 ≤ k then x else
    repeatRow n (k*2) (x ||| (x <<< (13*k)))
private def aligned (a:ℕ):ℕ :=
  repeatRow 15 a (bitsRow a (a/2+1))
private def field (lo:ℕ):ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let a:=2*i+1
    let x:=aligned a >>> (13*(lo%a))
    (min 8 (2^a.primeFactors.card))*x+field lo i
open Finset
open scoped Classical
private def digit (x i:ℕ):=x/8192^i % 8192
private theorem digit_add {x y i:ℕ} (h:∀ j ≤ i,digit x j+digit y j < 8192) :
    digit (x+y) i=digit x i+digit y i:=by
  have aux (k:ℕ) (hk:k ≤ i) :
      (x+y)/8192^k=x/8192^k+y/8192^k:=by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,← Nat.div_div_eq_div_mul,ih (by omega),
        ← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
      have:=h k (by omega)
      unfold digit at this
      omega
  unfold digit
  rw [aux i le_rfl]
  have:=h i le_rfl
  unfold digit at this
  omega
private theorem digit_scale {x i k:ℕ} (h:∀ j ≤ i,digit x j ≤ 1) (hk:k < 8192) :
    digit (k*x) i=k*digit x i:=by
  induction k generalizing i with
  | zero => simp [digit]
  | succ k ih =>
    rw [Nat.succ_mul,Nat.succ_mul,digit_add,ih h (by omega)]
    intro j hj
    rw [ih (fun l hl => h l (hl.trans hj)) (by omega)]
    nlinarith only [h j hj,hk,Nat.mul_le_mul_left k (h j hj)]
private theorem digit_bit (x i j:ℕ) :
    (digit x i).testBit j=(decide (j < 13) && x.testBit (13*i+j)):=by
  rw [digit,show (8192:ℕ)=2^13 by decide,← pow_mul,← Nat.shiftRight_eq_div_pow,
    Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
private theorem digit_one {x i:ℕ} (h:∀ j,x.testBit j=true → 13∣j) :
    digit x i=if x.testBit (13*i) then 1 else 0:=by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [digit_bit]
  by_cases hj:j=0
  · subst j
    by_cases h:x.testBit (13*i) <;> simp [h]
  · have hh:(decide (j < 13) && x.testBit (13*i+j))=false:=by
      by_contra! h'
      have ht:(decide (j < 13) && x.testBit (13*i+j))=true:=by simpa using h'
      obtain ⟨hl,he⟩:=Bool.and_eq_true_iff.mp ht
      have:=h _ he
      have:=of_decide_eq_true hl
      omega
    rw [hh]
    split
    · exact (Nat.testBit_lt_two_pow (one_lt_pow₀ (by decide:(1:ℕ)<2) hj)).symm
    · simp
private def ones (len:ℕ):=((1 <<< (13*len))-1)/8191
private theorem digit_ones {i len:ℕ} (hi:i < len):digit (ones len) i=1:=by
  have h (l:ℕ):ones (l+1)=1+8192*ones l:=by
    have H (k:ℕ):8191*ones k+1=8192^k:=by
      induction k with
      | zero => decide
      | succ k ih =>
        rw [pow_succ,← ih]
        unfold ones at *
        rw [Nat.shiftLeft_eq,one_mul,Nat.mul_succ,pow_add,show (2:ℕ)^13=8192 by decide]
        rw [show (2:ℕ)^(13*k)=8192^k by rw [pow_mul];rfl,← ih]
        omega
    have h:=H (l+1)
    rw [pow_succ,← H l] at h
    omega
  induction i generalizing len with
  | zero =>
    cases len with
    | zero => omega
    | succ k => rw [h,digit,pow_zero]; omega
  | succ i ih =>
    cases len with
    | zero => omega
    | succ k =>
      rw [h,digit,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide:0<8192),
        show (1:ℕ)/8192=0 by decide,zero_add]
      exact ih (by omega)
private theorem check_guard {x i len:ℕ} (hi:i < len)
    (h:x &&& (ones len <<< 12) == ones len <<< 12):4096 ≤ digit x i:=by
  have hd:(ones len).testBit (13*i)=true:=by
    have:=digit_bit (ones len) i 0
    rw [digit_ones hi] at this
    simpa using this.symm
  have hb:=congrArg (fun z:ℕ => z.testBit (13*i+12)) (eq_of_beq h)
  rw [Nat.testBit_and,Nat.testBit_shiftLeft] at hb
  have he:x.testBit (13*i+12)=true:=by simpa [hd] using hb
  have hh:=digit_bit x i 12
  rw [he,Nat.testBit_eq_decide_div_mod_eq] at hh
  have hh':digit x i/4096 % 2=1:=of_decide_eq_true hh
  omega
private theorem repeatRow_bit {a:ℕ} (f k x j:ℕ) (hk:a∣k)
    (h:(repeatRow f k x).testBit j=true) :
    ∃ r:ℕ,x.testBit r=true ∧ ∃ q:ℕ,j=r+13*(a*q):=by
  induction f generalizing k x with
  | zero => exact ⟨j,h,0,by ring⟩
  | succ f ih =>
    rw [repeatRow] at h
    split at h
    · exact ⟨j,h,0,by ring⟩
    · obtain ⟨r,hr,q,hq⟩:=ih (k*2) _ (dvd_mul_of_dvd_left hk 2) h
      rw [Nat.testBit_or,Bool.or_eq_true] at hr
      rcases hr with h|h
      · exact ⟨r,h,q,hq⟩
      · rw [Nat.testBit_shiftLeft] at h
        obtain ⟨h0,h⟩:=Bool.and_eq_true_iff.mp h
        have hk0:=of_decide_eq_true h0
        · obtain ⟨u,hu⟩:=hk
          refine ⟨r-13*k,h,u+q,?_⟩
          rw [mul_add,← hu]
          omega
private theorem bitsRow_bit {a:ℕ} (_ha:0 < a) (n j:ℕ)
    (h:(bitsRow a n).testBit j=true) :
    ∃ t:ℕ,t.gcd a=1∧j=13*((a-t*t%a)%a):=by
  induction n with
  | zero => simp [bitsRow] at h
  | succ n ih =>
    rw [bitsRow] at h
    split at h
    · rename_i hcop
      rw [Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · exact ih h
      · rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow] at h
        exact ⟨n,eq_of_beq hcop,(of_decide_eq_true h).symm⟩
    · exact ih h
private theorem field_hit {a lo i:ℕ} (ha:0 < a)
    (h:((aligned a) >>> (13*(lo%a))).testBit (13*i)=true) :
    ∀ p:ℕ,p.Prime → p∣a → ∃ t:ZMod p,t ≠ 0∧t^2+((lo+i:ℕ):ZMod p)=0:=by
  rw [Nat.testBit_shiftRight] at h
  obtain ⟨r,hr,q,hq⟩:=repeatRow_bit 15 a _ _ (dvd_refl a) h
  obtain ⟨t,ht,he⟩:=bitsRow_bit ha _ _ hr
  have heq:lo%a+i=(a-t*t%a)%a+a*q:=by omega
  have hd:a∣t*t+(lo+i):=by
    have hu:=Nat.mod_add_div (t*t) a
    have hv:=Nat.mod_add_div lo a
    have hw:=Nat.mod_add_div (a-t*t%a) a
    have hr:=Nat.mod_lt (t*t) ha
    rw [Nat.dvd_iff_mod_eq_zero]
    have ht':t*t+(lo+i)+a*((a-t*t%a)/a)=a*(1+t*t/a+lo/a+q):=by
      simp only [mul_add,mul_one]
      omega
    have he:=congrArg (· % a) ht'
    simpa using he
  intro p hp hpa
  have hcop:=Nat.Coprime.of_dvd_right hpa (show Nat.Coprime t a from ht)
  refine ⟨t,?_,?_⟩
  · rw [Ne,ZMod.natCast_eq_zero_iff]
    exact hp.coprime_iff_not_dvd.mp hcop.symm
  · have:=(ZMod.natCast_eq_zero_iff _ _).mpr (hpa.trans hd)
    simpa [sq] using this
private theorem field_digit {a:ℕ} (ha:0 < a) (lo i:ℕ) :
    digit (aligned a >>> (13*(lo%a))) i =
      if (aligned a >>> (13*(lo%a))).testBit (13*i) then 1 else 0:=by
  apply digit_one
  intro j hj
  rw [Nat.testBit_shiftRight] at hj
  obtain ⟨r,hr,q,hq⟩:=repeatRow_bit 15 a _ _ (dvd_refl a) hj
  obtain ⟨t,_,he⟩:=bitsRow_bit ha _ _ hr
  omega
private theorem field_bound (lo i k:ℕ) (hk:k ≤ 320) :
    digit (field lo k) i ≤ 8*k:=by
  induction k generalizing i with
  | zero => simp [field,digit]
  | succ k ih =>
    let a:=2*k+1
    let x:=aligned a >>> (13*(lo%a))
    let w:=min 8 (2^a.primeFactors.card)
    have hxa (j:ℕ):digit x j ≤ 1:=by
      unfold x
      rw [field_digit (by omega:0 < a)]
      split <;> omega
    have hw:w ≤ 8:=min_le_left _ _
    have ht (j:ℕ):digit (w*x) j ≤ 8:=by
      rw [digit_scale (fun l _ => hxa l) (by omega)]
      have:=Nat.mul_le_mul_left w (hxa j)
      omega
    change digit (w*x+field lo k) i ≤ _
    rw [digit_add]
    · have:=ht i
      have:=ih i (by omega)
      omega
    · intro j _
      have:=ht j
      have:=ih j (by omega)
      omega
private theorem field_set (lo i k:ℕ) (hk:k ≤ 320) (hl:∀ a < 2*k,4*a^2 < lo) :
    ∃ A : Finset ℕ,(∀ a∈A,a < 2*k∧Odd a∧4*a^2 < lo+i ∧
        ∀ p:ℕ,p.Prime → p∣a → ∃ t:ZMod p,t ≠ 0∧t^2+((lo+i:ℕ):ZMod p)=0) ∧
      digit (field lo k) i ≤ ∑ a∈A,2^a.primeFactors.card:=by
  induction k with
  | zero => exact ⟨∅,by simp,by simp [field,digit]⟩
  | succ k ih =>
    obtain ⟨A,hA,hv⟩:=ih (by omega) (fun a ha => hl a (by omega))
    let a:=2*k+1
    let x:=aligned a >>> (13*(lo%a))
    let w:=min 8 (2^a.primeFactors.card)
    have hw:w ≤ 8:=min_le_left _ _
    have hxa (j:ℕ):digit x j ≤ 1:=by
      unfold x
      rw [field_digit (by omega:0 < a)]
      split <;> omega
    have he:digit (field lo (k+1)) i=w*digit x i+digit (field lo k) i:=by
      change digit (w*x+field lo k) i = _
      rw [digit_add,digit_scale (fun j _ => hxa j) (by omega)]
      intro j _
      rw [digit_scale (fun l _ => hxa l) (by omega)]
      have:=field_bound lo j k (by omega)
      have:=Nat.mul_le_mul_left w (hxa j)
      omega
    have hA' (b:ℕ) (hb:b∈A):=And.intro
      (show b < 2*(k+1) by have:=(hA b hb).1;omega) (hA b hb).2
    rw [he]
    by_cases h:x.testBit (13*i)=true
    · have hnot:a ∉ A:=by intro h;have:=(hA a h).1;omega
      refine ⟨insert a A,?_,?_⟩
      · intro b hb
        rcases mem_insert.mp hb with rfl|hb
        · exact ⟨by omega,⟨k,rfl⟩,(hl _ (by omega)).trans_le (by omega),field_hit (by omega) h⟩
        · exact hA' b hb
      · rw [sum_insert hnot]
        have:=Nat.mul_le_mul_left w (hxa i)
        have:=(show w ≤ 2^a.primeFactors.card from min_le_right _ _)
        exact Nat.add_le_add (by omega) hv
    · refine ⟨A,hA',?_⟩
      have hz:digit x i=0:=by
        unfold x at h ⊢
        rw [field_digit (by omega:0 < a),if_neg h]
      simpa [hz] using hv
private def disc (m:ℕ):=if m%8=3 then m else 4*m
private def outside (m a:ℕ):Bool :=
  let q:=if a%2==1 then a else a/2
  decide (m ≤ 4*q^2) || !(q.gcd m == 1)
private noncomputable def extraSet (m:ℕ) :=
  (forms_finite (disc m)).toFinset.filter (fun f => outside m f.1=true)
private def bonus (m x:ℕ):=if m%8=3 then x else (x+1)/2
private theorem reserve {m n:ℕ} (h4:¬4∣m) (h7:m%8 ≠ 7)
    (hcard:(forms (disc m)).ncard ≤ (if m%8=3 then 2 else 4)*n)
    (A : Finset ℕ) (hA:∀ a∈A,Odd a∧4*a^2 < m ∧
      ∀ p:ℕ,p.Prime → p∣a → ∃ t:ZMod p,t ≠ 0∧t^2+(m:ZMod p)=0) :
    (∑ a∈A,2^a.primeFactors.card)+bonus m (extraSet m).card ≤ 2*n:=by
  let L:=(forms_finite (disc m)).toFinset
  let F:=L.filter (fun f => ¬outside m f.1=true)
  have he:(extraSet m).card+F.card=(forms (disc m)).ncard:=by
    rw [Set.ncard_eq_toFinset_card _ (forms_finite (disc m))]
    exact Finset.card_filter_add_card_filter_not (s:=L) (fun f => outside m f.1=true)
  have safe (a:ℕ) (ha:a∈A) :
      outside m a=false∧outside m (2*a)=false:=by
    obtain ⟨ho,hl,hs⟩:=hA a ha
    have hg:a.gcd m=1:=by
      apply Nat.coprime_of_dvd'
      intro p hp hpa hpm
      let:Fact p.Prime:=⟨hp⟩
      obtain ⟨t,ht,hd⟩:=hs p hp hpa
      rw [(ZMod.natCast_eq_zero_iff m p).mpr hpm,add_zero] at hd
      exact False.elim (ht (sq_eq_zero_iff.mp hd))
    have:=Nat.odd_iff.mp ho
    simp [outside,this,hg,not_le.mpr hl]
  have sub (a:ℕ) (ha:a∈A):∀ f∈forms (disc m),f.1=a → f∈F.filter (fun q => Odd q.1):=by
    intro f hf hfa
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hf,
      by rw [hfa,(safe a ha).1];decide⟩,hfa.symm ▸ (hA a ha).1⟩
  have H:∑ a∈A,2^a.primeFactors.card ≤ (F.filter (fun f => Odd f.1)).card:=by
    apply sum_bound (e:=1) (by decide)
    intro a ha
    obtain ⟨ho,hlt,hs⟩:=hA a ha
    have hs' (p:ℕ) (hp:p.Prime) (hpa:p∣a) :
        ∃ t:ZMod p,t ≠ 0∧t^2+(disc m:ZMod p)=0:=by
      obtain ⟨t,ht,hd⟩:=hs p hp hpa
      unfold disc
      split
      · exact ⟨t,ht,hd⟩
      · let : Fact p.Prime:=⟨hp⟩
        have h2:(2:ZMod p) ≠ 0:=by
          have hh:¬p∣2:=by
            intro h
            have:=((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one
            have:=Nat.odd_iff.mp ho
            subst p
            omega
          exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 2 p).mp hh)
        exact ⟨2*t,mul_ne_zero h2 ht,by push_cast;linear_combination 4*hd⟩
    apply count_at _ ho hs' _ (Or.inl rfl)
    intro t ht hd
    have hD:disc m%4=0∨disc m%4=3:=by unfold disc; split <;> omega
    have hlt':4*a^2 < disc m:=by unfold disc; split <;> omega
    obtain ⟨f,hf,hfa,hft⟩:=odd_form hD ho hlt' ht hd
    exact ⟨f,sub a ha _ hf hfa,by simpa using hfa,by simpa using hft⟩
  by_cases h3:m%8=3
  · have:=H.trans (card_filter_le _ _)
    simp only [bonus,if_pos h3] at *
    omega
  · have h12:m%4=1∨m%4=2:=by omega
    have H2:∑ a∈A,2^a.primeFactors.card ≤ (F.filter (fun f => ¬Odd f.1)).card:=by
      apply sum_bound (e:=2) (by decide)
      intro a ha
      obtain ⟨ho,hlt,hs⟩:=hA a ha
      apply count_at _ ho hs _ (Or.inr rfl)
      intro t ht hd
      obtain ⟨f,hf,hfa,hft⟩:=even_form h12 ho hlt ht hd
      have hff:f∈F:=mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr (by simpa [disc,h3] using hf),
        by rw [hfa,(safe a ha).2];decide⟩
      exact ⟨f,mem_filter.mpr ⟨hff,by rw [hfa,Nat.odd_iff];omega⟩,hfa,by simpa using hft⟩
    have hv:=Nat.add_le_add H H2
    rw [card_filter_add_card_filter_not] at hv
    simp only [bonus,if_neg h3] at *
    omega
private def credit (m z:ℕ):ℕ :=
  let a:=z/2048
  let b:=z%2048
  let D:=disc m
  let c:=(D+b*b)/(4*a)
  if 0<a && a≤c && b≤a && 4*a*c==D+b*b && a.gcd (b.gcd c)==1 && outside m a then
    if 0<b && b<a && a<c then 2 else 1
  else 0
private def extras (m:ℕ):ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | fuel+1,lower,v =>
    if v == 0 then 0 else
    let z:=v%4194304
    if lower ≤ z then credit m z+extras m fuel (z+1) (v/4194304) else 0
private def code (f:ℕ × ℤ × ℕ):=2048*f.1+f.2.1.natAbs
private theorem credit_le (m z:ℕ) :
    credit m z ≤ ((extraSet m).filter (fun f => code f=z)).card:=by
  let a:=z/2048
  let b:=z%2048
  let c:=(disc m+b*b)/(4*a)
  let F:=(extraSet m).filter (fun f => code f=z)
  have he:2048*a+b=z:=by dsimp [a,b];omega
  by_cases h:0<a∧a≤c∧b≤a∧4*a*c=disc m+b*b∧a.gcd (b.gcd c)=1∧outside m a=true
  · obtain ⟨h0,h1,h2,h3,h4,h5⟩:=h
    have hc:credit m z=if 0<b∧b<a∧a<c then 2 else 1:=by
      change (if decide (0<a) && decide (a≤c) && decide (b≤a) && 4*a*c==disc m+b*b &&
        a.gcd (b.gcd c)==1 && outside m a then
        if decide (0<b) && decide (b<a) && decide (a<c) then 2 else 1 else 0) = _
      simp [h0,h1,h2,h3,h4,h5,and_assoc]
    have H (u:ℤ) (hu:u.natAbs=b) (hs:b=a∨a=c → 0≤u):(a,u,c)∈F:=by
      have hh:u^2=(b:ℤ)^2:=by rw [← hu,Int.natCast_natAbs,sq_abs]
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ?_,h5⟩,?_⟩
      · simp only [forms,Set.mem_ofPred_eq,hu,hh]
        have hh':4*(a:ℤ)*c=(disc m:ℤ)+b*b:=by exact_mod_cast h3
        exact ⟨h0,h1,h2,hs,by linarith,h4⟩
      · simpa only [code,hu] using he
    have hpos:=H b (by simp) (by intro;omega)
    rw [hc]
    split
    · rename_i h
      have hneg:=H (-(b:ℤ)) (by simp) (by omega)
      have hd:(a,(b:ℤ),c) ≠ (a,-(b:ℤ),c):=by simp; omega
      have hs:({(a,(b:ℤ),c),(a,-(b:ℤ),c)}:Finset (ℕ × ℤ × ℕ)) ⊆ F:=by
        intro f hf
        rcases mem_insert.mp hf with rfl|h
        · exact hpos
        · rw [mem_singleton.mp h];exact hneg
      simpa [hd] using Finset.card_le_card hs
    · exact Finset.card_pos.mpr ⟨_,hpos⟩
  · have hh:credit m z=0:=by
      simp only [credit,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc]
      exact if_neg h
    rw [hh];omega
private theorem extras_le (m fuel lower v:ℕ) :
    extras m fuel lower v ≤ ((extraSet m).filter (fun f => lower ≤ code f)).card:=by
  induction fuel generalizing lower v with
  | zero => simp [extras]
  | succ k ih =>
    rw [extras]
    by_cases h:v=0
    · simp [h]
    rw [if_neg (by simpa using h:¬ (v==0)=true)]
    let z:=v%4194304
    by_cases hl:lower ≤ z
    · change (if lower ≤ z then _ else _) ≤ _
      rw [if_pos hl]
      apply (Nat.add_le_add (credit_le m z) (ih (z+1) (v/4194304))).trans
      have hd:Disjoint ((extraSet m).filter (fun f => code f=z))
          ((extraSet m).filter (fun f => z+1 ≤ code f)):=by
        apply disjoint_left.mpr
        intro f h1 h2
        have:=(mem_filter.mp h1).2
        have:=(mem_filter.mp h2).2
        omega
      rw [← card_union_of_disjoint hd]
      apply card_le_card
      intro f hf
      rcases mem_union.mp hf with hf|hf <;> obtain ⟨h1,h2⟩:=mem_filter.mp hf <;>
        exact mem_filter.mpr ⟨h1,by omega⟩
    · change (if lower ≤ z then _ else _) ≤ _
      rw [if_neg hl];omega
private def avoidRow (lo:ℕ):ℕ :=
  repeatRow 15 8 ((1 <<< 0) ||| (1 <<< 52) ||| (1 <<< 91)) >>> (13*(lo%8))
private theorem avoid_bit {lo j:ℕ} (h:(avoidRow lo).testBit j=true) :
    13∣j∧(∀ i,j=13*i → 4∣lo+i∨(lo+i)%8=7):=by
  rw [avoidRow,Nat.testBit_shiftRight] at h
  obtain ⟨r,hr,q,hq⟩:=repeatRow_bit 15 8 _ _ (dvd_refl 8) h
  simp only [Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,
    Bool.or_eq_true,decide_eq_true_eq] at hr
  refine ⟨by omega,?_⟩
  intro i hi
  omega
private theorem avoid_le (lo i:ℕ):digit (avoidRow lo) i ≤ 1:=by
  rw [digit_one (fun _ h => (avoid_bit h).1)]
  split <;> omega
private theorem avoid_no {lo i:ℕ} (h4:¬4∣lo+i) (h7:(lo+i)%8 ≠ 7) :
    digit (avoidRow lo) i=0:=by
  rw [digit_one (fun _ h => (avoid_bit h).1)]
  split
  · rename_i h
    exact False.elim (((avoid_bit h).2 i rfl).elim h4 h7)
  · rfl
private theorem digit_shift {v:ℕ} (hv:v < 8192) (j i:ℕ) :
    digit (v <<< (13*j)) i=if i=j then v else 0:=by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [digit_bit,Nat.testBit_shiftLeft]
  by_cases he:i=j
  · subst i
    rw [if_pos rfl]
    by_cases h:r < 13
    · simp [h]
    · have hlt:v < 2^r:=hv.trans_le (Nat.pow_le_pow_right (by decide:0<2)
        (by omega:13 ≤ r))
      simp [h,Nat.testBit_lt_two_pow hlt]
  · rw [if_neg he]
    by_cases h:r<13∧13*i+r ≥ 13*j
    · have hlt:v < 2^(13*i+r-13*j):=hv.trans_le (Nat.pow_le_pow_right (by decide:0<2)
        (by omega:13 ≤ 13*i+r-13*j))
      simp [Nat.testBit_lt_two_pow hlt]
    · by_cases hr:r < 13
      · simp [hr,show ¬13*i+r ≥ 13*j by omega]
      · simp [hr]
private def boost (lo:ℕ):ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | fuel+1,lower,v =>
    if v == 0 then 0 else
    let j:=v%8192
    let r:=v/8192%32
    if lower ≤ j then
      let x:=min 64 (bonus (lo+j) (extras (lo+j) r 0 (v >>> 18)))
      (x <<< (13*j))+boost lo fuel (j+1) (v >>> (18+22*r))
    else 0
private theorem boost_le (lo fuel lower v i:ℕ) :
    digit (boost lo fuel lower v) i ≤ 64 ∧
    digit (boost lo fuel lower v) i ≤ bonus (lo+i) (extraSet (lo+i)).card ∧
    (i < lower → digit (boost lo fuel lower v) i=0):=by
  induction fuel generalizing lower v i with
  | zero => simp [boost,digit]
  | succ k ih =>
    rw [boost]
    by_cases h:v=0
    · simp [h,digit]
    rw [if_neg (by simpa using h:¬ (v==0)=true)]
    let j:=v%8192
    let r:=v/8192%32
    let x:=min 64 (bonus (lo+j) (extras (lo+j) r 0 (v >>> 18)))
    let w:=v >>> (18+22*r)
    by_cases hl:lower ≤ j
    · have hx:x ≤ 64:=min_le_left _ _
      have H:digit (boost lo (k+1) lower v) i =
          (if i=j then x else 0)+digit (boost lo k (j+1) w) i:=by
        rw [boost,if_neg (by simpa using h:¬ (v==0)=true)]
        change digit (if lower ≤ j then (x <<< (13*j))+boost lo k (j+1) w else 0) i = _
        rw [if_pos hl,digit_add,digit_shift (by omega)]
        intro l _
        rw [digit_shift (by omega)]
        have:=(ih (j+1) w l).1
        split <;> omega
      rw [boost,if_neg (by simpa using h:¬ (v==0)=true)] at H
      rw [H]
      obtain ⟨hb,hc,hd⟩:=ih (j+1) w i
      split
      · rename_i he
        subst i
        rw [hd (by omega),add_zero]
        refine ⟨hx,?_,by omega⟩
        apply (min_le_right _ _).trans
        have ht:=(extras_le (lo+j) r 0 (v >>> 18)).trans (card_filter_le _ _)
        unfold bonus
        split <;> omega
      · omega
    · have hn:¬lower ≤ v%8192:=hl
      simp [hn,digit]
open OMA.S_oeis_a095811
def exceptions_list:List (ℕ × ℕ) :=
  [(3, 4075),(4,7987),(6,17803),(6,19723),
     (7,23083),(7,27547),(7,30067),(8,35275),
     (10,58507),(10,58843),(12,111763),
     (14,106723),(14,107083),(14,111763),(14,113107),(14,126043),
     (16,156643),(16,159307),(16,164803),(16,166147),
     (18,217627),(18,222643),(20,260947),(20,274003),(20,289963),
     (21,301387),(24,462883),(25,462883),
     (27,510547),(27,517147),(27,532123),(27,546067),(28,546067),
     (30,598123),(30,606523),(30,615883),(30,662803)]
private def okN (lo len t:ℕ):ℕ → Bool
  | 0 => true
  | i+1 =>
      if i+1 ≤ t then true else
      (lo+len ≤ vals.getD i 0+1 || (len==1 && exceptions_list.contains (i+1,lo))) &&
        okN lo len t i
private theorem okN_le {lo len t n m:ℕ} (hn:1 ≤ n) (hl:lo ≤ m) (hu:m < lo+len)
    (hgt:vals.getD (n-1) 0 < m) (he:(n,m) ∉ exceptions_list) :
    ∀ q:ℕ,n ≤ q → okN lo len t q=true → n ≤ t:=by
  intro q
  induction q with
  | zero => omega
  | succ q ih =>
    intro hq h
    rw [okN] at h
    split at h
    · omega
    · obtain ⟨hb,hr⟩:=Bool.and_eq_true_iff.mp h
      by_cases h:n ≤ q
      · exact ih h hr
      have hh:n=q+1:=by omega
      simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq,
        List.contains_iff_mem] at hb
      rcases hb with h|⟨h1,h2⟩
      · rw [show n-1=q by omega] at hgt
        omega
      · exact False.elim (he (by rwa [hh,show m=lo by omega]))
private def block (lo len k t fuel u:ℕ):Bool :=
  let Z:=field lo k+boost lo fuel 0 u+(4095-2*t)*ones len+128*avoidRow lo
  let hi:=ones len <<< 12
  (k ≤ 320) && (4*(2*k-1)^2 < lo) && (t ≤ 30) && okN lo len t 30 &&
    (Z &&& hi == hi)
private theorem block_le {lo len k t fuel u i:ℕ} (hi:i < len)
    (h4:¬4∣lo+i) (h7:(lo+i)%8≠7)
    (hk:k ≤ 320) (ht:t ≤ 30)
    (h : (field lo k+boost lo fuel 0 u+(4095-2*t)*ones len+128*avoidRow lo) &&&
       (ones len <<< 12) == ones len <<< 12) :
    2*t < digit (field lo k) i+bonus (lo+i) (extraSet (lo+i)).card:=by
  have H:=check_guard hi h
  have ha (j:ℕ):digit (field lo k+boost lo fuel 0 u) j =
      digit (field lo k) j+digit (boost lo fuel 0 u) j:=by
    apply digit_add
    intro l _
    have:=(boost_le lo fuel 0 u l).1
    have:=field_bound lo l k hk
    omega
  have hb (j:ℕ) (hj:j < len) :
      digit ((4095-2*t)*ones len) j=4095-2*t:=by
    rw [digit_scale (fun l hl => (digit_ones (hl.trans_lt hj)).le) (by omega),digit_ones hj,mul_one]
  have hc (j:ℕ) (hj:j < len) :
      digit (field lo k+boost lo fuel 0 u+(4095-2*t)*ones len) j =
      digit (field lo k) j+digit (boost lo fuel 0 u) j+(4095-2*t):=by
    rw [digit_add,ha,hb j hj]
    intro l hl
    rw [ha,hb l (hl.trans_lt hj)]
    have:=(boost_le lo fuel 0 u l).1
    have:=field_bound lo l k hk
    omega
  have hd (j:ℕ):digit (128*avoidRow lo) j=128*digit (avoidRow lo) j :=
    digit_scale (fun l _ => avoid_le lo l) (by decide)
  rw [digit_add,hc i hi,hd,avoid_no h4 h7] at H
  · have:=(boost_le lo fuel 0 u i).2.1
    omega
  · intro l hl
    rw [hc l (hl.trans_lt hi),hd]
    have:=(boost_le lo fuel 0 u l).1
    have:=field_bound lo l k hk
    have:=avoid_le lo l
    omega
private def window (lo hi:ℕ):Prop :=
  ∀ n m:ℕ,1 ≤ n → n ≤ 30 → vals.getD (n-1) 0 < m → lo ≤ m → m < hi →
    ¬4∣m → m%8 ≠ 7 → (forms (disc m)).ncard ≤ (if m%8=3 then 2 else 4)*n →
    (n,m)∈exceptions_list
private theorem block_sound {lo len k t fuel u:ℕ} (h:block lo len k t fuel u=true) :
    window lo (lo+len):=by
  intro n m hn hn30 hgt hl hu h4 h7 hcard
  by_contra he
  simp only [block,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hk,ha⟩,ht⟩,hb⟩,h⟩:=h
  have hnt:=okN_le hn hl hu hgt he 30 hn30 hb
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le hl
  have hgt:=block_le (by omega:i < len) h4 h7 hk ht h
  obtain ⟨A,hA,hv⟩:=field_set lo i k hk (by
    intro a ha'
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 4
      (Nat.pow_le_pow_left (by omega:a ≤ 2*k-1) 2)) ha)
  have:=reserve h4 h7 hcard A (fun a h => (hA a h).2)
  omega
private def batch (hi:ℕ):ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | lo,[] => hi ≤ lo
  | lo,(len,k,t,fuel,u)::rest =>
      block lo len k t fuel u && batch hi (lo+len) rest
private theorem join_window {l m n:ℕ} (a:window l m) (b:window m n):window l n:=by
  intro i j h1 h2 h3 h4 h5
  by_cases h:j < m
  · exact a i j h1 h2 h3 h4 h
  · exact b i j h1 h2 h3 (by omega) h5
private theorem batch_sound {lo hi:ℕ} (L:List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (h:batch hi lo L=true):window lo hi:=by
  induction L generalizing lo with
  | nil =>
    simp [batch] at h
    intro n m _ _ _ hl hu
    omega
  | cons x L ih =>
    obtain ⟨len,k,t,fuel,u⟩:=x
    rw [batch,Bool.and_eq_true] at h
    exact join_window (block_sound h.1) (ih h.2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem batches:window 428 4194305:=by
  have c0:window 428 14885:=batch_sound
    [(57,5,1,10,0x380700600c403702203806808100c80880801a010403100e00003000006000602202203005808100740880601600840160260380680c100440b010016018400e02201006804100280280500600c4007),
      (192,6,1,14,0xb80602604040ad01201802800102440580b00600c408e0220100680a102300880c01a008407d01200c207602203806802101c00380700a014406e0220200680c101340280500600c40460260300880a101100980201a018404102403004806100940b81401a018400d),
      (224,7,1,8,0x2201801800102d40881001201840a000a01401803101d80b812026048407402603808802100d40580b00a014402602403004806100640b8080260284014),
      (256,8,1,8,0xa01401803103f80b81202200840ed022018028001024009810022020408902602808804101440b808022040404802e0400980a100600900c0120184011),
      (288,9,1,6,0x380700a01441160360180b804104240300600a000018001834009806006000409102e03809810102000480600a000400d),
      (111,10,1,2,0x4803080580c8140320284005),
      (209,10,2,14,0xe81202e05040a103a0080900c01201802800202680e81000a000409503a0500b8041023804803081fc0f81603a0580b80a006000807901e024206702e03801800101840b81000e000405203e0280e810100f80300600a00001800180c40f81203604809006012018802502e0180a812100581281802e0584002),
      (352,11,2,23,0x4803085780e80402e038415c03a0200c80e105401281602e05041290520980e814103f00f81000600040f801a0000580000e00060ed01e03c0380700a01401803203981482803a04840d50360180b808103140c80a00600040b90460780f81e102d00900c01201840a103e0100e80a102640f80a02e04840840360480900c01201802800201f40b80200a000407803e0380b80c101b00b80800a000406903a0580b810100e40f80802e01040300360600d80c100200e80402e0584000),
      (384,12,2,16,0xc80f0859807803085381480603e078412501200c211e03e0600e806104640f81c03a008410403a05801800104000780600600040e50320500c80a103400900601201840a003601802800101600e81600a000403500c01802800006000601c01e024201603e0400e806100500c8140320284008),
      (416,13,2,11,0x360540d80f10658158220520501282203a030818803e0300e81c105e40d80c03601841600620381780a04a0480f81c20554158180520801280200e00080ec02a03c20d603e0200e81a100e00e81802a018403403202801800100c41480603e0184020),
      (448,14,2,19,0x3202803800106601481203a050419501e03c0680d00a01401803206381481003e048417d03a03001800105840c814032028414d03a04c213e02401804806104a01481a04a050411404605002800104440e80400e00040f004a0380e818103601282403e06840c802401804806102f01280203a010409904a0800f802101e00680d01602c0380700600c80560360480900c01201802800200d40f81a03a028402d),
      (399,15,2,9,0x2403004806106341280403e038417003e028018001043004803084181280e03e04840d40560700f802102240480600a000406403603004800100701481803e0584011),
      (81,15,3,5,0x120240480300e01c604f04a05001800100e81581e052090403506c030178060360600d80c200881281803e010400e),
      (230,16,3,8,0x5e0a01581c102b40d803082381482604a070408c05608012802101c40900c012018406101200c204604a01803800101101281e0420604025),
      (1,16,2,1,56311501439647744),
      (281,16,3,15,0x48030843c15802052010410a01602c01803103dc1481004a05840ce06a0300d81803601804800202d412822032050409505200812818102481481a006000408e04a02002800101641a80a05e08015806052078805605e028158280360480900c01201803800301480981300e01c402f00c00002800006000602205e0481481610068090060120184001),
      (544,17,3,26,0xc0180280000600061e804a08c21e602401804806107700300000a00001800187640c81403202841d406c0180d80c03601804800206e01882a062070418c064050158240320500c80a2062415828052058416805609814822105901780e04a0080900c012018815507a090158060520901281a205040c805084f80d803084580a81200600040f502403004806103a4178200560201281e00a00080e405e00812822103241780e05600840c802401804806102f01481404e07840b00220000700000e00060a504a01002800102641900a0560100c814032028804405607014810100c01580c04a0584024),
      (576,18,3,28,0x1602c03807108d813812006000422c0260000680001600062150860481e8080760e81a83005204812814308001580c0240300480601200081e107a0e01d81a06a0a01781a0560801280a307701a8200560a01480604a07881cd05e0701580a0520600c814207041482604a04041b508e0c01a80c0560601281c206800d80600a000419905e0a814824106200c80a006000415d05602014814105240d80c036018412d02401804806104901581204a06840dd02a00c20d604a07c20ce0220440680d102d81580c05206840890140280380000a00060680620381480404a080018002018404803081781480404a008403802a00c202e04a09002800100741482204a0784011),
      (608,19,3,16,0x1781e052030425404e04801800108d41a8240560500d8180360188190032014218e05603814818105b41481a006000415404602802800104d01782005603840ec052008038001037410803082f804803082981781805206040a004605002800102000d818036018404c05e0081482810110148080060004001),
      (223,20,3,7,0x2204403807103781780c05602040b106a0201581a102641a820056058404803603c203e0620481480e100e41580600e000400c),
      (417,20,4,36,0x158250865c1d824062020178280560a8818505e068158180520a001800206041a80e05200841760520680900c01201803800205c80c80f032014416f05605814820105b41181e00a000416a052094216705e0201480a105780900c012018414e08e0d01e82005e0781481a205241e8140760b81b81406a05817810052070c12e04e06c21270560381081e00e00003006006000a1090860381882a0620701880e05e02014822303440300000a0000180018328048030831c158120520600d80c03601880be0860d01e828102e41380f082bc1380c00600040a905603014818102540900601201840910320280a8121023804803081fc278260920401d82e05e05015826052010c07d05206420770560a4205f05e07801800101781782c05205040460620a81881c06203802800200f80d80f03600c40370420300a806100641901e0640280c8140320280b80002c05805800380440900c012018400a),
      (672,21,4,42,0xa80900a0140180318a781e81006a0c81780200e000828d05e0ac227e0420180c814109c41781200a000426c02403004806109640300600a00001800189100a80c006000423808608817818108b40a80c00600041f907a0381781a05605002800207941c82a06a04041d806a09815808106e00780600600041b403602404803106b809006012018419c05607c218e06a0601883005e05815810206201580a042048418404e03c217e0860181d82806a01817804205c01a822056098416100e0000300600600061600760e81b02a06c0181a81c05e0980d80c03601802800405500d80c012000413900a01401803104d82184207a0d81d81605e098812504200c21060760781580c103e01181400a00040f502a00c20ee06a0601882a0620701880e203a40a80600600040d90860801e82e0760381581e202f00900601201840a004204801800102742380a0860a81d81406a048808905e0100d81202403004806202140c8140320280380000c01801800281901781e056020403502a048058000140280300600a00001800300a01a8320560184011),
      (590,22,4,18,0x300600a00001800187f00d81803601841f902401804806107301a82c05e0b841b80920602182607a0981780c206800a80f00a01401803185981a81805e03841640660c01782a105501e82c05e0a8412502401804806104601d80a06a0d01780800a00080f806a05001800103c41a81400a00040bc02401804806102201d83406a0081900a05e0900c80a00e000c08008e0102180e07a0781a804201f41d83805e018401400c00002800006000600d),
      (1,22,3,1,25242116096),
      (113,22,4,2,0x6e0c81a820101341d81206a008400e),
      (736,23,4,31,0x280500600c42de0660b41381b10ab81a80805e08842a901201802800109d41081e02a048426905e09802800109841a81605e0a842400620a81881c06203801800208f01881603202842250760c81a802108641900a0320500c80a006000820c02401804806108001180f01200c41ee05e01811814106f00d81503600c41a606c0301a81805e0a80d80c03601803800305541a826016000415007a0b01d83a105041d81c06a01817824006000813d06a0a0188240260000880001a000a12904e06001800104041e80407602840fc06a0301781a103b40300000a00001800183440a80601e0000500a00c01802800006000c0a402403004806102841d81606a040409c06a0580d81803603003800202600c80a006000409502401804806101d01a83405e0184015),
      (768,24,4,16,0x620701880e109b01d82606a008425406a01002800109440900c012018421d04601422060620a81881c0620380280020764238420860301e8260760c081b80760081a81e106a41881a04607841610760601a8201055418823085180300000a00001800183041d82406209840a102401804806101900c8140320280380000c0180180028160238400760401a82400a0008008),
      (800,25,4,15,0xd80600a00042bc0360600d80c10a841e80e06a060421506a0c01981e107600c80f03201441d602401804806106700900c012018418108e0502180207a0601d81e02e0000700000e000e17900c00002800006000610901201802800103341e82407606840c50120000380000a00060a008e0182181007a0781d838201c40c80a00e000401400e00003000006000600d),
      (832,26,4,13,0xe01c0180310a5804803089f82482e07a0301d82a00a00082580920d0238220760b81a82c207140380000c018018001871009006012018417003203c0c805104381e82207603840e107a0801b01806c0300d8180360300480030314248160860381e80806a068808405a0780900c01201802800201f41a82d081380480600e0004035),
      (864,27,4,14,0x920301e82c10d341b0060360600d80600e000831c07a0a01382410ab421814076028429000a01401803107781d82a01a00041dc0640a00c80a106740d8120240300480600a000817500e00003000006000613908e0901e82c104a018807084580900c012018410902403004806101542982c08e0b0218220760608041),
      (896,28,4,13,0x360180380010db42983a09e0802484607a098834401200c0380700a014632e0860501e82810c741680901200c425607a0080280010740278300920b82381407609081b50320500c80a105742780e0920702183c076020814c0860a01e81a0620a81881c06203805800304a02182c07a01840d401201802800102e01d82600a00040a4),
      (847,29,4,12,0x1e83b08d382183c07a070430808e0281e81a10aa41900a032028421000c0000280000600061d90360600d80c106e01880e006000417c0860301e802104b00380700a01440c60360600d80c101d018807081580900c0120184035),
      (81,29,5,2,0xb20602982a09e0602480a20128248440860584026),
      (960,30,5,23,0x120180280010dc00380700600c43460ca0b83084209e0e82483c20c741382108b980380000c0180180018b202380608609042b40620701880e10a940d80c03601842a108e0f01e80210a340d8180360300480000e00002800288d41681e03604809006012018820801a0340580b108182c82a09209041f100c0180280000600061cc0860e01c830106c42380407a0d8419d0a20902881208e08821802024018048063067023834086050417c09a0e02483e0860b81e82a202600900c012018406101200c20460a60e027832101042380a0060004025)] (by decide +kernel)
  have c1:window 14885 35276:=batch_sound
    [(992,31,5,18,0x720600b01601a0000580000c0180180030f70278420920f02380808607083a40360180380010e802481a00a000435c0920e82382e0860b00280020d340c80508c582780608e0b00900601201882ec0860b80180010b741681e0240300480600a00081f903a074088111063823838086048417900e0000300600600061540920782380810494218360640a00c80a00600081090ca0e02c8240a6130278080920e823816302f00d80600a00040910920f821820101102180c00a0004014),
      (127,32,5,2,0x21837081f82380e0860204078),
      (897,32,6,36,0x9006012018435500e0000300000600063460a60d02183810d040900c014000048060120000280028ce82c8440a6138278280920c823822086070c3320860100880010ca40480308c7c0500a00e0000280018be42781808608042f60320500c80a10ba82984a09e0c02581e0920c02180a0640780c81400600102d100c01802800006000629509e13824802108d80d80600e000423504608c0580b00e01c028052089c1b81400a00041fa06606001800107780900c01201841d20320500c80a106f8358400ce0e0308600a6050248120860a0c19d07209013812105d40a80c00600041690920182383a104280780c006000410908e0082183e103f807803083dc2102404207840ee00c0000280000600060e208208c20bf00c0180280000600060b502c000078000160000500000c00002800006000e0a60b20202980609e0c02384208605803800301642183b03603c0d8031813c2381008a0c0403108e0082181a0820a01b828200a413824006000400d),
      (902,33,6,38,0x900c01201843850ca0703084e0b20702984609e0c82183030dc41382400600043400d60602983809e1102380a0640780c81430ce00380000c0000180018c340d81803603042ec04e0780180010ae40d80308ad82384001600042a500c0180280000600062980920302181010a402083708998248140720c01882a0620701880e006000c25000c00002800006000624d08e04021812108f02780208e0c02183c00e000822d06606c220e0320500c80a108302981409e0a8420004e03c21f600c0180280000600061e40ca0d82c8260920f0238280640500c8143070421829086f82c8060a6080278340860f081640160000300600600061240b20b8278460920b02183a204642484808e01841100d61783084a0a61402781009208823842304040900601201840f40540480a812103100d80c01200040b500c0000280000600060a90920202180a101700480600a00040400860cc203e08e030038001008011805080381882a0620701880e01e0000500a00c018028000060010004),
      (1,33,5,1,35979534336),
      (153,33,6,4,0xd80901200c40970860e4207709e0182081e100a42780808e0701b03006c0300d80c036018c022),
      (1088,34,6,26,0x2481a00a00044310921002381610ff41b03006c0600d81803601883c104203c23be0420240280500600c63460a61182383410cd42980209e0982480408e0b0832008e0f422f600c0000280000600062dd0420300180010ab40c81403202842510a60902480a108c0308280b209841cd0c20902982609e0b024836206e00300000a00001800185d42480a08e110415506c0780d81803603004800205502481608e0a040f508e07003800103b02c83e0a60182483408e11080800a60202783e08e06801800201e40c805081d80d803081180900c0160000480601200003800280f40300600a00001800180702482608e0084005),
      (678,35,6,19,0x8e0281c80610a703680c0d6140338220c20882981808e0a0c28803202801800109742981c0920782383e00e000820105a0780900c01c000050000120180480000e00002800407942381e01a00041d408e0901b01e06c0180d81803601802800306e02b82a0a61402783c09201823820006000c1b50c21202783a106843100e0c20b82483a08e0081881c062038c1980820281b828104b02783608e07040d509211c20960ae10801800102242784e08e04040840920382280c100800900c01201840110360300d806100200c80a02a0484005),
      (1,35,5,0,0),
      (441,35,6,16,0xca188308400b204827830206381b00c05a0900d80c036018817e024018058000120180480000e000a17509e04023844104582681c0920f040fe08e11420df04200c20c704e06001800102c82482408e07040ad03203c0c8051025c0580000c01801800181b4048030819c0c81403202840650920b802800100a42484306208c1881506201c801703c0300780c01600003000006000a00a),
      (1152,36,6,20,0x3600c244e0e2168358260ce168328260b20702983031100248120720a843e50240300480610ed42c83e092100435906208c1881506201c62f60921102083210b540480600a000427104e0780b0160220000580000c01801800309402484206e0a041f40d60083084a0b2140298140920181902803202803800407941c80c04207841b10a20d8288240a20480900601600004806305200d80600a000410909e0a003800103501180f02a03c40be0640500c8140320000b000016000a0b909e0982281e102b02780a092020407100e000030000060006025),
      (231,37,6,6,0x9c0a813824102801882a0620701880e04e06080910a60882783c102300d81803601840700ce0c83285c0ba1082c816201902780c0160004038),
      (953,37,7,31,0xce1083280a0c21582983020ed8358140c20f02c83a0a60202781c00e000c3a10240180480610de40e81d01a03442b70ca0d82780210a280d8180360300500a01200002800289f40300000a00001800189b80900601201842350b211829828108840c8050883c04803087fc2781a06e02841e209e10421c709a03803800106a43080e0a602841a609e1381b01806c0300d81803603004800306281081e00600041720b2150278220140000380000a000a16a02401804806105740580b00a014411f0540600a812104481f82a0240300480600e00080fa04a0000f80002600060f50b214029840102a81582b00a01440a706c0180d80c0360180901201a0000500a0120000280040184048030813c328020c2150404106e064202f0b60702984e100140c8140320284002),
      (582,38,7,21,0x660481081e108f01f82a06c0900d8120240300480600e000c22d04e09001800108600d81503603c41ee0f20583885e0da018338580c20b0298020260000500000a00121e90d61a83084a0b21502781a20774328300c21482c82609e12081c804204801800107100900c012018417902403004806105541881c062038414d09e03819830104642c8580a602840d800c0000280000600060d10ca0582c8520a60e002800203303281e0c21602982209e11080c903201420ae0a61481882a0620701880e01600003000006000e08901200c20860b20300280010114308100b21584024),
      (1,38,6,1,42431422464),
      (633,38,7,20,0xb20d029840109c83583a0ce1903085609e07082420a60c02783406603001800207b40c81403202841d20b20e82984e09e10002800207343285c0c20902c81e09e01081c606c0480d81202401804806206c40380000c00001800186280c80a02a038416e05a0780900601201802800205a40300000a00001800185682c81c0a605041310f21083c82c0f20583686c0ce190328420c20582783c40434328400b20082781e09a0e080e90360300d8060140280480000a000a0b504e00c20970a608027832102540380000c00001800180e80d80600a000402e04e054201f),
      (1248,39,7,40,0xa60a80900601201804800213600380700a01444d60e20c83682c0ce150308080a60f02783a312b00580000c00001800192342f80a0b20602784e082078847c06c0601b00c0360600d80c211d40c81400e000446d0540480c8140320280a812211502783f090b82883c0a20c01b02a06c0780d818036030c42404206c24060420600980001c0000380000c0000180030ff40780600600043f10a60202780610fa43082a09e0981480001c0000380028f140900c0140000480600e0000280028d54368120d6180338100c21682c81409e020c34403603c0d80310c583582a0be0a02983000a00083050360600d80c01a00005800012000a2e00460640d80901200c62ce09e0f422ae09e0182702408a0c01882a0620701880e04e0900180040ab4358160ce0a8308200b2010829902403004806109f42c85409e080425400c000028000060006229042054220e04201801800107c01c81b01602c01803186582c8320a603041900d60502783e105b4338620b20382a85009e0281b83200a000c1610b205827836104642981409e0a80f000022000078000140000300000a00001800483f43f8280e2148358040ca0b02c82e09e008c08c07206019830102203082e0b21282981a09e11880650da140358100c20e82c818201403385a0640780c81401a0008008),
      (1280,40,7,24,0xa60a82281e01600003000006000a4d504202424c60ce0402c846111b41c80c0340680b80001a00003006006000c4180140280380000a00064100c20502c82e0a60b005800210101b0060360600d80600a00083e80ce020328320c20802981e20da00680000c0000180018d540d80308d180c814032028431102a02422e60ca0202984e108f00480600a00041f90820a01b81e106e01081801e0000500a00c01802800006000c19004e024217e0b20e02b854105201b82800a00041400b20282983c103140d80f03600c40be01200c20760ca0c02c84c101c43082a0b20302984201a0008008),
      (1302,41,7,22,0x2c84e0a611844e007209c0280500600c64a61060d03f8720da008358340ca11830858311642c85505e0bc03807190982984c0820d044050640a0190140320500c80a20fb43f8700e20202c8360a608083cc04e06c23b60ca0b02c82810ec40300600a0000180018d702103604e0181080c006000832c0360240480310c38328180a61301900a05c0b80c80a0320000b80038c303082a0a60f82081e00a00082fd00c0180280000600062e404e0781080c10b241c82404e0600380000c0000180028a942c8400a6078424c0820781b81405a0780900601201802800306e00c814032028417c06c0600d81803601802800201f44486e1060683880c0d61a03281a0c20c0c030),
      (1,41,6,0,0),
      (9,41,7,0,0),
      (1344,42,7,19,0xd60503385e0c201805800214f0308500b2160451502401804806114200d80f093d82e85a0b208044b10640780c81411240388060da160358320ca0f084700a20a81b03006c0600d81803601804800310e43680e0ce020308340b20e884250e2100338260ca00830824210043681a0ce148328500b20f883ad06600c23160ca100308200aa07802800209800380000c01801800186d00900601201841840120180380010484190140420300c81403202880c10820a002800102f0358520ca0a8308380b20c08050),
      (1166,43,7,15,0x3882c0d6188338480ca1202e84e0b2068c3f40360240480310e98328280c2048431d0240300480610c343284a0c20b82c84400e00082e10320500c80a10b500300600a0000180018970368640b208842180240300480610844388500b213841cd0c21102c8460620a81880e0340000b80001a000e1910b20882a85010434308220b2018406802403004806101841f82a0240180480600e0008010),
      (1,43,6,0,0),
      (209,43,7,4,0x4a860116178448380e20e0368600ce008328240c2131006e03601803800101b40d80f080dc3f8200ce160328020c2098801d),
      (1408,44,7,18,0x4803094182e83c0ae150450006208c18815113381b0060360600d80601200084ac0320500c80a112540280500600c445e09a0700380010ff01b80a00a00043e10ca1383084810ce41c81200600043350360300380010a401b01806c0300f8000360600d80c02c000090000160000500001200002800586741080903203c0c805186383681e0d60d83382c0ca18081590fe0583c86e0f21603c8420f20b03c8160da02033812405400900c01201840e912e0183684c0ce158328060c20802c84a303601880e0420604005),
      (1440,45,7,17,0x1b0240360480900c01201885890620701880e111e4288030360540d80f19018338460c20f043d10a20240480310ef8368580ce0f83284e0c206883a406e0a00280010d703082a0ae01842f50c20800180010bb0338220c203042a50320500c80a108d41881c062038422d01201802800106f42280c07206041b10fe0b8388460da170338660c20d002800306a41100002e00008800185e407806006000403d),
      (1359,46,7,16,0x560001102202200064d00d61a032836112a41880e02200044040ce178308300640a00c80a210041900a0320500c80a01c0380680000e0000300600600103e80ba0182703c04e0480180020f943681a0d61483380c0ca04883a402200003006006000637c01e03c0380700a0140180320c58090060120180480000e00002800289100900c01201842050620a81881c106e0358120ce0c041880da1983582a0ce0503282020584338420ca16040bc0a203c0d81503600c6016),
      (113,46,8,2,0xa206c2880907e054048032019c0d818036030405e),
      (678,47,8,19,0x480600e000426c0e2088358580ce1483284a0c21502b84e309500900c0140000480601200002800289443385c0ca108423d1061603f81a108702683800e00041f506201c21b60ca1401c80c105b42080a00a000415c0ae03c21460c21202a83c104800680d00600c40e60ca07830802103843686c0ce020328540c202880c909a0700380010294418440fe0a8358180ce0f03284e0c2168c08d0ce10030806101e02881e0a20601b03006c030168240360300d8060120010059032014204e),
      (1,47,7,1,0x3084f0320640c8050220448000)] (by decide +kernel)
  have c2:window 35276 75077:=batch_sound
    [(825,47,8,16,0x4b8081160b03f86c0e21b8328500c2128c31d0240180480610c043083f08b3c2a83c0820c842750ca098308440ae0d801800209b80c80f03201442570ca11830850108d83283609a038422d0ca0282f850108a8368600d6008338040ca16081cd0d60203381e106f80900601201841510da0083384c0ca0c83084e204042682a00e00040f20c2058288480a20902881202403004806303283185a0c60a83181802403004806012000c016),
      (1536,48,8,29,0x3084e00a00045bd00e01c02805116b8138240420180300600a00001800296902101804206045a10ce16003800116101f82a0240300480600e00085290d600830814113641882a06207044d50ce0103285e112740480000e00002800190b43284308ff83280e0c203043951121083f8640da1683580a0ce0883283430e003286000a000437406c0180d80c0360180480020c100c81401600042ed0ce18032856109e02102a042060426801200c223e0ca1443084b108d8328240c20581c806006000821d0da11832852107c42101e0660481081e00600081b40d60e833838106443584a0ce120308260ae078812d0c40701882a0620701880e204042281207209040700660a801800101303080c06e050402c),
      (1568,49,8,30,0xe2018368200ce06032822218743b81c0e2140358520ce0803285c00e000c61406c018168240360300d806217800900c01201845a1062054188071149804803093d80c805093580d80c00a000448101201802800111502100604201844480e20a0368240d60303384a210942680e06c0c01b0180360600d80600e000c415106188388600da0b83580a0ce1103281230f143580e0ca01043ad09a0700380010cd44a8321060c83f8300e2100368100ca068c3080ca0c00280010c14338600ca00842810ce14032816108240d80c01200041f902401804806107c03385201a00041b80ce13002800105c00900c01201841450ce13c20ce00c0000280000600060c10f61b0368460d6048338040ca18801800302800680000c01801800181300d803080b81080c032028400d),
      (1600,50,8,29,0x1a0340580b00a01401803218383685e0d61582e85400600085fc112068418680d609033864216b03681e0d6160270180960f01902804e0600c80a00600105a50d608032850116140900601201845840d60d833806115601b02a06c0180d80c03601884d00da1283283611254338600a2120288240a20480900c012018c46d0ca094240e0e20d83282410f301900a0420300c81403202883980720600180010df40d818036018430500c0000280000600062d50140280380000a00062940620381081e109e01900a0360480c81403202809006012018c26c0360480900c0160000480620944358160ca0102083c00a00082490da0f0358620ce0083282a208a02b81200600041d912e1a83f8200e2158358220ce14832830306840c80a02a01840f504a0000d00001a00060ed0ca0bc20c60420600c814100501b03006c0300d80c0360188011),
      (1632,51,8,15,0x1602c03807119583380a00a00045780360180280011540310460c40a81882a06207083e00b60e00380010e302283c00600043640da0300580010c744582a1060e03f8040da0d03581e0ce0d8c25106c0480d81202401804806208502702a04e090414809a1181901e0640280c81403202803800305000500a01200002800184600680001600003800183b03685b082d8090060120184064),
      (1664,52,8,19,0x4181e0fe02046500640280c80a118d035867094782083206e0c844f40e20903584e112b00d8120240180480600a000849005a0780d812024030050000120180380000a000e4090f21083c82c0f20583681020dc43584c022000434d0640780c81401c0380680000e000a3140240180480610b800900c01201842591121c036834109503881c0d60f042150da0b035806107343c8400e2038415514e1904b87812a0f0458821061383f81a0da0c805800405000c8140320280900c012018813900c018028000060006094),
      (1696,53,8,9,0xfe038388060da03022842214901c80f09058358080720c0440d00c0180280000600063ec0e21080580010c8419806006000426906201c21560360540d803100f85185212e058458601121184180a0fe1c8388280d61790015),
      (1728,54,8,11,0x7e0a80900c0240000700001a000048060120000380041aa40d8180360180500001200002800299840d803099184b82e112040418680e2018860512e048458701061483f8740e213836860315a4388340da1b0444c01600003006006000644806201c23e60be16802800108541880e042018416904203c202e),
      (903,55,8,2,0x3603002800109104b86612a1e8458281061788134),
      (857,55,9,9,0x360300380010a244e8201160284480410a1503f82600e000c2660cc0301980c106283884d03e07c0680d1853c4b82c12a100458841120a8418160fe120c13a0c41183102a0ae0901882a06207001800303940c81403202840c50720d81081210088418500fe0f8400e),
      (1792,56,9,18,0x1e00c0380700600c66e600c0180280000600066e00620701880e118a40380000c01801800195b00d80600a00045690160000480000e0006518032028018001104018807090384a86e116008448380e204884081120a03f8200aa0c80280020fb40480308f981180a0360600d80c00a000834d1061e03885e10ce44181c0fe1983885c0a20d809006012018c2b4032014224e1060d83f8720f21183883c05600013026026000e2281060883f85810750458860e20284129),
      (1824,57,9,12,0x380000c0000180019c242283c00600046a91160e044858115804485200e00044c40240180880001600004806012000a4480720a80180010d844b82c12a1684181e0fe14883440fa0a03c85c064050110000320500c800022000e3050240180480610b803b84d089380d81503603c41ae0120000380000a000610c),
      (1856,58,9,10,0x45882112140418780fe17885fc0640a0190140320500c80a215140380000c01801800191b04a86e0fe11843e00ba10801800109640c80f02e05c01803188f8310540c40702a81e0620701880e00a000c1fd1061d03d83c01600003006006000a0c406c0a81b0060360300d806202b03301809c0f01981804e0488061),
      (7,59,9,0,0),
      (1881,59,10,25,0xd80600e000475106c0300d81803603009000022000050000120000280041cd80900601201847090240180480611a744487a1061f8467a03201425e71061083f82c115c83d8720ae12044f911619844882112083c82c0f20580380000c00001800291c8518341360784b8621121b8418300fe1b0c4610320500c80a01c0380580000e000a4250fe0b03c80410fd4458020fe1a843ce0360300480010da82b81e08a0f0430a0fa1403e8460fa0783c8200640280c80a30be45f8b01660d85688c13a0d84b86a12a0504487c0fe0e102c90cc0c019830107181b03006c0300d80c036018814e01201803800104a84e8481220c83f81200a000809200c00002800006000606a01201802800100b82083c00a0004029),
      (1862,60,10,38,0xe0000300000600066f11060183c86a11bb02101804206046d90160000300600600066c400c01802800006000667c0aa064260e0640a00c80a117841882a0620701880e0420480300600a00001800396301780004c0980d01a0260000680001402802800395e010818006000454d12e0204a8181160e8088002125021018042060444506e02802800110042700604e01843dc0240300480610f345385e13a1b84b82012a1d0448141061e03f81201a00103a40820dc0d80f03600c638e0fe17c236e0fe1e83c87210d400580b00600c42e60ae0301c83610a300d80600a000428006c0601b00c0360600d80c209940380000c01801800189100500000e00002800188843f84a016000421513a2484b8341122103f85a208000c80f03201441ae1461204e86c12e1484a8061161404186a306743e81e0fa0501900a032028817c00e0000300600600061480c61081901e0640280c8140320280b80002c058090120240180580001201804800604602b80608a108409d12e0683f83c04a0000d00001a000a0710fe1303c850101342683f080f81080f08058598121460784a8201121d8418540fe098c011),
      (1,60,9,0,0),
      (57,60,10,1,191436004424433666),
      (278,61,10,4,0x480600e00041150140280380000a00060c80320280c80002e0000880000c00001800301540480600a0004019),
      (1,61,9,0,0),
      (1673,61,10,21,0x12e0384185c119e80500a00e00002800199041b03006c0600d8180360180500001200002800398283c8160ae0d82700c08a0901380c006000c5861060a03f83e116044281e0fe0d0452104206c24ff02403004806113a84781611217044d601602c018031127c4e81a12e1884a86c11607844836106030c45e06c0c01b0180360600d80620e085388012e0a04486410606883561361683f80a10cd44184c0fe1c042f61061bc226f12e0e84a86e11e108458541120403f876306740300600a00001800184b4418500fe08040d10a21082882a07e0481b01e06c0180d81803601804800402a44e86c12e110448860fe1508062),
      (1984,62,10,26,0xbe0980980011df4190140560000e8000320500c80029ca40d81503600c0480900e01c86fe1660685682413a1d84a83021be42282d09b981b01e06c0180d81803601886c80a20301b03006c0600d8180360180900001a0000500001200002800517542d81c00e00045a01160383f85801a0000500a00a000a5941160583f82c11530378360ae0f044700c41503101c0620701880e04a00011000022000e4650f61983783c10f14568881461c84e84010611083b11061b02a83c10de03d80f0de0542582d0320140981300600cc2f61062003f83010bd03c8420f20b03984600a000824c16a2d05189613a1304584a11211041804308344486a106060420406e0c80280010804288240a20480900601201881dc1061502f814107502e830072030417c0820500b0000260000580001400002800301741381e0060004014),
      (2016,63,10,24,0xfe1800380011f3409006012018479c0240180480611b101981509af83e8460fa0501902803202886711121283f860119400380000c00001800198342e84800600045740620701880e114445985812e1c0458440fe13884e800c0000280000600064a51120683f812112500d81503600c444e0420780180011120458121120a043ad1460e04e84212a030468301121083f8740ba0480180040ea44587a1121784308024030050000120180480000a000a30100c0000280000600062c50be0f02a80a109d42d807086983301e066078419c0360300d80610490448121061a03f8420be07880a4),
      (2048,64,10,23,0x1200c27ae0140000380000a00067790f61502280005c0001380004a0000d00002e0000680000c0000180051d142681c00e000467d11617044878119404b84a12a17045b412e0904a8521121a84184a10416820828316a04b81a1061d8451506c0781b0060360600d806214502d80e00e000447014e0804583c11204841874210045984a15a0685382813a2204b8621161404481e10616103711121b80380010cd40c80508bd80d80c0360180580001200003800289c44584c1060c8426c0320500c80a109800900601201842440140280480000a000614810620039832104944484810610040dd12a1e04487a101f45989a14e1a04b82c12a18045862106120c050),
      (2080,65,10,21,0x4e83e12216847e900c01802800006000671c0ba1381982411b745086213a2384b83612a11086b10360540d803118983986e0aa140455502a024251e112208418340b603803800213e00c80a006000443d0420780180010f802080a00a00043b10de1080180010d040900c012018429912e1d04a8421093044846106070423d11611044852108401b81905a03c04803185781882a0620701880e01a0000500a00c018028000060010140166148568121461404b81c1121e84185e302100c805081b82d81c00e0004021),
      (2112,66,10,13,0x4f83613a1904a8441160e04482a0ba0c0c7e10720180180011de00900601201847600620541880711a184a8401161b0461111618844828115743e80a0640500c81401600084b501200c247e03203c0c805110180d80308c584582a1121c042b41161584480610404458521120584008),
      (2144,67,10,10,0x15a0905489e14e1c05180813a0184b81412a1704484041e143b85b095f8408300f61e0448d1462804588410e605388213a0e04a81e116138834401200c22fe12a1184486c109141b00c0360600d80c01c000050000120000380000a00101b10de0182b854106044487800a0004134),
      (2176,68,10,12,0x380700600c487e0160000500a00a00068101160d8398320160000500000a000a62109c04813812115200c81403202844c811a060458801021c83305406604801800311844a8421121c043bd01200c22360160000480000e000622d1461a044822108106981418e1805f80c14e0704b84012a1484586c01600100d800e000030060060006020)] (by decide +kernel)
  have c3:window 75077 122501:=batch_sound
    [(2208,69,10,10,0x3601802800120142883006c0601b00c0360600d80c012000c79914e0084e85a12e1204a87c2136418807091781f82a0240300480600e000838513a1c04b8581161f83d860209640580001200003800187303e80503203c418e16a2385689414e0d05180212a1304581c301044a8941160f04038),
      (2240,70,10,7,0x1460604e83412e2584a84e07600011022022000e7a000c01802800006000655000e0000300000600063190240180480610c105180613a2604b84e12a1a04101e082078c26c0320500c8000220000700001a00003800301041882a0620384025),
      (2272,71,10,5,0x4e83e12e04048cd06a0001702e02e00068640620701880e110e00d80600a00041b800c0000280000600060b9),
      (2304,72,10,7,0x288240a20480900c01201888e902401804806122600480600a00047c903601803800117445a8761660705388812a200858d03203c0c805110d85680814e1105182212a1888371),
      (1407,73,10,7,0x12a10c257e18a2806083415a1305188c12e0404a88e314540480000e00002800193c00500000e000028001933409006012018443c12e0e84a80210a0a80380020f445383a13a1084506c0ae0c02281e006000c03d),
      (929,73,11,3,0x4b88012a0f8434d12e1e422cf12e0304a8740160000500a00a000a2a5),
      (2368,74,11,10,0x2a81900e01c028051a4d8638ac1822785f82c16a1f85982a15a0a05188212a0d908250360600d80611b20548081462084e87e12a0904782c016000c63c01600003000006000660503603c254e18e0606287816a028598a015a1b0538321462384e85c40c305186013a05841a401201803800102f05a8b015a0885488e14e0e08078),
      (1983,75,11,12,0x518a109ef8408300de138469d1460404e854116640c80a006000454114e01051854110342d85400e00043d100c00002800006000636118a0d86082a1660985688020ad009006012018425015a1f0538881361404b84e206a40500a00e00002800183200d8060120004061),
      (417,75,12,3,0x5a88215a0185188412e1d081761520c8538a61460604b88a202e40c81402e000403e),
      (2432,76,12,16,0xba0c001800125f03e8640fa0c82d81c0640781900a0320500c80a00e001097410a0a83b81c123306083615a1284e87001a000880903600c27c6036048090060120180380021ed03980a00a000470d15a0705387611a241882a062038461017e250538441460384e866217546289e14e1a045a8156018538081441b02883602403004806314445487614e1485183c13a20883c814e1f051820104d018807084585f8361760b0538080160008080),
      (2464,77,12,16,0x2401804806124b03c8420f20b03c81601a000890c12205002800123340380000c0180180019ee0248000440880b0160220000700e0160000380039e005985015a190558721460505106c0a20d81300003e000098000240300480659bd4310460c40a81882a062070868409c0f013812117240500000e00002800195240d803090b85483e14623044200720c00180010e606982618a0c0608a214e06082e502403004806108240580001402802800187503983c0be0a0406c),
      (2496,78,12,20,0xc8140320280900c01201889910ee1182d838125702b85407201848e00e61182f832123605688414e1c05185613a0388854166118538141461a84e80e219f418807099d8538821461204e8061360c83985000a000c60814e088518101421504e81210a03803800317001b02a06c0780d81803603084e41662105682a1522584e81e20d640480000e00002800189700480600e000421d0ba0181c81e108142a850082050418502a04801800104905a8a415a0f8538540e61400680001402802800382904080c0ae150406106609c205e14e264203e),
      (2528,79,12,17,0x16a1085981811fd053856146038478514e1d05189a1221e00280021de40d80c036018474501200c270614e298518300f61b03784821864538621020780e80000c01801800298105080e00e00045d802401804806116301901403205044e50460700d80c03601803800211b02703c04e048441501200c231614e0e051860107940c805087785f85416a20041280620701880e01600003006006000a028),
      (2263,80,12,8,0x380000c018018001a000598a309db88788c20e3d8808d81de0b8748ba1c60506f8d818e2305985815a290538121461d987291460300580011a700280500600c468603201422ee0c40381881c0620380f80020a205688614e1a82e8060ae0608260),
      (297,80,14,7,0x700001600003800183f8868de20e0107d8601e2380778a21c60586986018e2a8628041822385680614e08180e608208c20a7036048090060120180280020274310460c40a81882a06207080951ca128628961820f05f80614e09851848301f46387818a2f86089817e2e05a844146280c04a),
      (2592,81,14,60,0x1200c29ee0fa1b83e85a0fa0f03e8280ee1c01901e03205003800427b0a58de2723c88a88c21e1488687c20e398808c01d2188718e018e148628281822405a844166221c9bc1320180900601201804800226e0508460b615049ad16a1a85986410a13009800226906384e1820e05980615a1b8899509c0301980604e03001800226143a8120240300480601200089310320500c80a123006381a18a2086084017e1305a87e1661485682414e21908a50e60c802800122106085a166250568461521d853808146218c88117e18053872121140d8180360300700e012000038002a0b053863146224481e02a02427c60ae0cc2280911e584686c1020183d8180de198872407e0a80900c0120180380021bc42f81406e05046e00ae0a81981211b641680f0360240480319b5809006022000068000120180480029b103981e0aa0782882a0a20301b01e06c0180d8180360180500a01200002800599f01f82a06c0480d8120240180480600e000c63400c00002800006000663117e2f85985615a2185487011e0b005800317903e81e0fa0501900a032028853c01602c02805114781980c006000450816a1d8598a015a2085188a213940300000a00001800193245980815a17844a903201424a6024030048061123407803091981b01e06c0180d81803601883f41be1606d83c1a62e86380818a1705f8441662b05188e13e0a84085a50f340c80a00e00043c50360540d80f0120240380720ef84502a08a0a80580000c0180180028df01381508d786e87e1a62c86383618a13060810166190548301461d1035900c0180280000600063340240300480610c945687014e2702f85a00a000831116a0e04284607c0f81280003e0000d01a01c0380680000e00122b418a2206082217e1b85381e209e03c8580f21083c82c0f205882691440184c85a0ea0902883c0a20181b02a06c0780d81803603004800507604d01609a05841c416a090598aa15a16054852206b0638301661d81700003e0000b800286742881205a0780900601201881900ee0fc218e1521985387c1461884788420584190140360480c8140320280900c01c0000580001201803800484240580000c01801800183a06285e16a0e85984815a07053850146138c05c),
      (446,82,14,3,0x3784801e0000500a00c01802800006000c0d00320280480010250310540c40e03101c0820a01882a0620701880e00a0010035),
      (1,82,12,1,89696509952),
      (359,82,14,4,0x2e81206603040ee0f20dc3c8210f202c6077024030048061008822818072048400d),
      (1,82,12,0,0),
      (1817,82,14,25,0x240180480611bf46f8341a63386380c16a21859842022000c6c508a03c26af0320500c80a116e8378060ae0781a8000420000f80002c0000580000c00001800495284883c11a0603d8240ae0f00300600a00001800392c40300000a00001800191986085a16a0e0598a214e178844604203c2427072084240f1662185883015a070538960de0f0330240660900180040fe80c80f03201443df17e2785a8921660d05686c1522685389c30df41882306201c435f00e00003006006000631911a0c03d86610c041081e03205042fe1ca158718bc1b20a8658a818e0206284816a1685986640bd80300000a0000180018b080c80a006000421d1521085386a107b80500a00e00002800186446986c18e1a86081017e2185987415a068c16108a1081882a062070078000140000300000a00001800403885f814166200409e),
      (2656,83,14,47,0x198090a8b84086c0ba0300980000c000018002a6b40500a00e000028001a4f06f81018e0c86282216a1285983a14e018510361322284c8420a20d809006012019890810a0e003800123f45087010a0a8484008a0901c830120605388109ff80380000c0000180019f940d81803601847a001200c278e0160000500000a000674d01200c27461422302d80e11c141980c04e0300300600a0000180029be03e8780fa1403e81e0fa05019028032028c6d50960f02581e0640781900a0320500c80a31af01f82a05a078090060140280480600e0000280039a000d80600e000464118e0986086a17e1305389c218b41c83604e01846290320500c80a117d056830152200458812205002800115001980604e090451506c0180d80c03601804800212b01c8060340000880001a00003000006000c4851662c05687e111c42883607e0a80900c012018844901a0340280510fd85883c15a220408480de1500680000c0000180038fa4190280640500c81403202883510f20843c80b10d38288240a20480900601201882b41660685685210a442881806c0c01b00c0360300d80600a000c2750640280c80a109c01882a0620701880e01600082041421882d80e106c05387e0aa0f040bd0240300480610284628121821805f80415a0c8809c18a1486083815a2b05384e202105988614e2804281c00e000806006c0600d818036018070000140000480000e00002800401640d803080f8228060720a84029),
      (206,84,14,5,0x1822105f82216615856816201406980619a1e0638401821485f88c16a1985686c0e60a100351a62686287c16a0a8568a2200a48c8a421a230838f01f6360788361de030748361be330638c01821385f8aa16a05180140620701880e0240480900601600004806012000e010),
      (1,84,11,0,0),
      (1343,84,14,9,0x20e210788b61d20b8728de1c61986f8841a60c06382218a1905f856512686988018e168628ae1821a8598461521c0310380c40701882a062071440a1661905487c10d042880f0360540d803186dc718ce1a6248628221820f081b200e0000300000600061a20640a0190140360480c8140320280c80002403004806404781881506201c1081b1819c1882a0620704005),
      (1,84,13,1,92916162560),
      (1137,84,14,15,0x17e0705985015a1e04081201600003006006000e4510140280380000a000644904e0480c80a110481b0060360600d80600e00083d916a2c85984010f145a83015a0b84f82411a1502504a04e000128000340680680000c0180180058de44082a0f60f03c86e0f21603c8420f20582e80c08a061036a0ba078270060720301380620ab40c81403202809006012018820503603004800106f4378390867c638181822885f86e166008817915a10854884105240d803082bc090060120184031),
      (2720,85,14,27,0x5a86e15a09049f81a63106383218a0305f84c15a1f839828327b07287a1c62f86f8841b61086985618e2f0628821820785a8841620a949b802403004806125240680000c018018001a0b02881b0a20241f81505a03c0480329f185f87416e2285882a15c0f0568280f61e02b83c00600107a50620381382400c00002800006000a75d0cc0481981211cf0728741be3106987618e278628821821c0598b015a0b106a41140182b85408a0180a80001c0380380000c01801800417e02e81b08a0e445b615a0f03b84405200011000022000a5b10140000380000a000652d1ca1006f89217e0a05a82c214306086c17e1e0447c03601804800111746082217e260568821420a884310cc0f01982a110245d84817609843050e60f002800108845a8061661903980a00a00081f41be340698aa1962086586618e08856892307a00c814032028417c03203c20e600c0180280000600060a001200c202e),
      (2752,86,14,26,0x380000c018018001a8700580b00a01449f606e05002800127241f82a0240300480600e000893517e2385a8261662885683221e842880901200c47460360600d80c01c0000480000e000a73d0640a0190140320500c80a21be4778ba1d2100718bc1be058698d018e1c86283a1820d85f81015a25146ed0360180480011994310380660601882a0620381880004e0000f8000340000680000c00001800597b46287617e1f85980c15a14085d91c62606982818a0106087e17e24005800316506288617e1385a8ae16619884381c60786f86618a1b056880210d40300000a0000180018f140900c0120184395016000050000120180480000e0000280030d345481a022000433c0640280c80a108c009006012018422402403004806107942a81400a00041950840181080601a00003006006000a13400e00003006006000604401200c203e),
      (2784,87,14,20,0xd80c0120004a690320500c80a127943784e0ba0a80580000c018018002a5c0048030a4b84086909d38788ee1d22686981e1661a0870d00c0180280000600066e802403004806116840c80a006000458018e1486283a16a1f859812215a46387618a2405f80216a130508380ee038c5600f61b02e83601a00003000006000a4510320500c80a00e00003000006000a40918e1e059822107341500602a01841b417e1d0598a610a1c03b80e204c41c82701a03401803184780c80a01200040d0162108468600de13801800201544f8360f60182b82a006000804c)] (by decide +kernel)
  have c4:window 122501 168101:=batch_sound
    [(2816,88,14,22,0x17e27c2aa60e60c82f80a129f00b80000c018018001a8905f87616a018598561420708a0106c0901681e0360480900c0120180280032734608440ee070494417c2305a86c1221e02f832225042083200a000485118229c5a88d11a78628b81822d85a80e0c41183102a0620a81881c02200106500be0501882a0620380b80002c0000580001400002800416f40d00002a0000700001a0000380000c00001800396845a86016610845481021503783c08e0001502a02a0000700e00e0000300600600124e4102090378360cc1801980620bd45f82401a00042f01662485089a10ad02f80a0aa0a042b11021b022824109a06983618e1c8608b016616881a01be070698c218e2e06287817e0f0598a2302c05f0281661f04885a0be0a0801d),
      (726,89,14,6,0x17e0885a89610a142880905a03c04803189f8378300ba1200980000c00001800286a43c82c0f2058390180cc0c02e8240ae0f01c8180660c101191c61806389e16a0e85986e202d06c8541660485489c1521a05484e1520d05481a00e0010051),
      (1,89,13,1,97204314112),
      (2121,89,14,12,0x728301c62305f8a41660a0881e0220000300600600067150c60242682307e0540480321bdc4780d094fc2282407204844bd0360300d8060240480700e01a0000500a0120000380000a00123850a20d81681e0240180480620b446383a18a3086087416621882a20360300d80610a480300000a0000180018a180380000c0180180018784608bc16a208419d),
      (2880,90,14,24,0x1b8230360540d8031ac38628bc10a1504a7006201c29d603202801800126d43981e0440880e8000220000500a00a000c9b016a2c427a606e0a01681e0240180480621cc00480309c780380700a01446fe16a0300680011b740500a00e00002800198b06082800e00045ed03203c251e01201802800114505d85616a130443111e0b005800110700d81803601843910240180480610d90628a708bd80380000c0180180018b200380700600c41f618a1405f874107106f8b81a22685f88016a14881250fa03c2d831032014606e),
      (2912,91,14,15,0x1e20a0778d41a62c06382217e2e85d88432ba03b81c00e0004ac11820f85f8ac12a500380000c000018001a6a45f8be17211848b11c61b06f8601a61c80980021f70608ae17e0c046a117e2385b0620b615003800210705b8b40de0f044090320500c80a01c0000680000e000a389036018058000140000480000e00002800309c421018042060426508a06c1c80903203c61ae0e40781c81e102b06381002e0004020),
      (2944,92,14,16,0x17e19c2b4606606c1882306205418807228b8288480a20902881202401806800012018c7581c62506f8aa18a1d00580021b846289a182290461818a30006800116441b01e06c0180d81803601884ac03202801800112a4658b618a1486082000e000843826e3d88d83821e348868d21e23b0728401c62e06983c18a230608a650cc02d84600e00042a918e2dc21fe066024218e00c00002800006000616118a2cc5f873104385486815213854834152068803c),
      (183,93,14,0,0),
      (2793,93,16,39,0x1be33863898128c40300600a000018001a854628081822303b80e00e0008a0d0360540d80f127dc5b86c13e0600580000c000018002a518868922022387783c1ca2b07187c1a6088638b818a2b9090520e2e07d8b01d20787180c1be080638a418a2786080410a0a803800523485c82d1221cc0580b00a01488b71320480900c01201804800222a86080e17e09048a50c40701882a0620701880e221f85c8640e60a0484e0720901981211f785d88a1761a047a603c0480780c11e641180002c0580700e0160000500a00e0000280039db46281a17e1a847252321788a88421e0a88684820e3008082a1f61787782c1d2318718721be3586981c18e0386086a17e0100580081ba40d8180360300c81403202886cd17e1c05d05a11a2283d8600de1802e85a31a744d8320ee0e02a8500460000700e0140280380000a00105c905a0780900c01201802800216482280c066030450e0be0f0028001141862822182260445e0ba09022842110b40a80001c000068000160000380000c0000180039078218000740e80e80018d940d80f03600c4337032014231718e0905f8ae10ae84387810e0782f83c0b4000288300a20181b80006c0601b00c05a0000d8180360300b000024000058000140000480000a002420e0a20902881202403004806207183985a0aa0a041820aa1180700001a0000500000e00002800305180d80601200040e51761785d83c11e1a00680020344878f820e3387d8141ca2006f86218a0f0c07100c01802800006000603d),
      (3008,94,16,42,0x5701213e018378600ae0488b5001a000030000060006ae117e0a80380012ad42882a06c0781b0060360600d80600a000caa81de250748481ca3686f8781a61f86683218a160608a417c0782f81e528700380000c000018001a7c46f89218e0e06289e18214889740320500c80a123205f8490a3186302418a070558a21441e05100c11e0d0318240a20a82880c06c0c01b0180360600d806012001c8710360600d806120803e83c0fa0a01901403205087b508a0cc1981511d382d01e05a07809006014028048060120000280039c904503008a0c0130000420000b0000260000580000c0000180049c84728c21a6260465905a03c0480300e01c02805218585d82c11e1b845690ae08425560f60d8378420840781081e214e0788221de2487180818e1906082c17e1e0c5151be078628221140009006012018449c18e2705f89211130658b41961b8628c218218084011ca0a07186e1be308698d01820c05f82030fe07b8d01e20c87484e1be288638c61821c0c3c50120180280010e805f86802e000435c00e00003000006000630d0f21603c8420f20580380020b542f823089f8869061e23787489c1c63186f86c1a6348608a017e0d102540c61080900c01201804800207e43b8380640500c81400e00081d90fa1043e8230fa03c0c805206388c90a22a398868862021b0788b81de3b8748961ca0607183e1be290698b418e300248000440880880078590728701be0386e89c182130815517212c21160a203c0d81503600c60be18e0a86089e102c0638b81820f05f8a61220788071),
      (3040,95,16,45,0x4f8661220a02b81201e0000500a00c018028000060010bcc0ee0a82a83c0140000380000a000ab6d10203c2b80300e01c0180322d982881e0a20601b02a06c0180d80c036018cb241f63a06f8881a61405489c152208548681520d05481a42ba41880e04e0604ae818a0585f870128441c80600600049d118a2dc29c60840901081e126544085a0ba1080980000c018018002a5a01b0180360600d80600e00089590fa03c2582d08a06c0c80501a0340180332558468690ba0fc490e1822005f8a2122805f8ad0a1780d81803603048300320280580011fe00900c01201847f108a0181980c00e00003006006000a74c0a206c0480311d180c81403202846cc0720300b01601a0000580000c0180180031a605f8b7099980300000a0000180019964208140560000b0160160000500a00a000c5640ea0781b0120360480980002401804806313d03d86608a0f044e51a60206383018a2b05f85e212f02b82409c0602281204e060840d2661c0928ca2363d88c8f622a0a0838ca1e23a0778441c60086981c18a0b05f8a0610203e80a0ee188330480960781981e0640500c81402a0000700000e0000300000600183c511a060450660ae0482282420e90778b01c63006f87c1a62406281e1820701d00004a0000e80048e04718a21a60a062872182250833c18a2cc231e0360600d80610c140d8180360180700e0120000380028ad03c8160de1682b84801e0000500a00c0180280000600101f41de220728b61c63406f8b41a62f86587219600863826406c0778b61d21487183c1be0606b8781a62e0668aa18e1686284417e071416800a01401803103980900c01201840c51820985b01c0b607003800202641881c0620384030),
      (3072,96,16,38,0x908f22363c88683c1f6328788ce1d2388728901be1286281c1820814bc003600c2bb61742b8408060ba0300180022dd01882a0620704b481821c84788212a746083b01a034038071a9d88380a1f6378778c21ca2606f8621ae2f8698bc00a0010a550f218c3c8370f20843c80b0ae09ca9ee0360600d80c0160000480000e000a9490fa1e03e8500fa0783e8140640a00c80a322c40c80a0240300480600e000884d18a11050862120000d80600a00047990140280380000a00067580320500c80a11c847480e1c61986388a1822e086d40360300d806117a42b833096d80d80600e00045981a61905f0a01362302f81e215a42e8480960781c8300640780d01a0320500c80001a000030060060014514192300638761820d05706011a0902b84e313541881506201c0580b00600c84c603601804800112940300000a00001800191446887218a1801a80004c00009800291240c81403202843e81ca1a07180c1be2506384020e303c82c0f2058435021e2088686020e2b08080a1f63307882e1de160718d01a61e8638b418a118608bc60c744883c00a0004311066024229e03600c226e18e160608a4109440300600a00001800185505d81601600040bc0dc0281b80a10050550141361b82f8460aa0508005),
      (3104,97,16,26,0x1681e024048090060160000500a0120180480000a0010b9806c0180d80c0360180380022d406287e10a1184b2d01a0340180312c38488280e60f04a9403603c0d80300e01c02805227583781807204849b52363d08c83821e2b8808a21de088728261c62f862820423006982a18a178480c0240300480611d142281200600046dc0820f01180001c0380500a00e0000280031b500d8180360180500a0120000280029ab0929242362808a8a021a3f88384a1f61d87882c1ca0b86f8a818e301456913405826816114f03e8140640280c80a02200084041422680380010be4808e61ca3406f8a818a2d882cc0fa050190280320280c80020a344505408a0d80580000c00001800289c4638921742884688a0ba06081f00ae11421960e60f02a81e104945487515216c5484115209c80e604201801800101e47d8481de2207282c18a1588038),
      (3136,98,16,22,0x4886e00a0004bfd18e2d86283612ed4330600660184ba51f6200788ac1ca128718641ba2d86988c18e2c0628020860000d00001a0016b790360180280012b940300000a000018001a9b42e84b0a8b88a86821e058808981f6030788561be310698be18a0f907b900e0000300600600067641be1586b8641a60785c8460260000500a00a000e6a82021687b07e1e23307482e1ca0a0718cc1be1e85b88a13e0303d878519403b81c00e00045341021e0378060cc0d819830214300300000a00001800193345485b15210454827152034849e0620a81880e10aa41f82a052000090120240180700e0120180480000e001012811a1383d86c00c00002800006000a0d11722a848850102406e85a1ba030698c418e0a02780005e0001480038210488820be0c80680001400002800282040d80f03600c403e),
      (1406,99,16,7,0x3e8370fa0b43e80503203c84d60620701880e0160000500000a000a4311c62f06f83010ef00c80a0240300480601200083910f20b03c8160e60782f85a203e02881806c0a81b0060360300d806012000c0dc0140280380000a0006080),
      (1,99,14,0,0),
      (1761,99,16,11,0x240300880001600004806012000a6161de2e8638a0117e4698c218e2f05d8b00640781900a0320500c80a01600105c903203c0c8051101c058000140000280018f680900601201843850de138228420720c00a80001c0000380000c0000180040e080900c01201842fe0c41183102a0be1182a8460620a81881c30644638a90841c408420ae0184022),
      (902,100,16,5,0x728381c63706f8881a6030828d00c0000280000600061811ca26869856104f418807081b8330300660c04025),
      (1,100,14,0,0),
      (2297,100,16,17,0x360600d80c0140280480000a000a8951e20f8778541d21b86f85e221d40580b00600c482f1d20a06982411f28728a61be1e0476110a0e03b80e11ba42881503603c0d803193fc0300000a0000180018e681882a06203842a50460500d818036030088000160000500a01200002800409047189c1be0b042211b22a06981610a03803800207f48387c1fa2c0788cc1ca0506981c016000c1b202401804806103643c82c0f205840aa09a0e01b01e06c0180d81803601803800302446f8b41a63004041),
      (3198,101,16,13,0x1e2098748201ca1f06f85c229340d80600a00049a11be3206982a121000900c012018473d0c6108288480a20902881202401804806316a0728aa1c6040452506208c1881506201c0780f01a0340280500600ce33e06c0c01b00c0360300d80620b840c81403202842851a62c421560360600d80c0120000380000a000a1310360480900601201802800204108382a1f63e0788d61d21e0718441be360c0e1),
      (1,101,14,0,0),
      (33,101,16,0,0),
      (1310,102,16,4,0x3783f02e05c01803193782a83c03a0000700e0140280380000a000c26000c01802800006000623800c018028000060006148),
      (1,102,14,0,0),
      (1953,102,16,14,0x4d828122230479111a0f03780c0ba1380180021d38778aa1d220847160ba1502b830117f87883a1de20844cd0aa1180f8000340680680001402802800311240c8140320280900c01c000048060120000380038c880900c01201842b61a6320468841140c02283020a789b85424a2308c84e21e150838ca1f62b0778581d20d87188e1a6129428a11a1f84081802c0000a80001c0000580000e00003000006001227a00c0180280000600062051c6110698a810704878b421a3d07d8061c61408005)] (by decide +kernel)
  have c5:window 168101 260947:=batch_sound
    [(3296,103,16,12,0x8783021a3c87d8e41e21f8778a81c6340cc411ca190718ae1be320648961740482e81232b000c8140060004abd0aa0442a461f6370788c21de118728d61c60506f82a32390698401921f84082a00600087cc00c0180280000600066d02023807d80a1de1a0728581be1d86982430c746f8d3088d86f8341a628841010c40a83100e0620a81880e201d00d81503603c402e),
      (3328,104,16,21,0xdc1401b81e129c40680000c018018001a9901b0120360480900601201889981c60406987c125d48785021a2b87886c1de020748121be150c9241be01069838124303c8210f202c2f8051a2f80300000a000018001a0b41c81804203048211be2a86980e11be4268000340680b01601c038068000160000380039bc00300600a0000180019b503b8460aa1180500000e0000280029ac42d81a01a00045911c60386f8721aa1984f84211a1204508408a0180180041454688d01a20e0443824a1c88d88c2321488a80c21e410808921f6160778d01d22106f81650d742f84600a00041d404e03c21be2021487d83c1da360748981ca0f07182e1a61705b8541622a04f848502304506008a0a84029),
      (3360,105,16,16,0x6f8181a62a84cec0140000380000a0006bbd1ca2c06889812ba0838422020c87285c1be05088bd1e2098778c21d20487282c1c61706f82e31c406f8d61a626046380ae0301c836118d02083c07e0a81681e03e0000900c01c000050000120180380000a00144150640a0190140320500c80a210040c81403202842d50ba0a82b8180720481982420ae40d80600a00042ad0240180480610a001381e00600041d81c63386f8981a63483102a0c40381882a062038090060120180480050580588540ba060409d),
      (3392,106,16,7,0xd80c01200048f500c01802800006000676c1ca2f06f884111002583c0660301900a0540a81080003e0000c80a0320000b01602a0000700e0160000380000c0180180078eb0878a020e3307482c1be1e8826002401804806105500d80c00a0004019),
      (3424,107,16,18,0x728a90b4f8748181ca388718d01be0188d351f62d8778061d2208718c6232f44285400e0004c9921a250808621d2340718d422e4428812024018058000120188b902663f88d8a02020a8778501ca2387185a32cc42883605a0780900c01201889591ba2700680011cb04086f09b98198120620a81881c06203886951ca2a0718961541b82a83c214700d818036018090120160000480028f503c8210f202c4366202020788801de2b8748061c62206f88c30b408a88c20e3c08088e1de048748e81c6080c141064078150060320500a806203e01900a0320284030),
      (3456,108,16,9,0xf20843c80b0e61a42a823232d8048060120004bb90840781081e127403a86c0b60e02883c0a20c01b01806c0300d818036030070000120000380059e947284c1c60806f8d417205086801c61206f82a117f06d84e08e000228000720001700004c0000b8000260000300000600144ed1d22786f85a05c0001280002e000a26901a0000300600600060e8),
      (3488,109,16,16,0xde18001800132e0748db1be2644c862021d07881a1de1e0718861ae2806683c32c300500000e000028001abf46c84d0aaf80c80a02a01848f503601802800121f49e8042724789b82a2660a88c89622a3f88690820e1f07883a1d2048728d41c63386f858026001c86c13e078390060de0a81c80621db06580e1420e04284600e000870d1f60286f870119645b84e15c1682e8060ae15086041c630c25f61c60e06881609e0000b000016000a43d0720a819806106040900c0120184055),
      (3520,110,16,11,0x5081c00e0004cb40f21b83c8580f21083c82c0ba168078000140280300600a00001800524e0188070a4980900c01201848391de140748e21ca1a84f86002200003000006000e80903601803800119700d803091d88c8bc22a278868481e2320748aa1ca328718941be07104350640500c8140260000700000e000a3ed0ee1c00380010684090060120184104),
      (3552,111,16,10,0xd8180360184d2d0e60780280012d509c8e62663c0928c822a4008387a2021787d8bc1de2d8718681be04149441141b02281e122e46f87d0a2580900c012018484102401804806117e06f85017220845e116e1804f81e0de1202e83621390718181be0284431),
      (3584,112,16,10,0x15c0903d8720ba0602b824230c4728ac1c61605c8a01540f02a83c00a000cbb11e2100748ae1ca118718ac22e946e89c01a0004b9000e0000300600600068980640780c8140320000700e00e000a7101ca1887182811c344284600e00043351de2087287610b548c89220e1907d8421e22f8728721c6058c029),
      (3616,113,16,10,0xcc0182b83c0960781c8360660181901e0340680c8140320000680000c0180180063260728af0a3b85f08c0be0c8487906c0480d81202c0580900601a00005800012018e8541de1987483c1ba1a00680021d4004803098980b80000c01801800193a01880e0360480900c01201884d908a048138000340680680000c0180180030680788221c62b84084),
      (3648,114,16,4,0x160000500a00a0006da01e239c26e60ae08410803113788780e2022487d8b21de1a0748201ca138c041),
      (2079,115,16,2,0x18823062054188071a0382b8120060004778),
      (1601,115,18,8,0x21e188868e82021d07d8f41e2378778561761b80580040e840380700600c43370ee0880880010bd87881e1de37842de0320280180010b086686412202842bd0660c00180010718838722021d8778a200a0008029),
      (3712,116,18,22,0x620380c81403202801800234d0468120f60a80580000c018018002b4101c80c0660781881c0620380580000c000018003b2848a8e421e2388687020e3987d8361de1e8cc7821a3c8808c01e21f0668aa02e0000500000a000eba903603c0d8030120240280522cd8808101fa1b87d8220160008a441d234806800126a0788c01d22b85b0681421702d84e01a000c98120e178808301e20e8748ac225142101804206048f90aa05002800120d07788e1d20a847501722803983211be40d80c00a00045f01e2288778be1d21a05d89a217040300600a00001800191308687a2023086c8d216c2a02d80e00e000c3e10fa0f03e8280f60f037824096078190140540600c81402a0480180050e24998f42361188c88a21e1588685020e328808ac1de0b102b50ee1500380010a443981e0be0a04000),
      (470,117,18,2,0xa20481681e02401804806205203985a0be0504008),
      (1,117,16,1,128341778432),
      (3273,117,18,15,0xc0000280000600069b20de1202283c0720900a80001c0000380000c00001800425a8588a21141e03d81e08a04888922663709285c2320f0838e02021587887617219002800420249091622a0808786a20e1507d8681de0d0c8062022607d8c611f047d8d41e20e8470d21a280808fc1f61d07882e215c8a581a27a3109c85a24a3a88d88c22a2e0868422021207887200e001452d0f60c03786611144788b801600042b10cc0c02a8140660c0078000140000300000a00001800405f85882a15c108468060f60783785a0ae108c15d00e0000300600600060cd0120000380000a0006025),
      (1742,118,18,6,0x980000c01801800196c0570901020d82e8120ae078827d03203c223e0360600d806106d01f0000560000f800185e4310460c40381881c06203880ec),
      (1,118,16,1,129422336000),
      (2033,118,18,9,0x10a1880380011cf45d86309a3c0480600a000460a27a4489b8982364508a87421e0408684a20e1b078854416044686011410822842006000831901a0000500000a00062360720d813812103b8058000140280280018284548341520684062),
      (3808,119,18,13,0xfa0b43e80503203c6ed6036048090060120180280022ff02883c0a20c01b01806c0300d81803603006800012000038004aef48c82222a358838f4202050788321de240cb6d2023c0788a81de1506c81c22b202f81e00a00049811fa0a87785e120700500a00e0000280019a107882c1de03046540a20b42880901200c642e2ba398ad8822a2418a58a62660708a84c21a268838a21f6080788ea507440300000a00001800185844f86f0de08440e6),
      (3840,120,18,13,0x1f61707883613be48790d0bab81901e0320504e9c0f61b0330240660900180022f74808941f63907889001a0008bb10640780c81412ad0468660de0304a840f61a40f81f00600c680e0360300380011fc02282103203c47c61e22b42386064050138060320500c80002c0000580000c0000180040d84808241f61c87b84e01a00082b4),
      (3872,121,18,4,0x15209c5480d120789b8a225a4608d8d42324408788021a228c5ed0320500c80a02403004806213240900c0120184025),
      (3904,122,18,12,0x13605002800134144083008a0604ce02023487d858124547b86203a00047bc20e218808de11c208a8c420e0e08081e1ee3a8861820e3187d84e117340900c01201845692724408f8ee21e0a0868fe2021906583814211803800414f45106c1221902d03c0a20d81681e0240300480600a001046d20e2e07d85a10f548a85e20e0584285),
      (3936,123,18,11,0x1200c2f5e0f2058390360ba1201c836236408087c1f61e05d8420160008bd80de0a82e80612ec02683800e0004b5121a1c88386e2021807d814227504284d0be12c496e214188818e010a1880380021e808c8e621e098868c42023f8860526e0a09290621e328868042023407d86c316c4818fc2020206586200e00082b4),
      (3968,124,18,6,0x420480c80a01a00003000006000ae1d0360600d80601a0000480000e000ace506c0900d8120240300480621c848686220e0287d8a602e000862c2a2158a58a02663a890898232430868fa20e3607d836407344885a00a0004125),
      (4000,125,18,14,0x838081f63104f5d03205005800134449b89c232118868ac20e0e88c240f60902e85a12c54868cb0a5389980624a3f091896236110878062021506a8721922d106290360300d80611754b38c62964509e8a82720409b80a24a3288685620e35105702420888689620e1387d8a0211640880000c0180180019010808ae1f63d043901f63a85080e10a0e00380020d500380000c01801800185009b93424a2288d8462320288785421a310c05d),
      (1503,126,18,2,0xa20d81f82a0240300480620db49b88e2664289281222a0a08305),
      (2529,126,20,11,0x1541182a846126b42a83c02c000068000160000500000a000c99e0240300480612608ba8e22de158ad8ba2a2318a58ac26e188998c020e2a107760360300480011ac86c8b60ee15046710ae0c01980c119245487515216c5484115209c84970c41183102a0620a81881c0240180480630ed49988022a2c883854202088837a06c0a81b0060360300d80601c0380480000e000e1bd),
      (4064,127,20,22,0x21a3388481e20e258808941ae2d04886e33e00310380620a81880e0160008eb10a21382881806c0a81b0060360300d8060140280480000a0012ea41040c8208320160000500a00a000ae902962089c86e24a0209091a2324088780c337640c81401c0000680000e00003000006000ccf10be14002800132841881c0620384a190360480c80a02401804806226e05f014136140488320be050899502403004806123a46c838142188480c2061988182e11df05106c0ea1503a8060a20d825000056000128000240300480649aa48d8142321288789e21a3f88388a202140c68c21a0c883828110400300600a0000180018e800c81403202843912663d89289e2364488c85e21e2408390030d10768661b62884681e1141382283c006000c2800bc1781a80005e000621801200c2136),
      (846,128,20,3,0x4c8841320783a84e06c0480d8120240180680001201902b41da1e06f0541b61986a81216e1084f84811a01837854404f4878ee21a2d0838562021388105)] (by decide +kernel)
  have c6:window 260947 357605:=batch_sound
    [(1,128,18,0,0),
      (3249,128,20,13,0xc40701882a0620700d00002e0000900c024000068000120180480052b485b0820b60d049f50660480b01601a0000580000c0180180031fb49e87e2723e89b10e24a0688781c2023d84d82800a00107cd15210454827152034398550aa014a7370320500180011bc40480309b1c2081e03e000070000140000380000a000c65602a04801800115042880905a03c04803190fc1982108e5c6a8bd08a9c6a81511a00c408270ae03c80af),
      (4128,129,20,17,0x8f81c2323388a85821a2a06c83816c1c02d84600e0010e511cc1406b8780e614002800237348d8e421e2104cbc26c0509985c24e2d08681e13605002800332848680e2061506c82a00e0008c441ae0503705a06e0500280022e107c88a13e2103300c0660308a8d2721d89b84c2661988c8a822a3e88388e326249b87224a2e08a87a21e3188685c2063b8c7580640280c80a11c902e83000600046e50de15001800119f08d84620e08843710640a0190140360300d8060320500c80a0260000900001200123550a2120288240a20481681e0240300480630a840d818036030098000240480880001c0380680001200003800485508d90c2323008a88621e0888689220e050c119),
      (4160,130,20,22,0x2964409e8e026e0c89991e2320d88a81a21e188838be43b540900c0120184ded02403004806133340300600a000018001ada0b09162ba090ad8ea2723d09990a2363508c82e20e2a10b3900e000030060060006b2013200c2881b01200c6ade22a128878e012894878e21421f849440920001100002200068a52720c89b8f824a1508c8fa22a0708780a320f0838c811e0b047f10b611803800116a00300600a00001800196307b8821a2058170000520000d00002e0000b00001a00005800495748c80a22a0c88689402600083502720f89b9242660489290a2324108a85a30d048a91021e2b0838d01ba22081ac24a198908e22322a88a90821a1a083892306208c86e22a2c00880001c00003800285e42882d0a20241680f01200c80be06c0c01b0180360600d80602400006800012000e049),
      (1518,131,20,7,0x4784201600044f822a248878cc20e2407c8d21741c83904e0ba1201c82440d403300c06603042151421503b82a1068468816016000415c0ae0842281b104b88c8e822a1f0868a620e1308075),
      (1,131,18,0,0),
      (2673,131,20,13,0x8689e20e3c049aa07e0a81b0240440000d8120360000900c0220000700001201803800524283c8210f202c378690720cc88bf032014048031205c8784620e0d06c89a1961500700e0160000380039b14868f30220440680d198bc3c8160240180480601200085e92ba2f8ad8f82a2080a58d427a1b09b12c2664189884624a2c84d80a515f88688e20e11044e50360300280010e14838ea02200043320ee0701580002c0580700e0160000380030ca41b80a0620701880e00a0008281),
      (4224,132,20,15,0x2ba130ad8f02960e09283422a10886908341f0968542323208784821a0288e0c22a2688784a12e9405000012000028001ae24228300660780980000c018018002a9e00d8180360180480000e000028002a5b4b09062ba450a580e27a1789c8ea26e0c89984024a0c08a80621e1b147b80240180480611ae0a58922722c09b9182362008a82421e3d0c67d1fa210758821cc2f8398280160000500a00a000e6202723309b8e62361f88c82222a3d08685c317848d82422a2f043891720dc22f62323a08687610230090060120184064),
      (4256,133,20,14,0x1d62585f0b40be02802800241240c8140320284dc407e05404803131784685a0f60783303c0660a88b410c40a83100e06e0781882a062038188000340680680001402802800528102881e06c0a81b0060360300d8060240480700e0160000480000e00149e808a0d80180012740908d622a2288788621a0b0885d0160000500a00a00067ac0f60902280611e04928c621e3382905207a0001480029ac0a587027a3489b88224a3108c81a22a2a88786021a43106500620a81880e02600003006006000a4a800c00002800006000633d),
      (4288,134,20,7,0x240180480613e00db85c346450c886e2de450ae8162b64c0a585c26e4108d82a2323294d110160000300000600069652564809585024a2a88d8da2324608a85e325202e80c0ae078228060660c0870d26e4089581a232348878ca21a2c006800311700480600a00040bc),
      (518,135,20,2,0x360540d803104d89e87e2724b8998442323408a81a21e378c080),
      (1,135,18,1,660077657607913472),
      (3801,135,20,9,0x11a1983302a0660a801800232d48c81422a3f04ab21b20704281c0ee0a803800228345084600e00048692323d88788a117180c81403202845061721680280010d880300600a00001800187841882a0620701880e02403004806012000c0d6),
      (2823,136,20,7,0x8c8eb0ac18929202363b88c8c822a0506b832136078c9dd27a0989091e11e801b03006c0600d8180360180500001200002800397d42881b05a03c0480318a788a89002200041e80120000380000a00061bd),
      (1529,136,21,5,0x1021ec3781b1175c9c89e26e080928542363880700001600003800391180480600a00044121020303903c0ba0a81c83620d480d80f03600c404f),
      (3270,137,21,14,0x360300d80613254929010a9b85889c11a1b03d82402a0000700e00e0000300600600109ec2421c88c8e022a2387587819a190550500aa14002800425142282400600048d50260000300000600067fd1aa1f85d00c16e1c85709c0e41b02e80c0ae0481c80641d243980a00a000460c03601803800115a4ad88e2920a89c8302361c8848922a2e86884c1760880880020f546d87816e210468180f609083ad0ea09c04803105783a8690ea0cc2881b01200c80ce),
      (1,137,20,1,150915522560),
      (1113,137,21,4,0x2b6450a582026e2d0908082321508a8e630de84885a0e61b8068000140280280028c745084600e000418500e0000300000600060d6),
      (4416,138,21,14,0x102198078000140000300000a00001800344448c8361d60786684600a000905806201c2bc62fe018bd84a2e6498b78602963289b8c62661e0968c424a0408a82252ad41080c00600049702a22a8a58342720289b87423612806800324800280500600c47660f202c2a82d11c583e8140640a00c80a0320000b00001c0000580000e00106710360600d80601c0000480000e000a6012362a08a88c02403004806212642880c06c0781b0060360600d806012000c46c0c41183100e0620701880e20ef06688c1540502a81400a00081fd),
      (4448,139,21,18,0xd81503603c0881101602c0480900a014d156152208548681521385481a13e1203900c0ba1081c80c444749e8902564a0958fa24a11090a90ee0e00380013494ae8b226e038929002362a88c1d0320280580012f008c91619a0285c8b400a0008afd06c0a81b01e0360600d80c02404805800012000ea6008a0a819824122000c81403202847d802200006800016000671c26e4809991a2363d08c8f6215a48c81801a00044ac1d61904881e108900900601201841cc00c0180280000600061c002401804806103409b89a266408908fc2320708014),
      (4480,140,21,9,0x9b8462661e04fa827a3c89c88226e1a8998a024a1809084c2362e08c83a43474ae87a2961189990c2361b88b252322107e8dc129700c81400600047c12662888c8ae11ec00500000e00002800199140680000c0180180018bc00c80501200c42c6),
      (4023,141,21,11,0x23631c2c8590220446d462123e86b83c1540c82a83222e404f8180f60d8330060660180e80000c018018003a6e01b0240360480900c01201889492c2300a889027a0889c88e26e2809992e31c649b80e23c4208d85a11e05886650fa17c3e8370fa0b40c80f01200ca65e00c00002800006000648d1520d05481a10ad05b0680b613841f103201421ae),
      (489,141,22,2,0xba06c0680d00600c61b706c0a81b01e0360600d80c0140280480000a000e18d),
      (4544,142,22,12,0x6685a17211851240f20dc3c821142f81900a0540180c80a02a018904801602c0380712e58938961ae2084a5807e0540c80f03201404803227583e8500fa0783e8140ee0a81900a0320280980001c038038004a1e04282602600046050fa0b43e80503203c645e2ba448a880427a1909c89e26e4109989030c800480308a18998d224246041e5),
      (4576,143,22,8,0xa88342960a8a486227a4388f85400e000ce580120000380000a0006d012de280ae9402b6218a88f62961889c82826e490998b242f709b87026643849fc0c40701882a0620701880e02403004806324444f83c11a1f8408420de19888092ba210ad8362a20489c85026e0a80580030e04b381c2c2038a58ae27a3a09c83626e130c204),
      (4608,144,22,16,0x5f0780be11851c90ae1200180013d303902a0720a84eb006e0000d00002c000068000160000500000a000ee810de1802e81201a00003000006000ae4d2a22709289013614928f61a20b04c7127a0c8998b223e3f06583822fe4510361321982883602401808800012018c94c02403004806121f40300600a0000180019f605080e10a0e03b82a0640a0190140320500c80a00e00107b524a0a09091e10e600480308958928202421f040b901c0000680000e000607d),
      (4640,145,22,9,0xde1741c8150660b46c462c2318ae8522964089e8ba2720b89b87e330a4ae9122b6400a584224a2788ad90cc1681980c02e00003006006000a97c0140000380000a00067c10740e81180003a0000700e0140280380000a000e7580360600d80c116009290a2342b85b83011a1b0390660720301580000c01801800486705481a02e00040c5),
      (4672,146,22,14,0x998ac24a0e051790ba1681980c13d103d8360e41801c8120060008e0900e000030000060006dcd00c000028000060006d9d0ba0481981e128942280f06208c188071a6780380000c0180180019f40cc87a31a4a8bf8a42f6040ba8722ce368a89042721a09990024a351478c26e2989989011bb4390660ba1501c80c0420000b0160160000300600600105c01360a04884610ec4b78222b64c8a5884272408833c01200c215e),
      (4704,147,22,8,0x2b6450a88b82961709e9162722108f80e214230658c410a1f80380054934bd8f62a2310a58ee27a1e09c83626e418d1cc0740001a80003a0006f7d0140280380000a0006bfc27a4c89990011d24648a51620cc465e0de0482b85411954ba8642de2b8b48082ce1c0a585e26e470c26c),
      (4736,148,22,10,0x376620db8f635e448d29663463d8bf8ee2f6550b49322ce060ae8382a23689c904648b05884813e078468300060008dd519a0784883212f90558601560484c8660440000f80002403009000022000048060120014b412f25b0b785a2ce048ae8e42a22b8a582e27a2489b8b2428042882d0a2024048031a0380c80501200c46ee02401804806119308b86622e1500900601201885742ce348ae8622b6230a98d827c1f89e8242724489b8ca246108858061da1804f87e05e00003006006001e250),
      (4768,149,22,7,0x272068998d0145609b8b2266180368000740e80e8002c410a58782720806b88219a2080b800014000028003c4045b8901620304087e0de078902827a1409c8c426e1989982a1960e003800336000500a012000028001aff0b09602ba328a88682663b887e0)] (by decide +kernel)
  have c7:window 357605 454277:=batch_sound
    [(4800,150,22,11,0x620541880700a0140180324a38090060120184f9427233899892133d4b08082b62e0a88b626e1208ae826e0809981e128709c92b266404499e032014268626e27899914113d0ae89e2b6408a483827a4a09c8ba26e048998ca1961c00700e01a00003800592e0858901da0485b87e15c0784688a0ae078c46c032014229e),
      (4832,151,22,6,0x2b83000600050ed1520d04887807c0001180003e000070000140000380000a00130e500c0000280000600069791021f82284211c009b80426642046ec0140000380000a0006569),
      (4864,152,22,7,0x9e8862721609984602e000908c01201802800140d00300000a000018001bcd49c8f603a0004f241021802b83613b24a193227a3789c80202200085c401c0000680000e0006249),
      (3423,153,22,4,0xae12019812128e4c882031a148b78c42c20f8a88902965289e9042723489b8ee2661b948810a20d81f82a0240180480621840270300820781381e01e0000500000c0000280000600102c5),
      (1473,153,24,7,0x8484617c1905c8140be168857e0420480180010ef82d81c00e00043a10620a81881c10ae81881c0620380900601201882890a206c04803108bccc8bc2fe4a0bd85e2ea090b09602b6110a48ee26e138999121b215141fd),
      (4928,154,24,29,0x2281200600051d12b62e0a5944141f01b81e00a00050342b6250a58bc2723b07b84e23fd43d86608a0300680000c018018002bd30908ee2423309088824219890844242088cf412b6520a88d627a2109b88223674a89322922689e8282724a89b80c23e2d8850ee10a0710cf80120000380000a0006c880620701880e0240300480623124ad94327e4a49b8f31b0381881500a014018031aed8b789c2d2400ad9022964a89c80c26e4b8ca4c02401804806126e03d8660ae060498835e2d8cc8723224e8c68b230a120ae8802b63f8a583c27a3a89c84651b809b8502562e07b84c02600085a527a4789b926114f00d803094986b8140e61b8444009c1201380610d84768ea1920484505409c0002283605e000138000340000680000c0000180058964648360f6168110220420000b0160220000580000c01801800488b00d80600a00041fc10a1c00e80002c0580700e01600003800305f00900601201841481b226842846104a09b933083983c82c0f2058378300ba0602702a04e090c0a0),
      (4960,155,24,21,0x228150cbf8b38902c2408ae91e2b6258a89182964589c8d22122d005800014028028005c7409e88226e4704fed2720906e81a13e64b48302ce230ae8e62b6118958341ee1a0cd5011a03c4084b0ba09c6bf62ce310b08602960209e89e26e0488181c1962a00380042f10b79042ce1d8b088a2b6078a88202964a89e93a2723989b9120260014a711722082f84611ef0a182226e02047290ba14426ce2b62d8aa82c2a20989c82026e1185d884318540900c012018446d34a1f8d180c3345a0cc936322028c58fa2f63c8b383a2ba448ad9062a20c09e88a19a0c80280070fb49c8441fa228429105a0780900601201802800209b0408060f612039060072048812509c0781882a0620701381e02e00003006006000e08002403004806101f4f384839e658e681c392658e084036e430d7824322438c280a2fe2c8ba9642de0a8b39462b6420a58022721a2003000c018028000060006014),
      (4992,156,24,22,0xd2926332018c88f031a2b8ba8fc2d2478b08a42b64f8a590227a39153400f202c39805147181881506201c517e01a0000500000a0006fb91aa0d85b8781622404f86600c01802800006000ef281421c0398140140000380000a000aec927a4d42cce0660180180012fb00480600a0004a782964942a162fe0b8b386029e4d89e8e624e0c87300a0e602802800426c0ad9462a24d89c93825a1f80b80001c038038003a330911041d63705f0b41220782f80a00a000c78503603002800116305d866022000448506e0b40d80f03600c647e07e0a81b0120360480900601201803800311b0a590427a0d8440406600c238e2721888d0ea216408648ae16e0d84683000e0000300600600122c80f618001800105809e91627240040bc),
      (1311,157,24,4,0x3203c0c80510f98a881427a4f043c51b22d85b0380b60e00380020a040d80f03600c402e),
      (3713,157,25,26,0x580000c018018001b8d43985a00a0004d312c4360a083c26a2a06d8cc1aa1685888a333b8a88722962a04cad2960789e90a130d43e85a0fa0f03e82806c0481901e0360480c814032000090060120194bdd06e0c81681e0240300480622d583080009a0001a80002c0580700e016000038003a9b40380000c000018001a998911041d61b84d81412207809800014000028003a8583c82c0f2058390600be0502e8240ae0a81c81201e0000500000c0000280000600189b21360dc298f2a2078a5924122c4d887e332420ba8ec2de278b38262b64789e83402600108152961a09e8d409e0001e800052000a7b20a200c0d81503603c66df2ce1c8ad8042ae328a88e6296008a49482920c09e81441a781081e006000465e2d2260b484c2d2098b08122a24609e8fa315a4228330957cba8162ba348a585a2841189e8da142118c52d00c018028000060006511332470c28562ea140ad8e62a21f0a58fa30f14318420a20d80900c0220000680001600004806389e8378150831ca49142921609e90c1dc1983b866022000c005),
      (5056,158,25,15,0x1980600600052d100a01401803141d89e906262410818701721b80500a00e000028003ba801b012036048090060120188dd00320280180013710a88e225a498818c41dc1f83b87000e000cda40ae0601982a135600280500600c4b4e00c018028000060006b30192018468781021200a80001c0000380000c00001800426b4b087c2ba420ad8442a6450a882828e198a08f627a1089a8c02042d07c8781021380680000c000018007a534850a82063106c83810a18884891e60fc7980919608c2881b07e05404803308d8ba95c2de418ae8e02b6138a992c2a2190918242162a0810fc1020181a80000c0000180068464a490e2923209e8e62061288048),
      (5088,159,25,16,0x1f21687b0721b61b03d87200e00003006006000f30c06600019032064078110220420000e8000320500c80002c0580880001600003006006001b2a02aa1607e86e14844ae8722a218051a82fe588b789c2d2228b39362a2318a587a34010ae8be2a21384cd117c1405c8b40e61682f850232841880e04e0780e800026000078000140280300600a000018004af501b0060360300d8060120008ba40e60282a81e12870d289e31a358bf9662c2338ae8e02b6498c740172028488640a41481b8000520000b0160160000500a00a00126981320482883c0a20181b02a06c0780d81803603004800418a009006012018449c2fe200b08fa2b6438a593e210d03b8620a20f02880606c0601b00c03e0000d8180360300900001c0000480000e0018169),
      (5120,160,25,21,0xba8b42ba470a895029613892f52fe460ba9442ce378b08d42a24c806800348141881c06203809800022000068002c5a4858301f20a86d8781aa0900300600a000018003c4206588c15e230578461421f8428380640a0190140320500c80a00e001506d2a2270a78501d62087301e1720503981e03a0000500a00a0012e9c2de0c8b480c2ce480ae8762a2128a58f433a640380000c018018001b7c0228120840c0108120060008da52a24c005800132841501202a0484c6400e000030060060006aa8322230c689a2f6520ba9202b6178a58ac323c0d88ec31a370c28a42f60f8ba8102a2008c81836e560d789c3321b0c881231a290bd8aa2ea4a0b38042a2220068005175410806006000442124204422de05a0780d8120240180480620820558720240180480601200081c025a2148183f10458ae9322b605840d4),
      (5152,161,25,21,0x2c2528ae83c2a2010a58b824eb4a880829e1189b1182441e04d81e1221e0d3a109a1180e8000340000700001a0000380034af4228240640500c81402a0000700000e00003000006001124d1921684f8120f61203780c0840001d8000420000b00001600003000006001718d2ea308b78422ce4b0b08ac2a2210a5922344a01b01e06c0180d8180360180500a012000028003c1f00480600a0004cf82b6550a586a12af0848e110a0fc2f81900e01c028052a7d83c80b0a718d282e3224d0c29122f6038b38a62c2488c96c03203c0c80511ab82e81200600046a12a21d0a59321ee2d8688c602c00006800016000e68d0840481081201a00003006006000a5e41720c802800116440880000c01801800194300c805091584d8780be140058000140280280028b40a885a2962304291),
      (5184,162,25,21,0xd299a332250b38b02ba218a486200e000d39d2a2400a584814a009f8161fa2c050b82440285c8781360504880a0220000500a00a000efbc1922405d02411a138390300ba0901c83033ed40500000e000028001b194668a0172118550461221402a84600a000cb480ba03022842124d0cc8e6322228c682e2f6208b48ba2ba0087b89c01a00108840520001080003e0000f00002c000078000160000500000c00002800006001684136e618d899034a090b08762ba488ad8b0320c0c691230a1e8bf8962ec370ba8ca2c2240ae924176269070d01a0000300000600066552b6430a99502a2418979201ec3787684e1bc0a86a8720f60603782a519009f86e01600045600140000380000a0006431362428d788c34a240c88b22fe450ba8dc2ba110ad86c0ca0001300002600164012a2404223605a0780d8120340000900c0220000700001a000050000120180380000a00161750be0f002800105844c8180a20d809006012018804c),
      (5216,163,25,14,0x188070c6d83182101200c51862960c09b0fa2121684d83c0160000500a00a000f09413e2104501e0ba0a82281e237900900c0120184dd5292038969261340a82682a231a0658701740d8570360ba0d82b83602a0000700e00e000030060060014b502ba3e8a88182963886e866224203d85d0a3f89081101200c45b60720a801800113900900601201841b42ea370b78ce2c2498a88c0204f4fb9963e6270ef82839e0c8e69963920c8db9a43620b0cc98c2ea430b783e2ce478b09502b6560a89262961720038),
      (5248,164,25,17,0x30a548bd80a2c21a8ad9202a2140a593a34f503d81b0ce382583c08a0301900a0320280c80000c018018003cb20c685c2fe240b78462ce368b08302b64c8a881a29618911853fa4f0fb8d23e6020f39a23a6090e7824392318e093c376408d8808322150bf8222ea148b78ba2c2550ae9362b6410a8950944c4ad9330bfd84280e00e0004d5c2f6078ba9582ce580b092a2a2500918661da1c86d8d21742102e83602e00003000006001aba50420300c81402600003000006000aa492ba350a58a811734c694e30a018ba8722de540b38402b64380980001c00003800494f4770d20ee070452826a348768d81aa258588a215c0c02b83004a0000300000600123c5292038a10c42060e05087e0220000700000e000e3992d2440b08842a2198a585e20b040380000c01801800188602284200600040ec),
      (5280,165,25,25,0xba1201981e152241b0120620701880e03604809006012018d3541961f803800144909388c19a14005800014028028002c3d0db91435e148d28c4332060c28e42fe418bd8222ce268ad94c2a22d150100420780c80a13f70c6900316208c28402f6338b783a2da5a0b394c2c6190ae862262140758b400a0018fb92b64d0a89282963c00980023b300d8180360304e7117217c2abe0640781900a0320500c80a22990478790a7f84680c0e40482b80607204889f42961a428962043c07c81e1da2e86f0d8174150408120de0182e85441c546e866022000470113418826838117f0190140320500880001c00003800295a40900601201843dc2da050b39582ba470ad8502961a09387824443866814122050410460820f00280060e600680000c0180180018d00bd9502ea470b387c2c2448832c0320500c80a10c442700604e01841d80640780d01a0320500c80001a000a104),
      (5312,166,25,17,0xc81403202853100160000300000600072cd02e05c0380713ed84285400e0004ee41bc1386a8d211a0483784e02200003006006000edf02de2e0b480a2ce590a886e23284978ea234378810661bc1c85883611a0f0408660de1b10c642620285c8141041402083222fe40380000c000018001aa640c80a00e00049651722a82f81e11ff43c8420f20b03c8160de1382e83008a0600380000c01801800495101880e00a000441003a0740981310e180300000a00001800188d4b38242c2280ad8602a249881e80220000700e00e0006020),
      (5344,167,25,12,0x1962a050862153345b8600e40c02e8300720c0924d2d2310a19101ee3a806800225d40900c01201845d531a168c29222fe038b995e2de1f0b09242ba0d0968381b226803800516804d87812219045852b6080aa8422a21989f8b01b22d86583801c0000580000e001241100c0180280000600064041ec330768ea1aa1b0588ae11a168408300f60a801800406440900601201841281ec2287682a1bc0486d8b40f61b03781230230ad91f286154407e),
      (5376,168,25,20,0xbf80a2ea360b484a2ce3c8b08dc2ba4f0ad8fa2a20a114c01622b84f8360de1200180024ae08483c1ee0d0688b017c190370000be1682080006e0000d00002c000068000160000500000a001d1390e41b01c806143240300600a000018001bfd01901e0640280d8120320500c80a024018058000120190fb80240180480613dc07e8e70aa98ab8302a23984a252d24e0b38ee2c2028ae8182b6408688c632804ba8722ce4b8b080e2ba210ad80625634030800034000068004a7a40680000c0000180019d14a88ea01a00047040120180280011a50b786c2c246844250f60302e80c10f94b79202ce498b08ca2a21f08359242154908111ae2445c8410e6014a1ee28e2d0a086c26a318979021aa3005b82a1141682283040760ae84e2b64f0aa8542aa0a05d888022000c089)] (by decide +kernel)
  have c8:window 454277 556517:=batch_sound
    [(5408,169,25,16,0x2d2220b095015384b79422ba0d853700e20001f03e03e000720800e0000300000600071dd1ea2bc7a8691361543980f0620541880734058e08f436e4a0d292031a5b0c28c02ea490b38122c2460ae88a2b60294ff52ea544b394f2b638c6e062c2500ae87a2b60305d8aa234d01b01e06c0180d8180360180b016024048068000160000500a012000028005a8c0d78363465e0c88c631a450bf8e42ea198ae8a22b60e108ed0820a01681e0240300480621b64d885c34a390d192c2ea260b08382ba480c6b92ce308b08682ba278ad85e20d700280500600c41de31a178bf8802f60a8ba9682ce378ae80630734450540e4060228360720608145),
      (3198,170,25,4,0x918182043a86f0c61aa078408180de060cc501220502f85a11914068000120000380019610090060120184320),
      (1,170,22,1,197107916800),
      (2241,170,25,3,0x660540c80f118dc0300600a0000180018f042d82a0640a0190140320500c80a00e000c362),
      (5472,171,25,7,0x6886e01600052d128613009800149403c8420f20b03786c0ae12091f52b61f42e4e2fe0f0bd8522ea0c0b78022ce070ae80e33734390360720d842ec01a000058000140280380000c01802800006000e154),
      (5504,172,25,14,0xb01601e000058000140280300600a000018003ca80c88582fe460bd8d22c256090a02c2470a18cc140c4090060120184e382f6520ba8e4137644d85004a0000d01a01a0000500a00a000cc7400c000028000060006bc52ce500b18462921f8758dc0140000380000a000eafd30a030ba8cc2de138b38182c22a0ad83232b70dd8f436e2d8d88283320d8c686030a290bf9482de330b49402ce1214a910240180480612140850381421504283800e0008515362118d28c4346598cc88630a330bf84c2de0e0ad84240914488460be0284008),
      (5536,173,25,15,0x228300660601882a06207092803d6458f39dc39e478e0908376100d792031a2b0c28342ea5d0b392e2c2148ae918645002b80f0c2984081e0f61e00380000c018018002bb90288480a20902881207e0a80900c012018cdfd2d2290ae8702b6028aa8841a216005800330242b81e0660604a8802403004806128c41681e0360480b80002c0000900c01c000058000140000480600e000028005a0545c8a01220f0466c1021f83785a08a0d81302603a0000980000c01801800419404f8781020602b80c006000831d1420380380010b70b38a22ba0484228392130dd94c36e1c8d893035e6b8c68662f6340ba89c0d60001100002200161dd),
      (5568,174,25,9,0xb48662ba3b051cc2ea080ae8a4134d00300000a0000180019f242e81208a04846a001a0000580000e000634d0fa0f03e8280fa028190140320500580030b24b094f2ba394424e2ce2d8ae8e210770bf84c2ce2a0ae8ac25e258918302340306483c15c1204680c0ae1214109),
      (5600,175,25,10,0x322378c291c2de130b387825354cc8b43221c0bd89a2ea088b78f62ce568d18d31a348c29202fe0f8ba8442dc558b38dc2c2508768e41aa2a05b81811419822824644501881c00a00050a90ae10822818136f4958341ba27036800034000068002b014cb8843225a8c28062f6578ba8742c24383880002c000058004a7a4378120ae06048410ba0781c81810e44bd8022de4c0b081425622880bc),
      (5632,176,25,6,0x6b8a000a00055180620a81880e02c05806800016000b2540640780c814135701901e0640280c8140320288b0411a0542566032014210e),
      (4047,177,25,2,0x700e016000038001b980730aa1542083983c0aa0a08968),
      (1617,177,27,4,0x2ce380a980c26a3608d02a216378768b41b60486a8ae16e1804682a51894ba9362de058b68fa2ce0c8550a00aa028c506322400c291a2ea3f0b996c2de1d803800313346888401600040c2),
      (5696,178,27,16,0xa20d81681e024030088000140000480600a000f50d0260000500a00a000750816e198408780f61e0018002535005800014028028001d060090060120184fac0160000500000a0006f9507e0a80900601201803800238808d0722162a07c8061ec138468720f6138cd182f6410ba84e2d2568b38ae22b645d05415c2404f86c0f61202e8540ae078c8352de260b380611ae40900601201846882de188b38d610ad01c806006000418d2fe0f0b78fe102c0a49262840a8770b61b23485082a0ee0e0c020),
      (750,179,27,1,0x1362082e80603c0000b80001e0000500000c000028000060012071),
      (1,179,25,0,0),
      (4977,179,27,12,0x114108390360de030228420720d801800343e4ba89a2de588b385e1ba0d08d9d1741085b8601620483901e0ba1081c81e32f44c28ae2ea240b71622d2228b390a1f21386482a16e0303905a072061493d39a0d0d789034a418cc984322008c29102fe358ba9622de208b3874524681b0060360300d80601c0380500a0120000380000a00107a51140d8408720ae1502283621e640680d00600c466703601803800115b83d8300de1080b80000c00001800294386881601600042212f6464b794317602c60d7),
      (1622,180,27,3,0xd80f03600c45b61ec1b0648481622b8468361021983d86c315343a85a0b60382883c0a2018230460820a01f80006e0001b02a06c078168000460000d8180360300b0160240480700e0160000500a0120000380000a002c2f8),
      (1,180,25,1,200313937920),
      (4137,180,27,12,0x6c8150bfbcc28d22fe518ba84203e0008e062f6498b789a12c481882306201c495f0620701880e0360600d80602600009000012000e92e06201c264f43a3990883c412378fe99e3e66f0f583c3ce168db99a362518d788234a468d18183322b0c29762fe010ba87281658ba92e2de46044fa2d217ca79092122e40380700a014a37736e5f0d88b035e060c683e30a3a0ba95430c080580001400002800182d8ba8aa2d20504041),
      (5792,181,27,11,0x5c8aa05e000130000260000500000a000d5d11520684f87e11a0603d80c0de0602e85a355c005800014000028001d2947586913612c514e1ae1e0668820160000500a00a000aed8346398cc8f631a400bd904229607c8ba1ec3786a8721921805d07e11a1083d8180ba0f1097c2f60a0ba8e4120b43c84d0f20dc3c8210f202c22839072084c7060de1981c82a117140c80a0160004299),
      (5046,182,27,11,0x9b0501d63204d85000a00092e10640280c80a02600003006006000b16035e3a8cc9743223b0bd95a2de3d87e8840ac1581d8000560001302602c05809800016001ac5430a5e0bd8f62ea1680880022bb0b481301200c49ce3761c8d89543462c8cc8063220b0c68262fe4f0bd864421c0318300a20d809006012018883010a1c003800117c40d8120240300480600a00085210360480c8140320000b80002403008800012018e30503201420c6),
      (1,182,25,1,200332812288),
      (777,182,28,2,0x300600a0000180018a54e989a39a5d8e082a36e570d88ec35e0c8d18ae3323d8c29222f6230bc9462f2310ba8822de0d9c18e),
      (5856,183,28,21,0xc81403202856d93925a0db8fa35e458d182a30a450ba910355d0450421021802284200600094382de5407b89c15090c693c30a2b0bf9562f6448ba8bc1ba2a8d3d90cc0c01983014dd47c83016e0905880c13e0783901e072078d2040ae0542e2609c0781381e01600003006006000aa600320500c80a12770d08723223f0c28642fe580b78422820189f0901f23006f0181b60c06a8a213e24037818006001c8950240180480611fc00d80601200045dd0820780280011460b992d14224c44ee31a088c28702ea570b790621250bd9062c61909b01e24e118848aa136078c3ec3464e8cc89031a0b0bf8c02ea2e0b783a30f44210120420480680000c0180180028df09788a246360848a01aa1685b82413e0d80300000a0000180048c04f58283ce1f0ef82239e618e48a0376318d886035e4c0bf8642ea2f941a0),
      (5888,184,28,18,0x31a0d0bd9342ea298a78d22622308485a1041b82081445840c895c2f61002905208e000148000440880b016022000058004d7802e8180ae0480380000c000018002d6446483616e24039054072078953111e0843496284150968fc23e0706580e14215003800348440380000c018018001b5202b8390b3b80380700600c4a7e04206001800128906b8141720783986e00a00089d12ea328b981c2920a88f89a0220000700e00e000e9200ea1c83a82a0b60a8288480a20902881207e0a80900c01201803800521c4ba84825a3f05b00e0b6038877c11a168450180ae13822818219b4c29662fe1b0458d0120000380000a00064810120000380000a00060d0),
      (1422,185,28,3,0xba95001a00041b00de09c218e01a0000500a00a0006078),
      (1,185,25,0,0),
      (4497,185,28,12,0x2060704280e14448488500ba1382b82401e0000500000c000028000060010e261962d80380013044bf86e2ec4d0aa89a27e0585d842016000cafa03202804800126c82701204e04849791360c802800121c80580000c01801800195640900c01201843a60e603c228706207013806109c46b86e0e60c84011),
      (5952,186,28,20,0x3b87000e00056cd32c5b0c88f22fe0f0a49341960a803800354a4048030d098510360a20d80900601201892f400c0180280000600072e80b61182083c0140280380000a000b07c0240300900002200004806012000b0753325d0c28982f60e8ba85c241c02f85000a0004f7d0640280c80a12e40bd8b22ea0f0a103823e2d8850541420e04285400e0010afd346340c884031a558bf9142ea0080900c0120180480042884bd8e22ea04849d11720dc48805121982b8120720a80300000a000018002a044bd9042f2178bc8242ea4901f0000760000f80039c042703004e07844991b22d83b82a10c741d03a04e0000e8000340680680000c01801800383a0bd8062ea1e04071)] (by decide +kernel)
  have c9:window 556517 662803:=batch_sound
    [(5984,187,28,11,0x6b80f172244398230aa0b492e630a418bf864144604f89010209037848006000905434a430c69062fe5989688c214348428380b20001f03e0740e80f80003a0000700e00e001ade800e000030060060006c7c0260000500a00a0006c3823c37047842127740900601201848800be0782d03c0a20d81681e024030068000140000480600a00126252fe30c257e1b61985b80c0540000b80002a0000700000e000030000060012361),
      (6016,188,28,15,0x580000c018018001dc90c28322fe4d83d07a0860001e8002d760d28ec346510cc89a322418c68a230e320c381e30a46915152f2468bc86c153c4bd8730cc98bf8122f61705221322138c28fa2fe5d0bd840247d0408300ae0480980000c018018002c0a0f98763d6540f38043be3d8dd98c36e2b0d88e035e148d2822346678cb17a31a3e8c28f0196071cf2436c390d897635e168d29023463a0cc85230a010bd8d428e108768ba1b63483906c07201801800730740d80c012000485d2123c0668821540a02a828214c45707211a090378360ae0f085240e61901780002c000058000140000280031014108060060004029),
      (6048,189,28,14,0x1880700a014018031d6381881506201c5406162168330180ba0301981824c542881207e0a809006012018927027e4d07e858148205587b1561a42881b01200c8f463225e8c68ce2fe3f8bd92c22cf06e88201a00048fc0ba0e428b63820a8dd95836a670da82c34a3a8d185c332390c88a030a030bf80e51ae4c28aa2fe0c8447939e1e8e6838392460e0998376078d89a634a4d0bf9042f62c00e80050ef00880001400002800187644c81e0a20d80900c0120188109),
      (6080,190,28,10,0x3a0000300000600077b929e1b8988dc2444104881e0220000500000a000f60d3321d87e8f215774d287e332010c882230a3709511362388d78c4332308c898e31a048c287e34784c28c42fe21051240ea138288480a20902881202401804806337303e80a0640500c81402403004806012000cae112220839832122c4ef8923a6658e689c382610dd94a3620c8d786834a5b8c88f831a3c9446d),
      (6112,191,28,6,0x3603c37de35e108d2964346160c687224be4310380620a81880e05e00090dd0ba0601c82a01600003006006000a458346220cc96a31a280bf84a20e40d1854322280a78e624e4104106e082050c1a4),
      (4191,192,28,4,0xd789a34a318d18423224e889dd0de1382e836118a0e485a3824d8dd96c362568d783834a588cc8a430a20104b531a58c20e6),
      (1953,192,30,4,0x1420544f83911a0242281521b1c0580000c00001800197f83c8160e60502e82a08a1080300000a0000180038b980480600a000426e),
      (5222,193,30,21,0x6886e0fa1b83e85a0fa0a03e80a0640500c81401600113551440d8328000a20d82880009200009006012018f0d80fa1403e8460fa0783e8140640280c80a02c05806800016001301c1021983781e0cc108228240660900180033be0c680830a5b04d311cc2d05c8b41361903983223224908cc2422a89088824219890844242088cbc9244410848641ae3204881e0160000500000a000eb9936e2a8d896a35e6a0cc8d2228f48f8f50a8580500000e000028001a4140d81202e0000900c01201887e10fa0a03e80a0640780c8140260000901202401804806012001252c30e2a8a1844113400280500600c43a63462f8c2946109501901e0640280c81403202880e019a3201180001c0000500000e00002800303442701204e04840340ba12c20160e6014200e),
      (1,193,28,1,943912249662914560),
      (953,193,30,3,0x2703c04e048436a0aa14002800107340900c0120184022),
      (6208,194,30,28,0x2f25b09588215eb00580b00600c56d60160000300600600076940320500c80a159d00900601201854b43fa618fb9c43e64c8ef9923a63e0d78fc332068c698c30a41008800552200900c012018542d0240180480614ee00d80f0c6b80500a00e000028001c5305b8ae1622104683c01e0000500a00c0180280000600110703325742f1e3be360e980439a6c0e4950382280dd93e35e128d28283463a0cc8b053ba01380f0b8d81882a0620700b00001a000058002b714db9a330a24c4cc623e0386c87012ee00d8120240180480600a0008b483625a0d784034a280cc8a8322608c69882c64b0989042120a05500a0aa0280280062cd008800014028028001abe0c686a01a0004ab900c0000280000600068694967911d876466819118684221d90591c3fa7a0fb87e3e63d8e78d6382468dd91e36e5d0d89a435e3c0d288a346180cc8c8918601501802a04845e102401804806113d06786019e0a80900601201884ac3262f0c890231a0f8bc83a20ff0390540720784119),
      (1238,195,30,2,0x5b81e11a1980880000c0180180028ee0d78ca34a058c888831a398819d),
      (1,195,28,0,0),
      (5001,195,30,17,0x316168b695e24e140668b40dc1901b80a34c5806800016000048001cb042881b01200c52af4120e8fb8843e60f8ea96c3a6288e481c36e5a8d891235e190d58a834a0f0c895823e0e00380074304228330bc7c06800014028028001bac44081e0ae1081100002a0000880001c0000380000c000018004a7585b8301621e02703604e06089a915c240378600ba0182b81e22488b989a23e07048f603603c28d70720900b00001a0000580000c0000180031c1911a0e412438fe9a63d64c8ef8883a60b0d299e33248905d51cc2806b85a19a05039846215f8cc93231a270448231a368aa83e10818c892331a33c4077),
      (4358,196,30,9,0x3221e8c6982136a4858121ec3487681e16e0603d82409c018138060060010bd413e048450420f60f0378480ba0182284200e00003006006001299431a1c0a78be2122a8668c801a0000500a00a000e758332630c98b63223e8c69042f2340958b6313046a8c01922885d04813e2282e84802a0000700000e0000300000600143193a6108e780439a660dd81835e3b8cc964322158c6920408b40480600a000420803a0000300600600060ac),
      (1,196,28,1,970995430838779904),
      (1913,196,30,5,0xcb8d632e1488f0b611e1a087613222b0c697c11718e994e382700dd96836e070da98636a288d88e0346368cc83e31a52144820240180480610c044084b0ba0fc410f),
      (6304,197,30,18,0xc981e23e3806c89a16c0e02d83800e000d8511a20585d85816030dd85035e420d29363225d8962c06c0a81b01e0360600d80c0140280480000a000f52031a44432c60f61982b818141902881e06c0c01b00c0640a0190140360300d8060320500c80a0120014e450540a81180003c0780a80001e0000700e0140280380000c018028000060016da00220440280512e382580f06609c0c80f1a9d80c8140320284a440ba15001800127506680a00a00047650360600d8060120000380000a000a5d50de0481c82a10b545087e00e0004294346268c683e10294588300f61803784802a0000700000e000030000060010041),
      (6336,198,30,17,0x3603004800161606b87d12203c57f61720284100a0820280280025d80d78da332348cb98832e570c88481fa170d691346218c887a153b5049243fa0d8fb8ec3d6038f39ce376530db8ee362068d794631a5284e80004c098098006d30007000016000038001d2c4c89010c478288240a20480900c01201890c9376288d880a3320e0c886c240f43701e06e0784f2c25a0a88f8702062305088c226248f9182061f87709a0ee150892006c0300d8180360300480021bc43905a07206046883623c8d7920113401680f01200c432e),
      (6368,199,30,11,0x3705a06e05058a434a0e8c887c15f90e78fe39a498e49c0382580d898a34a110cc92232257916a92040a8758141b62586b88211a1c84082a00c0180280000600135e836e478d89603462f8c896e246f42081e0740001280003a0000500000a000ca491961f85080e0220000700000e000a96505a03c0480312578758a01cc280668321361b83984600a000c3b90240180480610c71209204767391c82445a6a10e9144220a1058824126f8f99763d60d8ef8323a62a8e68fa36e101c104),
      (6400,200,30,18,0x2da0289109619a2305f0821222302f83c362703d83c0de1b057bd362388d78a434a5d0c897c25d90e09b236e400d793a32209093080360180280014a60e79b439a648e48ec376040db972362308cc86a3225b110381aa15c4687b02e05c0180323e781681e0240300480600a0008f4134a2b0cc90613384e08e036e1e8d881635e3f8d292e3462c8cbe81441b0318420a20d80900c0160000480632dd40500000e000028001adb4dd96236e360d9126346170cc936322100a102a1b22305082a00e0014a0802403004806127a4db9583620f8d78a832242088a0392458e08323765a0db8043642a0d7806346560ce81c332198c89521b22a00380061764dd81836e278d797432250882101da2945b8571021bc6206),
      (6432,201,30,14,0x39e3c8e493236e010d88a434a5a8cc96235804e49843765f0db810362088d2968256340d5c52623ac9387d156180480000e000028001d4102b82a0660001102202200003006006000d2f400e00003000006000722539e060e49b636e228d7938244908106c1f22586d8121aa1205b89613e0f04684e1021b110c939e180e68d235e3e8d2834346178cc83232e1609f93443884fb8823e6348f588c39e460e6998392128e18b03824a0dd9b434a0e94d7c16e2d00a80001c0380380000c0180180032230b894a2e2288b885402401804806012000c760032014229e3fa598fb84c3e6180f38dc39e438e4888362030d781234a200cc91208e0001700002e001a0c5),
      (6464,202,30,12,0x3e61d0e4810382548dd87636e560d8988346520cc88c450f0468421141082e85a08a108910836e250d88263460c0cc96832e220cb83e342a40d8180360180480000e000028002b964cb93c32e2a048c026c348668a01361900280021c40d8882346438cc93030e22886a4136064254e346398b185029e1689892224e2f86b8aa31394db9a43624e8d58d220615082f93325987b898101f49f9341762684038),
      (6496,203,30,13,0x1d62805c81e0d41a81b80006a0000b0160160000500a00a00135e41921385881e15c0603d83c0ae06001800355943303c0660a853d9332590a694a29a1c8a686c02401804806348b06b8961361684883c00a00090f81440f0510300fa1903e8320a20f02883006c0601b00c0640a0190140360600d80c0320500c80a73134798121d4270678ae19e1985106c0ea13828836024030068000120194c05346448cc882130000f01e026000078000140280300600a0000180039eb0d191c3324d8bc83a23c2c04786e016000c68d0ec1d82380007600066240320280180011640d78de3465804399),
      (206,204,30,2,0x51072144018288300a20181b02a06c0780d818036031008800c00002800006000600d)] (by decide +kernel)
  have c10:window 662803 887365:=batch_sound
    [(1,204,29,1,1038560426778705920),
      (6321,204,30,12,0x688b00160005832362120d299033a150cc8c832c2a0bc8342e6038658a801c0000680000e00174c63ce568e98ce39e340e49a6362538d79ae346320cc9121fa0b005800550482b8540660a851c534a330d189a33e230b692c2c63206b8780dc1b82180006e0000b0160160000500a00a001b05534a658d1998332488959041ee1a006800340340580000c000018001b4185106c0a20d80900c0120188c6a0ea138090060120180480022be46d86616e0a85880c11a2280300000a000018003a4585b8901621084f8420ba0482701804e060c86e27c4089a86c1ec1087683c13e0f03d84201a0000300600600127ed),
      (6560,205,30,9,0x1200c39960aa0501b80002c0580580001402802800364a03983c02c000088000160000500000a000d7393ce650ef89c3a6610e7810382420db976362538d199043eb4e498c382348dd84c34a470d184a1ee20838800034000068004b9740900c01201847210660300180011a74068000120000380018cc49f8dc016000431d),
      (6592,206,30,11,0x3d80f0de14455860e4138378540720900180025300d189d0d238658620ee0a850653ee308f989a3d65c8f39543c2680ef8c43a6558e4826362278d797634a188d180212e0000d00001a001edb90240180480612e40e0812376620d896235e030d183a32e3782c800094000128004a9c41901e03205049ec08a0900a80001c0380380000c01801800326907680c15c0904f8480ae0901980004c000110000260000880000c0000180058a941882306201c410e),
      (6624,207,30,8,0x7c86c1aa2402703604e0609888036018068000160000500a01200002800361f03d8120ba060500904e03c2d660ac00021800056000110000220000700000e000ed49362508d786a346190cb8dc2aa3189f91e332541880704203c44660140280480000a0006364),
      (6656,208,30,6,0x5887215c168408780e41982b8540720301280000c018018004e250758690ddf8f59cc3ce138e983e39e100e48b8346408d57d34a544304635e500d196612330588660e40c01c8300060008871),
      (6688,209,30,9,0x392560d2830165d02881806c0c01b00c0360300d806024000068000140000480000a00154993823f8dd8da34a4f0aa93623ed06c87e1960384c3000e01c0180312e58c49862a60f0a38602821c8810961741084086c0ba1090b541ae280668b406e0001100002c000088000160000500000a00127a11d61186b8c819a0504d86e20e940900c0120184155),
      (6720,210,30,6,0xe982a39e200dd8a236e180d793234a5c8d6792041b07c8481da0906d8541aa0a84086c03e0000300000600133f901200c2e5611a0243d857120f86b82819a0f00880001402802800289b00d8060320500c80a00e00080cd),
      (6752,211,30,6,0x2d21c8b484c2d20980b80024f94d78d633a4608f8c416c0702d81c00e000d00100c000028000060006edd1721b84d8320140280380000a000a9b0362018d789811f70e098237656841d9),
      (6784,212,30,6,0x1bc1b06d89013e090450480de1b02284234c04dd92e36249852e40ba03001800141002a80a06e0000b0000160000500000a000c8cd0360600d80c0320500c80a203a41381e0060004014),
      (6816,213,30,10,0x43a2090480e3f25c8f98683d6740e985a37a528b91402da3485c832562e4b48be2d21c8b484c2d2098960401200c34fe00c0180280000600073b436e0b0d79a214c344687e0f60d82e8060420000b01601600003006006001106002e0000500a00a0007058382038db9b413d700300000a0000180018c04f38443be3a8e686636e508d791803e000c200),
      (6848,214,30,8,0x9688c2063b85abd02403004806164840700e01a000038001e1700480600a00050b13e6528ef8b63a6530e78343622c0d780832de01c827093d8db99833e258b68c82c63e89885a24e460c4f435e3c421d6),
      (6880,215,30,4,0x4f8810ba09c57361040a02082815ba4e78fa3822e0d894a35e530929006201c2846),
      (6912,216,30,4,0x3822d0a18be13fa4b48be2d2260b484c2d209885390360180280011180db894362198419d),
      (6944,217,30,3,0x7683c1aa240648421622704503008a0c0d7e9242110908221d62f85f05a1221682f85a32d20db81a286428407d),
      (6976,218,30,6,0x5800014000028001d2a47707e0ee1c052a8446571058b44126b0fe9263ce1f0ef978382228dd93a443b12884a4828d1198ca4465f90e8b6416020fe9583ee350f99463d6640e496c01600187a40240180480611190e68fa392468dd84a36e688cb8581fa210c408),
      (7008,219,30,5,0x240300480614a145b84211a0300300600a000018002b3104f8181020a83d8600ae10888980de1682e85a116844f89c11a2102b812006000804c),
      (7040,220,30,4,0x392560c984e0340000880001a000b9c14464310e8304227a905952412718fb8203be3d0e99c439e6a8e48b0565840300600a000018001cf605481a0460000700e0140280380000a000cf8c),
      (7072,221,30,4,0x6882c01600058211020b43d87515c786685000a0004ec40160000500000a0006ab9),
      (7104,222,30,2,0x6a87e16e2a0588540f60180580000c018018003e3a0818621420e040dd),
      (7136,223,30,0,0),
      (7168,224,30,1,0xc018028000060006404),
      (7200,225,30,0,0),
      (7232,226,30,0,0),
      (7264,227,30,3,0x392618ce8ee2e61c08189a268a0e49b50e3d9199ce45a29111990412148fe96c3ee390f59c63be261008d),
      (7296,228,30,6,0x900c012018582539a698c58960a4148208000520000d01a01a0000500a00a001379c3d62c0f383c14280190280320280b000022000058002bf44fb9c83d6388ef8c23a6628e78c439a2d8c8813be708e682c08e0001f03e0740e80f80003a0000d01a01a001268c),
      (7328,229,30,0,0),
      (7360,230,30,1,0xf390e3b20b0e79be32e3188bac),
      (7392,231,30,1,362662919063753356),
      (7424,232,30,2,0x29000086000148001cf640c81400e000528c),
      (7456,233,30,1,0xf389a3be250aa8b00160008939),
      (7488,234,30,0,0),
      (7520,235,30,1,1096930147901134661)] (by decide +kernel)
  have c11:window 887365 1136037:=batch_sound
    [(7552,236,30,0,0),
      (7584,237,30,0,0),
      (7616,238,30,0,0),
      (7648,239,30,0,0),
      (7680,240,30,1,0x3ca0c89886405e0000500a00a000b784),
      (7712,241,30,0,0),
      (7744,242,30,1,916579417061869341),
      (7776,243,30,0,0),
      (7808,244,30,0,0),
      (7840,245,30,1,0x10e888416288fb8243e6790896c),
      (7872,246,30,1,0x6d87e1aa0303304e0660609bdc),
      (7904,247,30,0,0),
      (7936,248,30,0,0),
      (7968,249,30,0,0),
      (8000,250,30,0,0),
      (8032,251,30,0,0),
      (8064,252,30,0,0),
      (8096,253,30,0,0),
      (8128,254,30,0,0),
      (8160,255,30,0,0),
      (8192,256,30,0,0),
      (8192,257,30,1,488825386511648985),
      (32,257,30,0,0),
      (8192,258,30,0,0),
      (64,258,30,0,0),
      (8192,259,30,0,0),
      (96,259,30,0,0),
      (8192,260,30,0,0),
      (128,260,30,0,0),
      (8192,261,30,0,0),
      (160,261,30,0,0),
      (8192,262,30,0,0),
      (192,262,30,0,0),
      (8192,263,30,0,0),
      (224,263,30,0,0),
      (8192,264,30,0,0),
      (256,264,30,0,0),
      (8192,265,30,0,0),
      (288,265,30,0,0),
      (8192,266,30,0,0)] (by decide +kernel)
  have c12:window 1136037 1295045:=batch_sound
    [(320,266,30,0,0),
      (8192,267,30,0,0),
      (352,267,30,0,0),
      (8192,268,30,0,0),
      (384,268,30,0,0),
      (8192,269,30,0,0),
      (416,269,30,0,0),
      (8192,270,30,0,0),
      (448,270,30,0,0),
      (8192,271,30,0,0),
      (480,271,30,0,0),
      (8192,272,30,0,0),
      (512,272,30,0,0),
      (8192,273,30,0,0),
      (544,273,30,0,0),
      (8192,274,30,0,0),
      (576,274,30,0,0),
      (8192,275,30,0,0),
      (608,275,30,0,0),
      (8192,276,30,0,0),
      (640,276,30,0,0),
      (8192,277,30,0,0),
      (672,277,30,0,0),
      (8192,278,30,0,0),
      (704,278,30,0,0),
      (8192,279,30,0,0),
      (736,279,30,0,0),
      (8192,280,30,0,0),
      (768,280,30,0,0),
      (8192,281,30,0,0),
      (800,281,30,0,0),
      (8192,282,30,0,0),
      (832,282,30,0,0),
      (8192,283,30,0,0),
      (864,283,30,0,0),
      (8192,284,30,0,0),
      (896,284,30,0,0)] (by decide +kernel)
  have c13:window 1295045 1454437:=batch_sound
    [(8192,285,30,0,0),
      (928,285,30,0,0),
      (8192,286,30,0,0),
      (960,286,30,0,0),
      (8192,287,30,0,0),
      (992,287,30,0,0),
      (8192,288,30,0,0),
      (1024,288,30,0,0),
      (8192,289,30,0,0),
      (1056,289,30,0,0),
      (8192,290,30,0,0),
      (1088,290,30,0,0),
      (8192,291,30,0,0),
      (1120,291,30,0,0),
      (8192,292,30,0,0),
      (1152,292,30,0,0),
      (8192,293,30,0,0),
      (1184,293,30,0,0),
      (8192,294,30,0,0),
      (1216,294,30,0,0),
      (8192,295,30,0,0),
      (1248,295,30,0,0),
      (8192,296,30,0,0),
      (1280,296,30,0,0),
      (8192,297,30,0,0),
      (1312,297,30,0,0),
      (8192,298,30,0,0),
      (1344,298,30,0,0),
      (8192,299,30,0,0),
      (1376,299,30,0,0),
      (8192,300,30,0,0),
      (1408,300,30,0,0),
      (8192,301,30,0,0),
      (1440,301,30,0,0)] (by decide +kernel)
  have c14:window 1454437 1621093:=batch_sound
    [(8192,302,30,0,0),
      (1472,302,30,0,0),
      (8192,303,30,0,0),
      (1504,303,30,0,0),
      (8192,304,30,0,0),
      (1536,304,30,0,0),
      (8192,305,30,0,0),
      (1568,305,30,0,0),
      (8192,306,30,0,0),
      (1600,306,30,0,0),
      (8192,307,30,0,0),
      (1632,307,30,0,0),
      (8192,308,30,0,0),
      (1664,308,30,0,0),
      (8192,309,30,0,0),
      (1696,309,30,0,0),
      (8192,310,30,0,0),
      (1728,310,30,0,0),
      (8192,311,30,0,0),
      (1760,311,30,0,0),
      (8192,312,30,0,0),
      (1792,312,30,0,0),
      (8192,313,30,0,0),
      (1824,313,30,0,0),
      (8192,314,30,0,0),
      (1856,314,30,0,0),
      (8192,315,30,0,0),
      (1888,315,30,0,0),
      (8192,316,30,0,0),
      (1920,316,30,0,0),
      (8192,317,30,0,0),
      (1952,317,30,0,0),
      (8192,318,30,0,0)] (by decide +kernel)
  have c15:window 1621093 1870853:=batch_sound
    [(1984,318,30,0,0),
      (8192,319,30,0,0),
      (2016,319,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0)] (by decide +kernel)
  have c16:window 1870853 2132997:=batch_sound
    [(8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0)] (by decide +kernel)
  have c17:window 2132997 2395141:=batch_sound
    [(8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0)] (by decide +kernel)
  have c18:window 2395141 2657285:=batch_sound
    [(8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0)] (by decide +kernel)
  have c19:window 2657285 2919429:=batch_sound
    [(8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0)] (by decide +kernel)
  have c20:window 2919429 3181573:=batch_sound
    [(8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0)] (by decide +kernel)
  have c21:window 3181573 3443717:=batch_sound
    [(8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0)] (by decide +kernel)
  have c22:window 3443717 3705861:=batch_sound
    [(8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0)] (by decide +kernel)
  have c23:window 3705861 3968005:=batch_sound
    [(8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0)] (by decide +kernel)
  have c24:window 3968005 4194305:=batch_sound
    [(8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (5116,320,30,0,0)] (by decide +kernel)
  exact (join_window (join_window (join_window (join_window c0 (join_window c1 c2)) (join_window c3 (join_window c4 c5))) (join_window (join_window c6 (join_window c7 c8)) (join_window c9 (join_window c10 c11)))) (join_window (join_window (join_window c12 (join_window c13 c14)) (join_window c15 (join_window c16 c17))) (join_window (join_window c18 (join_window c19 c20)) (join_window (join_window c21 c22) (join_window c23 c24)))))
theorem low_4M {n m:ℕ} (hn1:1 ≤ n) (hn30:n ≤ 30)
    (hgt:OMA.S_oeis_a095811.vals.getD (n-1) 0 < m) (hle:m ≤ 4194304)
    (h4:¬ 4∣m) (h7:m % 8 ≠ 7)
    (hcard:(forms (if m % 8=3 then m else 4*m)).ncard ≤
       (if m % 8=3 then 2 else 4)*n) :
    (n,m)∈exceptions_list:=by
  have hh:∀ i:Fin 30,427 ≤ vals.getD i.val 0:=by decide
  have hl:427 ≤ vals.getD (n-1) 0:=hh ⟨n-1,by omega⟩
  exact batches n m hn1 hn30 hgt (by omega) (by omega) h4 h7 hcard
end CensusTheory
namespace A095811HighSieve
private def bitsRow (a:ℕ):ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let r:=bitsRow a i
    if i.gcd a == 1 then
      r ||| (1 <<< (8*((a-i*i%a)%a)))
    else r
private def repeatRow:ℕ → ℕ → ℕ → ℕ
  | 0,_,x => x
  | n+1,k,x =>
    if 131773 ≤ k then x else
    repeatRow n (k*2) (x ||| (x <<< (8*k)))
private def alignedAux (a x:ℕ):ℕ:=repeatRow 18 a x
private def sp7 (c:ℕ):ℕ:=(c*0x40810204081)&&&0x1010101010101
private def spread:ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,x => sp7 (x%128) ||| (spread n (x/128) <<< 56)
private def packed:List (ℕ × ℕ):=[(3,0x4),(5,0x12),(7,0x68),(11,0x5c4),(13,0x161a),(17,0x1a316),(19,0x4f50c),(23,0x7acca0),(29,0x13d122f2),(31,0x6de2b848),(37,0x165e211e9a),(41,0x1b382b50736),(43,0x4a77c5c11ac),(47,0x7bcae4d8ac20),(53,0x12dd703303aed2),(59,0x5d49de7c1846d44),(61,0x1713e6940a59f23a),(67,0x4a63d7e45d81439ac),(71,0x7ee9b8d68e94e26880),(73,0x1eb22c742790b8d135e),(79,0x6cf4bf618aae7902d0c8),(83,0x5978c57f4ec8d015ce164),(89,0x1b3c3b902a6b59502770f36),(97,0x1eb628b476067981b8b451b5e),(101,0x1391b7f0d30552a832c3fb6272),(103,0x69c7f16eea4269bda889701c68),(107,0x587e91567de9ccc6841957681e4),(109,0x1752639f4e85b003685cbe7192ba),(113,0x1a75e89ae2121f33e1211d645eb96),(127,0x68d5f663be69680e8fe96982399054e8),(131,0x5d5d8c587b5ecd3fc034c8521e5ce4544),(137,0x1a74fc92abc21827733b90610f5524fcb96),(139,0x4f5488cf3e6f5b41f507d2509830ceed50c),(149,0x13d036bbd749d181671239a062e4baf75b02f2),(151,0x6cf0fe45afbd61328caaceb379420a5d80f0c8),(157,0x161fb414d76af63826461899071bd5baca0b7e1a),(163,0x4a6386e07bd357eec5245db5c88153421f89e39ac),(167,0x7bdab6ddca29e2e7e09c4dc6f818b86bac4492a420),(173,0x1299e1f15fb456f22411973a620913da8b7ea3e1e652),(179,0x5c4fda550937d8dcfa3cf5c50c3a0c4e4136f55a40dc4),(181,0x1717e2151bcfb266b4947840878a4b59937cf62a11fa3a),(191,0x7eede9f2a996fa18dc97c628eb9c16c4e7a0966ab0684880),(193,0x1ef2a976620cb8e4f52417837b07a092bc9c74c119ba553de),(197,0x12d864fb1b7c55c7f082152b33352a1043f8ea8fb637c986d2),(199,0x6de6a96dd8977ce7e281c27a2ba1bc7eb818c116e4496a9848),(211,0x4e569cc22c1f5fb2e74bf9059d5465f602d18b20507cbbcc6958c),(223,0x69c3f04fef5165abecea72422c6699cbbdb1a8c82a5975080df03c68),(227,0x5978957e6899c453c77f6d685f8ec8e05e949011c35dc66e98156e164),(229,0x1716f61c130fb57ba2c6bd04d66240919ac82f58d177ab7c320e1bda3a),(233,0x1a71ec5bf3809e6ae86a11160bb5b336b741a221585d59e4073f68de396),(239,0x7ef9ead7e88cf32eb990d5b4be0e48ed8f82d254f6628b30cee814a86080),(241,0x1fba6a35a231798f24257c4cba0e12fd21c174c8fa9093c67a3116b15977e),(251,0x5d4dcf591b44d829fc71dede0d6af77c110a94f848471c06be4dd27650c4d44),(257,0x1a3579d9ee0a9a1fa6b052324e205bbe31f76811c931283597e16541de6e7ab16),(263,0x7adce3f1fd1afa06aeb252cdbbcd0468cce9df4c224cb5b28a9fa0a7407038c4a0),(269,0x1395a3708b9757f9bc90f253365005f1c528e3e8029b3293c24f67faba7443b16a72),(271,0x6df2ea49bdcc65c79ea7f5e03922a16ec2bc897abb63f8501a861c59cc426da8b048),(277,0x165b25d78a707254edce57fe028a333c0d212c0f3314501ffa9cedca9383947ae9369a),(281,0x1b78ba137e65193ceba0f1880b096ad7a23b7117ad5a4340463c175cf26299fb21747b6),(283,0x4b7581cc2ae85a5fa366567fdd63cc4163e58397dcc39440195993a05a5e8abcc7e512c),(293,0x1298f1b857e491ff37511e6cf2a50416835373b2b05a082953cd9e22bb3fe249fa8763c652),(307,0x4b71d0e80dea462bef0d5366dfd6f3614704ee588df1d7930940499354f082b9da84fe8f4712c),(311,0x7fefacfa99a5ee89d2d3d872a8fcc4c7a35cb20fb2c53a1cdcc0eab1e434b46e885a66a0ca0800),(313,0x1eb72cbd36c23a9828e6d5603e761f502216e4e79c9da1102be1b9f01aad9c5065710db2f4d3b5e),(317,0x12dc607a4bee159f7c915d5ae770b0160469b3a3317365881a0343b9d6aea24fbe6a1df497818ed2),(331,0x4e42dee3491646a09f2dfdd38bc762ff3815a65c555c59a57e300b91c2e34404b06fa9d976d3884bd8c),(337,0x1ef3a93e235c7ae0602cdb84ea66f514b41137868b7b4587b220b4a2bd995c876cd0181d78eb11f2573de),(347,0x587e80577bbacc94917075671a5e7dcb7ce994afc1ccc7c0ad668c12c4185a71951f176d6cca22115fe81e4),(349,0x1712f6dd431934322f97b5e7c22bc69f8844f65582340b106a9bc8847e58f510f9eb7a7d130b2630aedbd23a),(353,0x1a347dd1aeded80b32b29ea79e0152386c6228374bf631bf4bb05118d8712a01e795e53533406dedd62ef8b16),(359,0x7ef9ebd2eccff308acf1e4babe1b10d59da4bf42ac648ed9cabd02da4654f72782a2d870caef300cc8b4286080),(367,0x69c7a16bcc437ddfb0e0755b2ef2e6eacb40ed006a67269b19a9ff48fd2ca898b08b2551f8f204413dcc297a1c68),(373,0x165b3197c3f0b6446ad416fdc34f6f7e0898263aa71855212a8639571906441fbdbcb0efda0ad5889b43f0fa63369a),(379,0x4e429fe26d4452a6920ddb9fcdf233c768f7af090d7478555e1d14f6f0a10e91c33b04c06244fb69ab5dd49b806bd8c),(383,0x7bcaf5ddaa32f3e3ddd84b0caf0ae94ae6f3b6c064df00e4d8ff04d9fc923098ad68af0acf2de4443830b3aa4450ac20),(389,0x13d53632861b92ccff1bf1c5f68879795113e09142b56f641209bdab50a241f222a7a7845be8e3f63fccd27618531b2af2),(397,0x161ea45ddf2e70303516dd4f16bec2fad633a64824772c02e619d00d3b890499731ad7d0df5a3caeda2b03039d3eee895e1a),(401,0x1b7caa9326775c7861b1bcb98ec1fa11a00a394a6a937f4a07b7814bfb25594a714016217e0dc674f6361878ebb9932554fb6),(409,0x1fba7a74aa31bd8223653d1e2bcb0435257ce4986ed80ea0732fd33815c06dd8649cfa92b0834f51e2f29b1106f63154b97977e),(419,0x5d4d8f5c3f55c81be451c9984a7bbc7453deddac4a6d687f9f37c130601e949adca448435d1c221ade66c75d827ec5503c50e4d44),(421,0x1756731e5683b44a660dfb81977f38db0e4ead3405d0eba5e252001291e975c2e80b2d5c9c36c73fba6077ec19948b705a9e339aba),(431,0x7ef9bbd6cacee77ca498e1b9f82e3bf48930d785bc56db82ae8548ed5e8abe2495c25e14f36ed0238be06278e6dac1188cac94226080),(433,0x1eb738bc3f523f842aacd8206ebb459463367696da503404e3e62e79d19f1c80b0296da5b9b318a68b75d8106cd55087f12bf0f473b5e),(439,0x6df6ba6c9a8c7da5c7ccd0b53ba7cc77e47fe0a0a351ca230bdad82be4a42f3bac753afaf801d811cc1a2352f4cc1c5a41cea6c9a29048),(443,0x586ec2521fe3d9b6b91542e1097d74d2347cfdd8dfe247a9ae78c54cd5ce18a6a1db804e440c1d3b4d1416f78bd576292643807b5bc89e4),(449,0x1b7caad226739d7564a1b87b1f88ec99f093200a3a50eb285feb4307b7830b5fe8535c29714013243e64dc47e37876149abae739912d54fb6),(457,0x1ef2bd372a887cf876365240aa87ae50eda16cf58d34c013673700ee37b1dc03b39b200cb2c6bcda16dc29d785540929b1b87cf84553b2f53de),(461,0x1390b7f8925511ada69b3377f2f5dc318a1de0d387d6030156cd4370752b83b0acdaa0301af872c1ee14630eebd3fbb336596d622a9247fb4272),(463,0x68c1e447f931617efec74a5369077af8bfa9a46b71cc364e2886542a6e89abd59eeb8d93cc7129da6a02e0a11f6935ad1c80817973601dd87ce8),(467,0x596cc75a0bd1dd33af3058f9480ce5f16254f5ffdc6f506ccb2bee0f56c950f882b2cc9f509c40050d5b97058cfed60e5f30a3344742fa51cc964),(479,0x7ffbafdad8aee38da7d4c8e8f95e90e6997ab320f5c5ad84ee8336bcc340fd3cc2933e88de4a5c50fb32a16698f68560e8ecd41a4e388ae4a40a2000),(487,0x68c1b447db60752ef7ce7c506b3319e9eb7fa0ac6bf066556c8a0b0e4296e896bd8f2faec95599f029cafa012868673329f5c18c108b51f9241dd27ce8),(491,0x5c5fc8514f7ed9accb11d4065c39265f5f31b8f85ccabfd29d1ea52df6c7dc41c904b5a8746b402acc5e0e27305059b63c59fd4772cca64810d75ec05c4),(499,0x4e428ee76b1752c09664e8908df70bff3cd3c39b476a6dbe3f085584fa750555f51a0de55ef038249a91d263c34c3002f104ef6e8d996fcb51729188ebd8c),(503,0x7bdea7f8c93bea95b4d75e9bf888c662da25f23a62edc3ceafc58091e56c384de3c95876fe5c0a8c3c48b9a3b05ba4b99ceee0268514d256a8236ce01a8420),(509,0x1394b37983c710f0aed03f17b7fd16bdc91932bac053b75586404472f349d16529a2e4b3d38880986abb7280d7532624ef5a2ffb7a3f02dd43c238f067b34a72),(521,0x1b3d2b99632b5f5cb16836289fb89bd77908f24438b022530bfa2e061a7f89a8eb5c5647f96181d17f4329103470893c427baf6477e451b05a34ebeb531a6752f36),(523,0x4b75d1cd08f84e09ab6e407a9a57af6837658746ceffd5737873c8c56214c36fe58093cd7b95cec31e13154008c9d1e5913e90a15a6a1fd892a6f8de0ef4c74512c),(541,0x175267de4e15711a690ef22343f3a49f19f7ec4c529fce872a8146d19f2db506a0b00341582b6d3e62d8a055385cfe528c8dfbe63e4973f0b113dc259623aa1c9ef992ba),(547,0x4a7794c4388b5e8ab46a6e24d8037f7371db8636c752f7cf592eefe0d14581e095bc5c256f87e5d74f8088b650c10b51c939e247131013fe4db89a9d2ae852ee3dcd611ac),(557,0x12d874bb126c90c6f7da5c29b3b97e5c4755619f607fcdf0838580a2155e302b6b5633331ab5b5031eaa1140687043ecff81be61aab88e9fa773650e96fbd8c24d92374b86d2),(563,0x597cd55a4989d8779f3c6a381d3ac5c12c45f45ac273f57fec4df5274b885bbce24fdec840db8c225ee2d1b504dc8015031bca5d05dcb7c5ca347e3a9c30611e46e6da554c164),(569,0x1b79ba1a3e351a317fe079cd0b247959eeafa050eb1ad288032930c5bb48db1fa2e622bb75119d17e36c4b768c325300452d635c2817d5de6a789342ce781ffa3162b1f161767b6),(571,0x4e568dc72e1c5bd4e202f80ad8641ddf16b7eeb7116eba67496b979bf94c0c05ed9371d547136485fcfcd602616296d19a28977128812970447d9e4afe0bfb8d425c78b1c4e958c),(577,0x1eb63cf47e82bd94bbe610272e9e08926e2ab5f14c5431bc76a75be052064c25a6e07766799bb81d9690c981281f6b95b8f630a8ca3eb551d92441e5d390219f74a6f505f8bcf1b5e),(587,0x5968c67f0a93d511fa7379e50c88f9e8406795e1956956cdff5e7a7b446c136ecebe83d46c9d43e828c8937c9dd21a185004c956956785619fde860eecf586131a0775436af019ce964),(593,0x1a307d51ffc8994ebafbd6061b0992b63a67ea3b8cb404e15a39464a1d2628a47b25a1fbf2313f7e169378945192e1498a716a1c80b4c7715f9971b526436181af7d75ca644ffe2af8316),(599,0x7eedf8f2afc5fe48d9bef423aba924d5a3969be9fa701c4a98de9cc65970b777894e823cc28ebcc3be8d6e1112f1659cc684e6adc7f1a06826963a54db6a2a3bd08264ed805c0ab0e04880),(601,0x1fbb6a7ca361fa83352db01aab2255792dcd27cb28500e76277c74309cdcbf0822ce839871afd6386705cd1043f4ece430b8fb91b9c028534f92ced27aa913556036d2b3057e1b14f95b77e),(607,0x69d7b26a8a597c8d85cd67d67ef194e29563e1b22d7fe6687ee8ea03d661e9488223384fed069f480de33bbeed6879943fa8e881e998014bb2783956b8d6708194194c5e4ec165aea9b21468),(613,0x165a359f8334f451fec69278126a66f4151d6f5ca3de45ebe7de098a1e08462bb736a1225c4721388e91215b3b7518841e14641ef9f5e89ef14ebdae2a0bd99592079258dfe28bcb307e6b169a),(617,0x1a74ec92e3d65c26f56bdde09e9034b2a9d8b22bcbdee4420be2181579823826261f9f477925733a927b8be7e1919071067aa0611f41089def4f51346e5534b025e41eef5abd90e9af1d24dcb96),(619,0x4f408beb7f6456658141c3ca8c9692cd7aad8bbc5fe54a723f4f78c77da30f499066635d7e60751f981453999f66d0f3a411ce10d03b1ad5805c22e4aa14cb696ceac3c7d7e5995d901282efd0c),(631,0x6ce0ed45e9f76062b987fe7a6c51384d8e93c57fbee87b8d3da563134e9025b2d4ac835ee0622eaa8bb9f8853ecad4b25bf68d37395a434e21e882015c368e4de375c9a1801e62b9f910685d48f8c8),(641,0x1b7daa9a27231e7471f9707d0ee0a995bc1beb49ec11ead852b2a002331a599a6e814f3bb768c20fb7c10c5bb773ca05d966696331001535286d5e20de4b5f60f6a6541dc2f83a7e38b9e313916556fb6),(643,0x4b6183ed6ba05749c22076ebccc18a785bb7a6aad1c747714a5f5ffc6f76c13acc2565c067c2762659b91bc19fc595bcca37c9109c00505ad711d1c74aa9a1225e1ae7ccc2891fbbc6d15fa29483e792c),(647,0x7bcee4fda970ffa398937b15eabedd5bc2c0924f2fcb0267a8d8caecf2f632dee409e145d70c70aa4daaf1cf145d786fd884b390b0c8ace4ea19bf2c0b0db6fcbc254482a8572136e63a00f16a40d88c20),(653,0x12dd64724a2a578e689bd9ce2715f91e5df8f0c135f46c5acf53f77010b2a05b302504e917ac3fb28330537f0d7a25c829033681534203bbf2bcd68d8beb20c3c7ee9e27ea391ce6f6459c7a95149389aed2),(659,0x5c5fd9504d2cd9fece59e64b183d14470b139c6c17d6df70b83bf05ce88fdf95aa35b8a56d5ed34efdc408d3485495ae253aa56040ee8c5f023e2f1049417c9c6372f1dd743e72d98658c8064cb4df56405c4),(661,0x1716f21d529ff566229cb14516270a1fdbc9b43dd7b33e26a34b8a46bd9ee54065907ce4967e807072409383805f9a49cf826980a9de6f589474b1591f337aef0b64f6fe14391a28a34e5119abfe52ae13da3a),(673,0x1ef3a97f2348bbe8613c97567a6ae310e00c2ec65db8c8a5ea25f266f53c1c12f544129137e691a18f8b7b47c616259fb225208abd20e0f2bd993e915e944c76e98dd0c01c231d5979aba4f2185f744b13fa573de),(677,0x1299e1b01fb096fea141d3e9f34c1558dbf73ba576d108e556d63c7ef22620bd20d4130691919e27475973a6b8b91e626258320ac12f411913df8f1adaa9c422dba9773bf6c6aa0cb3e5f2e0a15fda437e0361e652),(683,0x586a927638a2c5d6f13e77b24fcc19c300e9b113d5d461f39e441f4efd795ae5feaa426974bdadf409c84cdec6fd04a42d169bdaa8058a561408d07dd863079d454377268ff3c67cc0db2118370945cbae391b6a9e4),(691,0x4f408aee7f3752578501e0c4cda2c8d52a99efa907ef1eda5e5863b74f7a4dcdb723683c4354633cfbd40751fd420c339d53dc3e93b124c4da10d1239e585a487081f6a0866ab54ecba4cdcf87f5e15b5130188aefd0c),(701,0x13d136b3d61d9280730ab534f3c8ebfb0797b8dcc777d26842d529fd59d101c3bb00a344d1b9247d3f461651229a18bf2f892762c8b1403770e022e6afe52ad08592fbb8cec77a7837f5c4f3cb2b543380526e1af35b22f2)]
private def table:List (ℕ × ℕ):=packed.map (fun q => (q.1,spread (q.1/7+1) q.2))
private def total (lo:ℕ):List (ℕ × ℕ) → ℕ
  | [] => 0
  | (p,x)::L => (alignedAux p x >>> (8*(lo%p)))+total lo L
private def ones (len:ℕ):=((1 <<< (8*len))-1)/255
private def check (lo:ℕ):Bool :=
  let units:=ones 131072
  let guard:=units <<< 7
  (total lo table+98*units) &&& guard == guard
private def run (s:ℕ):ℕ → Bool
  | 0 => true
  | n+1 => check (s+n*131072) && run s n
private def aligned (a:ℕ):ℕ :=
  repeatRow 18 a (bitsRow a (a/2+1))
private def primes:List ℕ:=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701]
private def rows (L:List ℕ):=L.map (fun p => (p,bitsRow p (p/2+1)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem table_eq:table=rows primes:=by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem primes_valid :
    primes.Nodup∧primes.all (fun p => decide (Nat.Prime p∧2 < p∧p ≤ 701))=true:=by
  decide +kernel
private theorem primes_props :
    primes.Nodup ∧ ∀ p∈primes,p.Prime∧2 < p∧p ≤ 701:=by
  refine ⟨primes_valid.1,fun p hp => ?_⟩
  exact of_decide_eq_true (List.all_eq_true.mp primes_valid.2 p hp)
open Finset
open scoped Classical
private def digit (x i:ℕ):=x/256^i % 256
private theorem digit_add {x y i:ℕ} (h:∀ j ≤ i,digit x j+digit y j < 256) :
    digit (x+y) i=digit x i+digit y i:=by
  have aux (k:ℕ) (hk:k ≤ i) :
      (x+y)/256^k=x/256^k+y/256^k:=by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,← Nat.div_div_eq_div_mul,ih (by omega),
        ← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
      have:=h k (by omega)
      unfold digit at this
      omega
  unfold digit
  rw [aux i le_rfl]
  have:=h i le_rfl
  unfold digit at this
  omega
private theorem digit_scale {x i k:ℕ} (h:∀ j ≤ i,digit x j ≤ 1) (hk:k < 256) :
    digit (k*x) i=k*digit x i:=by
  induction k generalizing i with
  | zero => simp [digit]
  | succ k ih =>
    rw [Nat.succ_mul,Nat.succ_mul,digit_add,ih h (by omega)]
    intro j hj
    rw [ih (fun l hl => h l (hl.trans hj)) (by omega)]
    nlinarith only [h j hj,hk,Nat.mul_le_mul_left k (h j hj)]
private theorem digit_bit (x i j:ℕ) :
    (digit x i).testBit j=(decide (j < 8) && x.testBit (8*i+j)):=by
  rw [digit,show (256:ℕ)=2^8 by decide,← pow_mul,← Nat.shiftRight_eq_div_pow,
    Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
private theorem digit_one {x i:ℕ} (h:∀ j,x.testBit j=true → 8∣j) :
    digit x i=if x.testBit (8*i) then 1 else 0:=by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [digit_bit]
  by_cases hj:j=0
  · subst j
    by_cases h:x.testBit (8*i) <;> simp [h]
  · have hh:(decide (j < 8) && x.testBit (8*i+j))=false:=by
      by_contra! h'
      have ht:(decide (j < 8) && x.testBit (8*i+j))=true:=by simpa using h'
      obtain ⟨hl,he⟩:=Bool.and_eq_true_iff.mp ht
      have:=h _ he
      have:=of_decide_eq_true hl
      omega
    rw [hh]
    split
    · exact (Nat.testBit_lt_two_pow (one_lt_pow₀ (by decide:(1:ℕ)<2) hj)).symm
    · simp
private theorem digit_ones {i len:ℕ} (hi:i < len):digit (ones len) i=1:=by
  have h (l:ℕ):ones (l+1)=1+256*ones l:=by
    have H (k:ℕ):255*ones k+1=256^k:=by
      induction k with
      | zero => decide
      | succ k ih =>
        rw [pow_succ,← ih]
        unfold ones at *
        rw [Nat.shiftLeft_eq,one_mul,Nat.mul_succ,pow_add,show (2:ℕ)^8=256 by decide]
        rw [show (2:ℕ)^(8*k)=256^k by rw [pow_mul];rfl,← ih]
        omega
    have h:=H (l+1)
    rw [pow_succ,← H l] at h
    omega
  induction i generalizing len with
  | zero =>
    cases len with
    | zero => omega
    | succ k => rw [h,digit,pow_zero]; omega
  | succ i ih =>
    cases len with
    | zero => omega
    | succ k =>
      rw [h,digit,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide:0<256),
        show (1:ℕ)/256=0 by decide,zero_add]
      exact ih (by omega)
private theorem check_guard {x i len:ℕ} (hi:i < len)
    (h:x &&& (ones len <<< 7) == ones len <<< 7):128 ≤ digit x i:=by
  have hd:(ones len).testBit (8*i)=true:=by
    have:=digit_bit (ones len) i 0
    rw [digit_ones hi] at this
    simpa using this.symm
  have hb:=congrArg (fun z:ℕ => z.testBit (8*i+7)) (eq_of_beq h)
  rw [Nat.testBit_and,Nat.testBit_shiftLeft] at hb
  have he:x.testBit (8*i+7)=true:=by simpa [hd] using hb
  have hh:=digit_bit x i 7
  rw [he,Nat.testBit_eq_decide_div_mod_eq] at hh
  have hh':digit x i/128 % 2=1:=of_decide_eq_true hh
  omega
private theorem repeatRow_bit {a:ℕ} (f k x j:ℕ) (hk:a∣k)
    (h:(repeatRow f k x).testBit j=true) :
    ∃ r:ℕ,x.testBit r=true ∧ ∃ q:ℕ,j=r+8*(a*q):=by
  induction f generalizing k x with
  | zero => exact ⟨j,h,0,by ring⟩
  | succ f ih =>
    rw [repeatRow] at h
    split at h
    · exact ⟨j,h,0,by ring⟩
    · obtain ⟨r,hr,q,hq⟩:=ih (k*2) _ (dvd_mul_of_dvd_left hk 2) h
      rw [Nat.testBit_or,Bool.or_eq_true] at hr
      rcases hr with h|h
      · exact ⟨r,h,q,hq⟩
      · rw [Nat.testBit_shiftLeft] at h
        obtain ⟨h0,h⟩:=Bool.and_eq_true_iff.mp h
        have hk0:=of_decide_eq_true h0
        · obtain ⟨u,hu⟩:=hk
          refine ⟨r-8*k,h,u+q,?_⟩
          rw [mul_add,← hu]
          omega
private theorem bitsRow_bit {a:ℕ} (_ha:0 < a) (n j:ℕ)
    (h:(bitsRow a n).testBit j=true) :
    ∃ t:ℕ,t.gcd a=1∧j=8*((a-t*t%a)%a):=by
  induction n with
  | zero => simp [bitsRow] at h
  | succ n ih =>
    rw [bitsRow] at h
    split at h
    · rename_i hcop
      rw [Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · exact ih h
      · rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow] at h
        exact ⟨n,eq_of_beq hcop,(of_decide_eq_true h).symm⟩
    · exact ih h
private theorem field_hit {a lo i:ℕ} (ha:0 < a)
    (h:((aligned a) >>> (8*(lo%a))).testBit (8*i)=true) :
    ∀ p:ℕ,p.Prime → p∣a → ∃ t:ZMod p,t ≠ 0∧t^2+((lo+i:ℕ):ZMod p)=0:=by
  rw [Nat.testBit_shiftRight] at h
  obtain ⟨r,hr,q,hq⟩:=repeatRow_bit 18 a _ _ (dvd_refl a) h
  obtain ⟨t,ht,he⟩:=bitsRow_bit ha _ _ hr
  have heq:lo%a+i=(a-t*t%a)%a+a*q:=by omega
  have hd:a∣t*t+(lo+i):=by
    have hu:=Nat.mod_add_div (t*t) a
    have hv:=Nat.mod_add_div lo a
    have hw:=Nat.mod_add_div (a-t*t%a) a
    have hr:=Nat.mod_lt (t*t) ha
    rw [Nat.dvd_iff_mod_eq_zero]
    have ht':t*t+(lo+i)+a*((a-t*t%a)/a)=a*(1+t*t/a+lo/a+q):=by
      simp only [mul_add,mul_one]
      omega
    have he:=congrArg (· % a) ht'
    simpa using he
  intro p hp hpa
  have hcop:=Nat.Coprime.of_dvd_right hpa (show Nat.Coprime t a from ht)
  refine ⟨t,?_,?_⟩
  · rw [Ne,ZMod.natCast_eq_zero_iff]
    exact hp.coprime_iff_not_dvd.mp hcop.symm
  · have:=(ZMod.natCast_eq_zero_iff _ _).mpr (hpa.trans hd)
    simpa [sq] using this
private theorem field_digit {a:ℕ} (ha:0 < a) (lo i:ℕ) :
    digit (aligned a >>> (8*(lo%a))) i =
      if (aligned a >>> (8*(lo%a))).testBit (8*i) then 1 else 0:=by
  apply digit_one
  intro j hj
  rw [Nat.testBit_shiftRight] at hj
  obtain ⟨r,hr,q,hq⟩:=repeatRow_bit 18 a _ _ (dvd_refl a) hj
  obtain ⟨t,_,he⟩:=bitsRow_bit ha _ _ hr
  omega
private def usable (m p:ℕ):Prop :=
  p.Prime∧2 < p∧4*p^2 < m ∧ ∃ t:ZMod p,t ≠ 0∧t^2+(m:ZMod p)=0
private theorem total_count {lo:ℕ} (hlo:4194304 < lo)
    (L:List ℕ) (hl:L.length ≤ 125) (hn:L.Nodup)
    (hp:∀ p∈L,p.Prime∧2 < p∧p ≤ 701) (i:ℕ) :
    digit (total lo (rows L)) i ≤ L.length ∧
      ∃ P:Finset ℕ,(∀ p∈P,p∈L∧usable (lo+i) p) ∧
        digit (total lo (rows L)) i ≤ P.card:=by
  induction L generalizing i with
  | nil => exact ⟨by simp [rows,total,digit],∅,by simp,by simp [rows,total,digit]⟩
  | cons p L ih =>
    rw [List.nodup_cons] at hn
    rw [List.length_cons] at hl ⊢
    obtain ⟨hpp,hp2,hp7⟩:=hp p (by simp)
    have ht:=ih (by omega) hn.2 (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    let x:=aligned p >>> (8*(lo%p))
    have hx (j:ℕ):digit x j ≤ 1:=by
      unfold x
      rw [field_digit hpp.pos]
      split <;> omega
    obtain ⟨ha,P,hP,hb⟩:=ht i
    have he:digit (total lo (rows (p::L))) i =
        digit x i+digit (total lo (rows L)) i:=by
      change digit (x+total lo (rows L)) i = _
      apply digit_add
      intro j _
      have:=hx j
      have:=(ht j).1
      omega
    rw [he]
    have:=hx i
    refine ⟨by omega,?_⟩
    have hsub (q:ℕ) (hq:q∈P):q∈p::L∧usable (lo+i) q :=
      ⟨List.mem_cons_of_mem _ (hP q hq).1,(hP q hq).2⟩
    by_cases h:x.testBit (8*i)=true
    · have hnot:p ∉ P:=fun H => hn.1 (hP p H).1
      refine ⟨insert p P,?_,?_⟩
      · intro q hq
        rcases mem_insert.mp hq with rfl|hq
        · refine ⟨by simp,hpp,hp2,?_,field_hit hpp.pos h _ hpp (dvd_refl _)⟩
          have:=Nat.pow_le_pow_left hp7 2
          omega
        · exact hsub q hq
      · rw [card_insert_of_notMem hnot]
        omega
    · refine ⟨P,hsub,?_⟩
      unfold x at h ⊢
      rwa [field_digit hpp.pos,if_neg h,zero_add]
private def covers (l u:ℕ):Prop :=
  ∀ m:ℕ,4194304 < m → l ≤ m → m < u →
    ∃ P:Finset ℕ,(∀ p∈P,usable m p)∧30 ≤ P.card
set_option maxRecDepth 8192 in
private theorem check_sound {lo:ℕ} (hlo:4194304 < lo) (h:check lo=true) :
    covers lo (lo+131072):=by
  intro m _ hl hu
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le hl
  have hi:i < 131072:=by omega
  unfold check at h
  rw [table_eq] at h
  have H:=check_guard hi h
  have ht:=total_count hlo primes (by decide +kernel) primes_props.1 primes_props.2
  have hb (j:ℕ) (hj:j < 131072):digit (98*ones 131072) j=98:=by
    rw [digit_scale (fun l hl => (digit_ones (hl.trans_lt hj)).le) (by decide),digit_ones hj,mul_one]
  rw [digit_add,hb i hi] at H
  · obtain ⟨_,P,hP,hc⟩:=ht i
    exact ⟨P,fun p hp => (hP p hp).2,by omega⟩
  · intro j hj
    rw [hb j (hj.trans_lt hi)]
    have:=(ht j).1
    have:primes.length=125:=by decide +kernel
    omega
private theorem join {l m u:ℕ} (a:covers l m) (b:covers m u):covers l u:=by
  intro k hk hl hu
  by_cases h:k < m
  · exact a k hk hl h
  · exact b k hk (by omega) hu
private theorem run_sound {s n:ℕ} (hs:4194304 < s) (h:run s n=true) :
    covers s (s+n*131072):=by
  induction n with
  | zero =>
    intro k _ h1 h2
    omega
  | succ n ih =>
    rw [run,Bool.and_eq_true] at h
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact join (ih h.2) (check_sound (by omega) h.1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem compute:covers 4194305 1635778561:=by
  have b0:covers 4194305 9437185:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b1:covers 9437185 14680065:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b2:covers 14680065 19922945:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b3:covers 19922945 25165825:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b4:covers 25165825 30408705:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b5:covers 30408705 35651585:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b6:covers 35651585 40894465:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b7:covers 40894465 46137345:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b8:covers 46137345 51380225:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b9:covers 51380225 56623105:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b10:covers 56623105 61865985:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b11:covers 61865985 67108865:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b12:covers 67108865 72351745:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b13:covers 72351745 77594625:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b14:covers 77594625 82837505:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b15:covers 82837505 88080385:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b16:covers 88080385 93323265:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b17:covers 93323265 98566145:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b18:covers 98566145 103809025:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b19:covers 103809025 109051905:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b20:covers 109051905 114294785:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b21:covers 114294785 119537665:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b22:covers 119537665 124780545:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b23:covers 124780545 130023425:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b24:covers 130023425 135266305:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b25:covers 135266305 140509185:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b26:covers 140509185 145752065:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b27:covers 145752065 150994945:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b28:covers 150994945 156237825:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b29:covers 156237825 161480705:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b30:covers 161480705 166723585:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b31:covers 166723585 171966465:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b32:covers 171966465 177209345:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b33:covers 177209345 182452225:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b34:covers 182452225 187695105:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b35:covers 187695105 192937985:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b36:covers 192937985 198180865:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b37:covers 198180865 203423745:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b38:covers 203423745 208666625:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b39:covers 208666625 213909505:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b40:covers 213909505 219152385:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b41:covers 219152385 224395265:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b42:covers 224395265 229638145:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b43:covers 229638145 234881025:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b44:covers 234881025 240123905:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b45:covers 240123905 245366785:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b46:covers 245366785 250609665:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b47:covers 250609665 255852545:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b48:covers 255852545 261095425:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b49:covers 261095425 266338305:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b50:covers 266338305 271581185:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b51:covers 271581185 276824065:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b52:covers 276824065 282066945:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b53:covers 282066945 287309825:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b54:covers 287309825 292552705:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b55:covers 292552705 297795585:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b56:covers 297795585 303038465:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b57:covers 303038465 308281345:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b58:covers 308281345 313524225:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b59:covers 313524225 318767105:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b60:covers 318767105 324009985:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b61:covers 324009985 329252865:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b62:covers 329252865 334495745:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b63:covers 334495745 339738625:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b64:covers 339738625 344981505:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b65:covers 344981505 350224385:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b66:covers 350224385 355467265:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b67:covers 355467265 360710145:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b68:covers 360710145 365953025:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b69:covers 365953025 371195905:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b70:covers 371195905 376438785:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b71:covers 376438785 381681665:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b72:covers 381681665 386924545:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b73:covers 386924545 392167425:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b74:covers 392167425 397410305:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b75:covers 397410305 402653185:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b76:covers 402653185 407896065:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b77:covers 407896065 413138945:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b78:covers 413138945 418381825:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b79:covers 418381825 423624705:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b80:covers 423624705 428867585:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b81:covers 428867585 434110465:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b82:covers 434110465 439353345:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b83:covers 439353345 444596225:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b84:covers 444596225 449839105:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b85:covers 449839105 455081985:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b86:covers 455081985 460324865:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b87:covers 460324865 465567745:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b88:covers 465567745 470810625:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b89:covers 470810625 476053505:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b90:covers 476053505 481296385:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b91:covers 481296385 486539265:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b92:covers 486539265 491782145:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b93:covers 491782145 497025025:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b94:covers 497025025 502267905:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b95:covers 502267905 507510785:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b96:covers 507510785 512753665:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b97:covers 512753665 517996545:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b98:covers 517996545 523239425:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b99:covers 523239425 528482305:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b100:covers 528482305 533725185:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b101:covers 533725185 538968065:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b102:covers 538968065 544210945:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b103:covers 544210945 549453825:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b104:covers 549453825 554696705:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b105:covers 554696705 559939585:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b106:covers 559939585 565182465:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b107:covers 565182465 570425345:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b108:covers 570425345 575668225:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b109:covers 575668225 580911105:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b110:covers 580911105 586153985:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b111:covers 586153985 591396865:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b112:covers 591396865 596639745:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b113:covers 596639745 601882625:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b114:covers 601882625 607125505:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b115:covers 607125505 612368385:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b116:covers 612368385 617611265:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b117:covers 617611265 622854145:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b118:covers 622854145 628097025:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b119:covers 628097025 633339905:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b120:covers 633339905 638582785:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b121:covers 638582785 643825665:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b122:covers 643825665 649068545:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b123:covers 649068545 654311425:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b124:covers 654311425 659554305:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b125:covers 659554305 664797185:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b126:covers 664797185 670040065:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b127:covers 670040065 675282945:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b128:covers 675282945 680525825:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b129:covers 680525825 685768705:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b130:covers 685768705 691011585:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b131:covers 691011585 696254465:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b132:covers 696254465 701497345:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b133:covers 701497345 706740225:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b134:covers 706740225 711983105:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b135:covers 711983105 717225985:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b136:covers 717225985 722468865:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b137:covers 722468865 727711745:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b138:covers 727711745 732954625:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b139:covers 732954625 738197505:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b140:covers 738197505 743440385:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b141:covers 743440385 748683265:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b142:covers 748683265 753926145:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b143:covers 753926145 759169025:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b144:covers 759169025 764411905:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b145:covers 764411905 769654785:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b146:covers 769654785 774897665:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b147:covers 774897665 780140545:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b148:covers 780140545 785383425:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b149:covers 785383425 790626305:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b150:covers 790626305 795869185:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b151:covers 795869185 801112065:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b152:covers 801112065 806354945:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b153:covers 806354945 811597825:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b154:covers 811597825 816840705:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b155:covers 816840705 822083585:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b156:covers 822083585 827326465:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b157:covers 827326465 832569345:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b158:covers 832569345 837812225:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b159:covers 837812225 843055105:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b160:covers 843055105 848297985:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b161:covers 848297985 853540865:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b162:covers 853540865 858783745:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b163:covers 858783745 864026625:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b164:covers 864026625 869269505:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b165:covers 869269505 874512385:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b166:covers 874512385 879755265:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b167:covers 879755265 884998145:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b168:covers 884998145 890241025:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b169:covers 890241025 895483905:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b170:covers 895483905 900726785:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b171:covers 900726785 905969665:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b172:covers 905969665 911212545:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b173:covers 911212545 916455425:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b174:covers 916455425 921698305:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b175:covers 921698305 926941185:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b176:covers 926941185 932184065:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b177:covers 932184065 937426945:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b178:covers 937426945 942669825:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b179:covers 942669825 947912705:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b180:covers 947912705 953155585:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b181:covers 953155585 958398465:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b182:covers 958398465 963641345:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b183:covers 963641345 968884225:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b184:covers 968884225 974127105:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b185:covers 974127105 979369985:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b186:covers 979369985 984612865:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b187:covers 984612865 989855745:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b188:covers 989855745 995098625:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b189:covers 995098625 1000341505:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b190:covers 1000341505 1005584385:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b191:covers 1005584385 1010827265:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b192:covers 1010827265 1016070145:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b193:covers 1016070145 1021313025:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b194:covers 1021313025 1026555905:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b195:covers 1026555905 1031798785:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b196:covers 1031798785 1037041665:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b197:covers 1037041665 1042284545:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b198:covers 1042284545 1047527425:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b199:covers 1047527425 1052770305:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b200:covers 1052770305 1058013185:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b201:covers 1058013185 1063256065:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b202:covers 1063256065 1068498945:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b203:covers 1068498945 1073741825:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b204:covers 1073741825 1078984705:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b205:covers 1078984705 1084227585:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b206:covers 1084227585 1089470465:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b207:covers 1089470465 1094713345:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b208:covers 1094713345 1099956225:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b209:covers 1099956225 1105199105:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b210:covers 1105199105 1110441985:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b211:covers 1110441985 1115684865:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b212:covers 1115684865 1120927745:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b213:covers 1120927745 1126170625:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b214:covers 1126170625 1131413505:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b215:covers 1131413505 1136656385:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b216:covers 1136656385 1141899265:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b217:covers 1141899265 1147142145:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b218:covers 1147142145 1152385025:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b219:covers 1152385025 1157627905:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b220:covers 1157627905 1162870785:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b221:covers 1162870785 1168113665:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b222:covers 1168113665 1173356545:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b223:covers 1173356545 1178599425:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b224:covers 1178599425 1183842305:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b225:covers 1183842305 1189085185:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b226:covers 1189085185 1194328065:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b227:covers 1194328065 1199570945:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b228:covers 1199570945 1204813825:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b229:covers 1204813825 1210056705:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b230:covers 1210056705 1215299585:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b231:covers 1215299585 1220542465:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b232:covers 1220542465 1225785345:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b233:covers 1225785345 1231028225:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b234:covers 1231028225 1236271105:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b235:covers 1236271105 1241513985:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b236:covers 1241513985 1246756865:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b237:covers 1246756865 1251999745:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b238:covers 1251999745 1257242625:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b239:covers 1257242625 1262485505:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b240:covers 1262485505 1267728385:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b241:covers 1267728385 1272971265:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b242:covers 1272971265 1278214145:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b243:covers 1278214145 1283457025:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b244:covers 1283457025 1288699905:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b245:covers 1288699905 1293942785:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b246:covers 1293942785 1299185665:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b247:covers 1299185665 1304428545:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b248:covers 1304428545 1309671425:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b249:covers 1309671425 1314914305:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b250:covers 1314914305 1320157185:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b251:covers 1320157185 1325400065:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b252:covers 1325400065 1330642945:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b253:covers 1330642945 1335885825:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b254:covers 1335885825 1341128705:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b255:covers 1341128705 1346371585:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b256:covers 1346371585 1351614465:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b257:covers 1351614465 1356857345:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b258:covers 1356857345 1362100225:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b259:covers 1362100225 1367343105:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b260:covers 1367343105 1372585985:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b261:covers 1372585985 1377828865:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b262:covers 1377828865 1383071745:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b263:covers 1383071745 1388314625:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b264:covers 1388314625 1393557505:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b265:covers 1393557505 1398800385:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b266:covers 1398800385 1404043265:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b267:covers 1404043265 1409286145:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b268:covers 1409286145 1414529025:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b269:covers 1414529025 1419771905:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b270:covers 1419771905 1425014785:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b271:covers 1425014785 1430257665:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b272:covers 1430257665 1435500545:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b273:covers 1435500545 1440743425:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b274:covers 1440743425 1445986305:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b275:covers 1445986305 1451229185:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b276:covers 1451229185 1456472065:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b277:covers 1456472065 1461714945:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b278:covers 1461714945 1466957825:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b279:covers 1466957825 1472200705:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b280:covers 1472200705 1477443585:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b281:covers 1477443585 1482686465:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b282:covers 1482686465 1487929345:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b283:covers 1487929345 1493172225:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b284:covers 1493172225 1498415105:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b285:covers 1498415105 1503657985:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b286:covers 1503657985 1508900865:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b287:covers 1508900865 1514143745:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b288:covers 1514143745 1519386625:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b289:covers 1519386625 1524629505:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b290:covers 1524629505 1529872385:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b291:covers 1529872385 1535115265:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b292:covers 1535115265 1540358145:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b293:covers 1540358145 1545601025:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b294:covers 1545601025 1550843905:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b295:covers 1550843905 1556086785:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b296:covers 1556086785 1561329665:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b297:covers 1561329665 1566572545:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b298:covers 1566572545 1571815425:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b299:covers 1571815425 1577058305:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b300:covers 1577058305 1582301185:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b301:covers 1582301185 1587544065:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b302:covers 1587544065 1592786945:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b303:covers 1592786945 1598029825:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b304:covers 1598029825 1603272705:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b305:covers 1603272705 1608515585:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b306:covers 1608515585 1613758465:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b307:covers 1613758465 1619001345:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b308:covers 1619001345 1624244225:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b309:covers 1624244225 1629487105:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b310:covers 1629487105 1634729985:=run_sound (n:=40) (by decide) (by decide +kernel)
  have b311:covers 1634729985 1635778561:=run_sound (n:=8) (by decide) (by decide +kernel)
  exact (join (join (join (join (join (join (join (join (join b0 b1) (join b2 b3)) (join (join b4 b5) (join b6 b7))) (join (join (join b8 b9) (join b10 b11)) (join (join b12 b13) (join b14 b15)))) (join (join (join (join b16 b17) (join b18 b19)) (join (join b20 b21) (join b22 b23))) (join (join (join b24 b25) (join b26 b27)) (join (join b28 b29) (join b30 b31))))) (join (join (join (join (join b32 b33) (join b34 b35)) (join (join b36 b37) (join b38 b39))) (join (join (join b40 b41) (join b42 b43)) (join (join b44 b45) (join b46 b47)))) (join (join (join (join b48 b49) (join b50 b51)) (join (join b52 b53) (join b54 b55))) (join (join (join b56 b57) (join b58 b59)) (join (join b60 b61) (join b62 b63)))))) (join (join (join (join (join (join b64 b65) (join b66 b67)) (join (join b68 b69) (join b70 b71))) (join (join (join b72 b73) (join b74 b75)) (join (join b76 b77) (join b78 b79)))) (join (join (join (join b80 b81) (join b82 b83)) (join (join b84 b85) (join b86 b87))) (join (join (join b88 b89) (join b90 b91)) (join (join b92 b93) (join b94 b95))))) (join (join (join (join (join b96 b97) (join b98 b99)) (join (join b100 b101) (join b102 b103))) (join (join (join b104 b105) (join b106 b107)) (join (join b108 b109) (join b110 b111)))) (join (join (join (join b112 b113) (join b114 b115)) (join (join b116 b117) (join b118 b119))) (join (join (join b120 b121) (join b122 b123)) (join (join b124 b125) (join b126 b127))))))) (join (join (join (join (join (join (join b128 b129) (join b130 b131)) (join (join b132 b133) (join b134 b135))) (join (join (join b136 b137) (join b138 b139)) (join (join b140 b141) (join b142 b143)))) (join (join (join (join b144 b145) (join b146 b147)) (join (join b148 b149) (join b150 b151))) (join (join (join b152 b153) (join b154 b155)) (join (join b156 b157) (join b158 b159))))) (join (join (join (join (join b160 b161) (join b162 b163)) (join (join b164 b165) (join b166 b167))) (join (join (join b168 b169) (join b170 b171)) (join (join b172 b173) (join b174 b175)))) (join (join (join (join b176 b177) (join b178 b179)) (join (join b180 b181) (join b182 b183))) (join (join (join b184 b185) (join b186 b187)) (join (join b188 b189) (join b190 b191)))))) (join (join (join (join (join (join b192 b193) (join b194 b195)) (join (join b196 b197) (join b198 b199))) (join (join (join b200 b201) (join b202 b203)) (join (join b204 b205) (join b206 b207)))) (join (join (join (join b208 b209) (join b210 b211)) (join (join b212 b213) (join b214 b215))) (join (join (join b216 b217) (join b218 b219)) (join (join b220 b221) (join b222 b223))))) (join (join (join (join (join b224 b225) (join b226 b227)) (join (join b228 b229) (join b230 b231))) (join (join (join b232 b233) (join b234 b235)) (join (join b236 b237) (join b238 b239)))) (join (join (join (join b240 b241) (join b242 b243)) (join (join b244 b245) (join b246 b247))) (join (join (join b248 b249) (join b250 b251)) (join (join b252 b253) (join b254 b255)))))))) (join (join (join (join (join (join b256 b257) (join b258 b259)) (join (join b260 b261) (join b262 b263))) (join (join (join b264 b265) (join b266 b267)) (join (join b268 b269) (join b270 b271)))) (join (join (join (join b272 b273) (join b274 b275)) (join (join b276 b277) (join b278 b279))) (join (join (join b280 b281) (join b282 b283)) (join (join b284 b285) (join b286 b287))))) (join (join (join (join (join b288 b289) (join b290 b291)) (join (join b292 b293) (join b294 b295))) (join (join (join b296 b297) (join b298 b299)) (join (join b300 b301) (join b302 b303)))) (join (join (join b304 b305) (join b306 b307)) (join (join b308 b309) (join b310 b311))))))
theorem high_range_false {m:ℕ} (hlo:4194304 < m) (hhi:m ≤ 1635778560)
    (hsingle29:∀ P:Finset ℕ,(∀ p∈P,p.Prime∧2 < p∧4*p^2 < m ∧
       ∃ t:ZMod p,t ≠ 0∧t^2+(m:ZMod p)=0) → P.card ≤ 29):False:=by
  obtain ⟨P,hP,hc⟩:=compute m hlo (by omega) (by omega)
  have:=hsingle29 P hP
  omega
end A095811HighSieve
private theorem forms_pos_mod8_3 {m:ℕ} (hm:4 < m) (h8:m % 8=3) :
    0 < (CensusTheory.forms m).ncard:=by
  refine (Set.ncard_pos (CensusTheory.forms_finite m)).mpr ⟨(1,1,(m+1)/4),?_⟩
  refine ⟨by norm_num,by dsimp only; omega,by norm_num,fun _ => by norm_num,?_,?_⟩
  · dsimp only
    have hdiv:4*((m+1)/4)=m+1:=by omega
    have hdivZ:(4:ℤ)*(((m+1)/4:ℕ):ℤ)=(m:ℤ)+1:=by exact_mod_cast hdiv
    push_cast; linarith
  · exact Nat.gcd_one_left _
private theorem forms_pos_four {m:ℕ} (hm:4 < m) :
    0 < (CensusTheory.forms (4*m)).ncard:=by
  refine (Set.ncard_pos (CensusTheory.forms_finite (4*m))).mpr ⟨(1,0,m),?_⟩
  refine ⟨by norm_num,by dsimp only; omega,by norm_num,fun _ => by norm_num,?_,?_⟩
  · dsimp only; push_cast; ring
  · exact Nat.gcd_one_left _
theorem A95asm.h22:OMA.R_oeis_a095811_R1_H2_R1.H2:=by
  intro n m hn1 hn30 hgt h4 h7 hcard
  by_cases hle:m ≤ 4194304
  · exact CensusTheory.low_4M hn1 hn30 hgt hle h4 h7 hcard
  · exfalso
    have hm4M:4194304 < m:=by omega
    have hm4:4 < m:=by omega
    have hmod:m % 8=3∨m % 4=1∨m % 4=2:=by omega
    rcases hmod with h8 | h41 | h42
    · have hcard60:(CensusTheory.forms m).ncard ≤ 60:=by
        change (CensusTheory.forms (if m % 8=3 then m else 4*m)).ncard ≤
          (if m % 8=3 then 2 else 4)*n at hcard
        simp only [h8,if_true] at hcard
        omega
      have hpair4:=CensusTheory.pair_count hm4 (Or.inl ⟨h8,hcard60⟩)
      have hsingle29:=CensusTheory.single_count hm4 (Or.inl ⟨h8,hcard60⟩)
      by_cases hcap:m ≤ 1431306240
      · exact A095811HighSieve.high_range_false hm4M (by omega) hsingle29
      · exact A095811DetBridge.contra_large_mod8_3 (by omega)
          (forms_pos_mod8_3 hm4 h8) hcard60
          (fun X hX P hP => CensusTheory.count_split (by omega) (Or.inr (by omega)) hX P hP)
          hpair4 hsingle29
    · have hne3:m % 8 ≠ 3:=by omega
      have hcard120:(CensusTheory.forms (4*m)).ncard ≤ 120:=by
        change (CensusTheory.forms (if m % 8=3 then m else 4*m)).ncard ≤
          (if m % 8=3 then 2 else 4)*n at hcard
        simp only [hne3,if_false] at hcard
        omega
      have hpair4:=CensusTheory.pair_count hm4 (Or.inr ⟨Or.inl h41,hcard120⟩)
      have hsingle29:=CensusTheory.single_count hm4 (Or.inr ⟨Or.inl h41,hcard120⟩)
      have hsingle60:=CensusTheory.single_count_four hm4 (Or.inl h41) hcard120
      by_cases hcap:m ≤ 1635778560
      · exact A095811HighSieve.high_range_false hm4M hcap hsingle29
      · exact A095811DetBridge.contra_large_mod4 (by omega)
          (forms_pos_four hm4) hcard120
          (fun X hX P hP => CensusTheory.count_split (by omega) (Or.inl (by omega)) hX P hP)
          hpair4 hsingle29 hsingle60
    · have hne3:m % 8 ≠ 3:=by omega
      have hcard120:(CensusTheory.forms (4*m)).ncard ≤ 120:=by
        change (CensusTheory.forms (if m % 8=3 then m else 4*m)).ncard ≤
          (if m % 8=3 then 2 else 4)*n at hcard
        simp only [hne3,if_false] at hcard
        omega
      have hpair4:=CensusTheory.pair_count hm4 (Or.inr ⟨Or.inr h42,hcard120⟩)
      have hsingle29:=CensusTheory.single_count hm4 (Or.inr ⟨Or.inr h42,hcard120⟩)
      have hsingle60:=CensusTheory.single_count_four hm4 (Or.inr h42) hcard120
      by_cases hcap:m ≤ 1635778560
      · exact A095811HighSieve.high_range_false hm4M hcap hsingle29
      · exact A095811DetBridge.contra_large_mod4 (by omega)
          (forms_pos_four hm4) hcard120
          (fun X hX P hP => CensusTheory.count_split (by omega) (Or.inl (by omega)) hX P hP)
          hpair4 hsingle29 hsingle60

end
theorem OMA.solution:type_of% @OMA.S_oeis_a095811.main :=
  OMA.R_oeis_a095811_R1.main A95asm.h1 (OMA.R_oeis_a095811_R1_H2_R1.main A95asm.h21 A95asm.h22)
