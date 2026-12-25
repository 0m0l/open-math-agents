import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Credit: @pokemonlover1234

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

open Multiset (card_add card_cons card_eq_one card_erase_add_one coe_add coe_eq_coe cons_add cons_erase cons_ne_zero cons_swap count_add count_eq_zero count_erase_self count_pos count_replicate count_replicate_self dvd_gcd eq_replicate erase_comm erase_cons_head exists_mem_of_ne_zero gcd_dvd length_sort map_add map_coe mem_add mem_cons_self mem_erase_of_ne mem_map_of_mem mem_of_mem_erase pair_comm replicate_add singleton_add sum_add sum_coe sum_erase sum_replicate)
open List (append_assoc append_nil cons_append filter_cons filter_eq_nil_iff filter_eq_self length_cons length_eq_zero_iff map_append mem_append mem_of_mem_drop mem_of_mem_take pairwise_cons perm_append_comm perm_middle sum_append sum_nil take_append_drop)
open Finset (card_bij card_product card_univ mem_image mem_product mem_union mem_univ)
open Subgroup (closure_induction subset_closure)

private lemma _aJ {α β : Type*} [DecidableEq β]
   (s : Multiset α) (f : α → β) (k : β) :
   (s.map f).count k=(s.filter (fun a => f a=k)).card:=by
 induction s using Multiset.induction_on with
 | empty => simp
 | cons a t ih =>
   by_cases h : f a=k
   · simp [h,ih]
   · simp [h,Ne.symm h,ih]

private lemma _aC {s : Multiset ℕ} {g : ℕ} (_hg : 0 < g) (hdvd : ∀ x ∈ s,g ∣ x) :
   (s.map (· / g)).map (g * ·)=s∧(s.map (· / g)).sum * g=s.sum:=by
 induction s using Multiset.induction_on with
 | empty => simp
 | cons a t ih =>
   have ha : g ∣ a:=hdvd a (mem_cons_self _ _);have ht:=ih (fun x hx => hdvd x (Multiset.mem_cons_of_mem hx));refine ⟨?_,?_⟩
   · simp only [Multiset.map_cons,ht.1,Nat.mul_div_cancel' ha]
   · simp only [Multiset.map_cons,Multiset.sum_cons,Nat.add_mul,ht.2,Nat.div_mul_cancel ha]

private lemma _L {s : Multiset ℕ} (hs : s≠ 0) :
   ∃ x ∈ s,∀ y ∈ s,x≤ y:=by
 induction s using Multiset.induction_on with
 | empty => exact absurd rfl hs
 | cons a t ih =>
   by_cases ht : t=0
   · subst ht;exact ⟨a,by simp,fun y hy => by simp at hy;omega⟩
   · rcases ih ht with ⟨m,hm,hmin⟩
     by_cases ham : a≤ m
     · refine ⟨a,mem_cons_self _ _,fun y hy => ?_⟩;rcases Multiset.mem_cons.mp hy with rfl | hyt
       · exact le_rfl
       · exact le_trans ham (hmin y hyt)
     · refine ⟨m,Multiset.mem_cons_of_mem hm,fun y hy => ?_⟩;rcases Multiset.mem_cons.mp hy with rfl | hyt
       · omega
       · exact hmin y hyt

private lemma _E {s : Multiset ℕ} (hs : s≠ 0) :
   ∃ x ∈ s,∀ y ∈ s,y≤ x:=by
 induction s using Multiset.induction_on with
 | empty => exact absurd rfl hs
 | cons a t ih =>
   by_cases ht : t=0
   · subst ht;exact ⟨a,by simp,fun y hy => by simp at hy;omega⟩
   · rcases ih ht with ⟨m,hm,hmax⟩
     by_cases hma : m≤ a
     · refine ⟨a,mem_cons_self _ _,fun y hy => ?_⟩;rcases Multiset.mem_cons.mp hy with rfl | hyt
       · exact le_rfl
       · exact le_trans (hmax y hyt) hma
     · refine ⟨m,Multiset.mem_cons_of_mem hm,fun y hy => ?_⟩;rcases Multiset.mem_cons.mp hy with rfl | hyt
       · omega
       · exact hmax y hyt

private lemma _a {s : Multiset ℕ} {m : ℕ} (h : ∀ x ∈ s,m≤ x) :
   s.card * m≤ s.sum:=by
 induction s using Multiset.induction_on with
 | empty => simp
 | cons a t ih =>
   have ha:=h a (mem_cons_self _ _);have ht:=ih (fun x hx => h x (Multiset.mem_cons_of_mem hx));simp only [card_cons,Multiset.sum_cons,Nat.add_mul,one_mul];omega

private lemma _I {s : Multiset ℕ} (hs : s≠ 0) (hpos : ∀ x ∈ s,0 < x) :
   0 < s.gcd:=by
 rcases exists_mem_of_ne_zero hs with ⟨x,hx⟩
 by_contra h0
 have hg0 : s.gcd=0:=by omega
 have hx0 : x=0:=by
   have:=gcd_dvd hx;rw [hg0] at this;exact zero_dvd_iff.mp this
 exact (hpos x hx).ne' hx0

private lemma _as {d : ℕ} {b c : Multiset ℕ} {x : ℕ}
   (hb2 : 2≤ b.card) (hc2 : 2≤ c.card)
   (hbsum : b.sum=d) (hcsum : c.sum=d) (hle : b.card+c.card - 1≤ d)
   (hxb : ∀ y ∈ b,x≤ y) (hxc : ∀ y ∈ c,x≤ y) :
   x≤ d+2 - (b.card+c.card):=by
 have h1 : b.card * x≤ d:=hbsum ▸ _a hxb;have h2 : c.card * x≤ d:=hcsum ▸ _a hxc
 have h3 : (b.card+c.card) * x≤ 2 * d:=by rw [Nat.add_mul];omega
 set u:=b.card+c.card;set f:=d+2 - u
 have hu4 : 4≤ u:=by omega
 have hf1 : 1≤ f:=by omega
 have hd_eq : d=u+f - 2:=by omega
 by_contra hgt
 have hxf : f+1≤ x:=by omega
 have hmul : u * (f+1)≤ u * x:=Nat.mul_le_mul_left u hxf
 have hbound2 : u * (f+1)+4≤ 2 * u+2 * f:=by omega
 zify at hu4 hf1 hbound2
 nlinarith

private lemma _M {s : Multiset ℕ} (h1 : 1 ∈ s) : s.gcd=1 :=
 Nat.eq_one_of_dvd_one (gcd_dvd h1)

private lemma _y {s : Multiset ℕ} {a : ℕ} (h : a ∈ s) : s≠ 0:=by
 rintro rfl;simp at h

private lemma _bW {s : Multiset ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s.erase a) :
   a ∈ s.erase b:=by
 by_cases hab : a=b
 · subst hab;exact hb
 · exact (mem_erase_of_ne hab).mpr ha

private lemma _q {g x : ℕ} (hx : 0 < x) (hdvd : g ∣ x) : g≤ x :=
 Nat.le_of_dvd hx hdvd

private lemma _R {m : Multiset ℕ} {v k : ℕ} (hk : k≤ m.count v) :
   ∃ r : Multiset ℕ,m=Multiset.replicate k v+r:=by
 induction k generalizing m with
 | zero => exact ⟨m,by simp⟩
 | succ k ih =>
   have hvm : v ∈ m:=count_pos.mp (by omega)
   have hk' : k≤ (m.erase v).count v:=by
     rw [count_erase_self];omega
   rcases ih hk' with ⟨r,hr⟩;refine ⟨r,?_⟩;rw [Multiset.replicate_succ,cons_add,← hr,cons_erase hvm]

private lemma _Q {m : Multiset ℕ}
   (h2 : 2 ∈ m) {u : ℕ} (hu : u ∈ m) (hodd : Odd u) : m.gcd=1:=by
 have hd2 : m.gcd ∣ 2:=gcd_dvd h2;have hdu : m.gcd ∣ u:=gcd_dvd hu
 have hle2 : m.gcd≤ 2:=Nat.le_of_dvd (by decide) hd2
 have hne0 : m.gcd≠ 0:=by
   intro h0;rw [h0] at hd2;exact absurd (zero_dvd_iff.mp hd2) (by decide)
 have hne2 : m.gcd≠ 2:=by
   intro h2eq;rw [h2eq] at hdu;rcases hodd with ⟨t,rfl⟩;rcases hdu with ⟨r,hr⟩;omega
 omega

private noncomputable def _A {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
   Finset α := by
 classical
 exact Finset.univ.filter (fun x => p.SameCycle a x)

private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) : ℕ :=
 (_A p a).card

private lemma _k {α : Type*} [Fintype α] [DecidableEq α] {p : Perm α} {a x : α} :
   x ∈ _A p a↔p.SameCycle a x:=by
 classical
 simp [_A]

private lemma _bV {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
   a ∈ _A p a :=
 _k.mpr (SameCycle.refl p a)

private lemma _bu {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a b : α} (h : p.SameCycle a b) : _A p a=_A p b:=by
 ext x
 simp only [_k];exact ⟨fun hx => h.symm.trans hx,fun hx => h.trans hx⟩

private lemma _b2 {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a b : α} (h : ¬ p.SameCycle a b) : Disjoint (_A p a) (_A p b):=by
 rw [Finset.disjoint_left];intro x ha hb;exact h ((_k.mp ha).trans (_k.mp hb).symm)

private lemma _b4 {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a : α} (h : p a=a) : _A p a={a}:=by
 ext x
 simp only [_k,Finset.mem_singleton];exact ⟨fun hx => (hx.eq_of_left h).symm,fun hx => hx ▸ SameCycle.refl p a⟩

private lemma _ap {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a : α} (h : p a≠ a) : _A p a=(p.cycleOf a).support:=by
 classical
 ext x
 rw [_k,mem_support_cycleOf_iff];exact ⟨fun hx => ⟨hx,mem_support.mpr h⟩,fun ⟨hx,_⟩ => hx⟩

private lemma _bt {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
   0 < oL p a :=
 Finset.card_pos.mpr ⟨a,_bV p a⟩

private lemma _S {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
   oL p a=1↔p a=a:=by
 classical
 constructor
 · intro h1
   by_contra hne
   have hcyc : (p.cycleOf a).IsCycle:=isCycle_cycleOf p hne;have h2 : 2≤ (p.cycleOf a).support.card:=hcyc.two_le_card_support;rw [← _ap hne] at h2;change 2≤ oL p a at h2;omega
 · intro h;simp [oL,_b4 h]

private lemma _am {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a : α} (h : p a≠ a) : oL p a=(p.cycleOf a).support.card:=by
 simp [oL,_ap h]

private lemma _e {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a b : α} (h : p.SameCycle a b) : oL p a=oL p b:=by
 simp [oL,_bu h]

private lemma _at {d : ℕ} (p : Perm (Fin d)) : p.cycleType.sum≤ d:=by
 rw [sum_cycleType];simpa using Finset.card_le_univ p.support

private lemma _w {α : Type*} (p : Perm α) (x : α) : p (p⁻¹ x)=x :=
 p.apply_symm_apply x

private lemma _X {α : Type*} (p : Perm α) (x : α) : p⁻¹ (p x)=x :=
 p.symm_apply_apply x

private lemma _K {α : Type*} {p : Perm α} {a b : α} {k : ℕ}
   (hk : (p ^ k) a=b) : p.SameCycle a b :=
 ⟨(k : ℤ),by simpa [zpow_natCast] using hk⟩

private lemma _aj {α : Type*} (p : Perm α) (a b : α) :
   p⁻¹.SameCycle a b↔p.SameCycle a b :=
 ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
  fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩

private lemma _u {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   ∀ x : α,(swap a b * p).SameCycle a x↔p.SameCycle a x∨p.SameCycle b x:=by
 classical
 let q : Perm α := swap a b * p
 have hstep : ∀ u : α,∀ n : ℕ,(∀ k < n,(p ^ k) u≠ p⁻¹ a∧(p ^ k) u≠ p⁻¹ b) →
     (q ^ n) u=(p ^ n) u:=by
   intro u n
   induction n with
   | zero => intro _;rfl
   | succ n ih =>
     intro hr;have ihn : (q ^ n) u=(p ^ n) u:=ih (fun k hk => hr k (Nat.lt_succ_of_lt hk));rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ihn]
     have hna : p ((p ^ n) u)≠ a:=by
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_X p] at this;exact (hr n (Nat.lt_succ_self n)).1 this
     have hnb : p ((p ^ n) u)≠ b:=by
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_X p] at this;exact (hr n (Nat.lt_succ_self n)).2 this
     change swap a b (p ((p ^ n) u))=p ((p ^ n) u);exact swap_apply_of_ne_of_ne hna hnb
 have hqa : ∀ y,p.SameCycle a y→ q.SameCycle a y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have hex : ∃ n : ℕ,(p ^ n) a=y:=⟨m,hm⟩;let n:=Nat.find hex;have hn : (p ^ n) a=y:=Nat.find_spec hex
   have hr : ∀ k < n,(p ^ k) a≠ p⁻¹ a∧(p ^ k) a≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h
       have h1 : (p ^ (k+1)) a=a:=by rw [pow_succ',Perm.mul_apply,h,_w p]
       have hlt : n - (k+1) < n:=by omega
       have h2 : (p ^ (n - (k+1))) a=y:=by
         have h3 : (p ^ (n - (k+1))) ((p ^ (k+1)) a)=(p ^ n) a:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min hex hlt h2
     · intro h;apply hab
       have h1 : (p ^ (k+1)) a=b:=by rw [pow_succ',Perm.mul_apply,h,_w p]
       exact _K h1
   exact _K (by rw [hstep a n hr,hn])
 have hqab : q.SameCycle a b:=by
   have hp : p.SameCycle a (p⁻¹ a):=⟨-1,by simp⟩
   have h1 : q.SameCycle a (p⁻¹ a):=hqa (p⁻¹ a) hp
   have h2 : q (p⁻¹ a)=b:=by
     change swap a b (p (p⁻¹ a))=b;rw [_w p,swap_apply_left]
   exact h1.trans ⟨1,by simpa using h2⟩
 have hqb : ∀ y,p.SameCycle b y→ q.SameCycle b y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have hex : ∃ n : ℕ,(p ^ n) b=y:=⟨m,hm⟩;let n:=Nat.find hex;have hn : (p ^ n) b=y:=Nat.find_spec hex
   have hr : ∀ k < n,(p ^ k) b≠ p⁻¹ a∧(p ^ k) b≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h;apply hab
       have h1 : (p ^ (k+1)) b=a:=by rw [pow_succ',Perm.mul_apply,h,_w p]
       exact (_K h1).symm
     · intro h
       have h1 : (p ^ (k+1)) b=b:=by rw [pow_succ',Perm.mul_apply,h,_w p]
       have hlt : n - (k+1) < n:=by omega
       have h2 : (p ^ (n - (k+1))) b=y:=by
         have h3 : (p ^ (n - (k+1))) ((p ^ (k+1)) b)=(p ^ n) b:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min hex hlt h2
   exact _K (by rw [hstep b n hr,hn])
 have hclosed : ∀ u,(p.SameCycle a u∨p.SameCycle b u) →
     (p.SameCycle a (q u)∨p.SameCycle b (q u)):=by
   intro u hu;change p.SameCycle a (swap a b (p u))∨p.SameCycle b (swap a b (p u))
   by_cases h1 : p u=a
   · rw [h1,swap_apply_left];exact Or.inr (SameCycle.refl p b)
   · by_cases h2 : p u=b
     · rw [h2,swap_apply_right];exact Or.inl (SameCycle.refl p a)
     · rw [swap_apply_of_ne_of_ne h1 h2];rcases hu with ha | hb
       · exact Or.inl (sameCycle_apply_right.mpr ha)
       · exact Or.inr (sameCycle_apply_right.mpr hb)
 have hpow : ∀ n : ℕ,p.SameCycle a ((q ^ n) a)∨p.SameCycle b ((q ^ n) a):=by
   intro n
   induction n with
   | zero => exact Or.inl (SameCycle.refl p a)
   | succ n ih => rw [pow_succ',Perm.mul_apply];exact hclosed _ ih
 intro x;constructor
 · intro hx;obtain ⟨n,hn⟩:=hx.exists_nat_pow_eq;rw [← hn];exact hpow n
 · intro hx;rcases hx with ha | hb
   · exact hqa x ha
   · exact hqab.trans (hqb x hb)

private lemma _T {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   (swap a b * p).SameCycle x y↔p.SameCycle x y:=by
 have hfix : ∀ z,p.SameCycle x z→ (swap a b * p) z=p z:=by
   intro z hz;change swap a b (p z)=p z;apply swap_apply_of_ne_of_ne
   · intro h;exact ha (h ▸ sameCycle_apply_right.mpr hz).symm
   · intro h;exact hb (h ▸ sameCycle_apply_right.mpr hz).symm
 have hpow : ∀ k : ℕ,((swap a b * p) ^ k) x=(p ^ k) x:=by
   intro k
   induction k with
   | zero => rfl
   | succ k ih =>
     rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih];exact hfix _ (_K rfl)
 constructor
 · intro hq;obtain ⟨n,hn⟩:=hq.exists_nat_pow_eq;rw [hpow n] at hn;exact _K hn
 · intro hp;obtain ⟨n,hn⟩:=hp.exists_nat_pow_eq
   exact _K (by rw [hpow n,hn])

private lemma _z {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   ∀ x : α,(p * swap a b).SameCycle a x↔p.SameCycle a x∨p.SameCycle b x:=by
 intro x
 have hconj : p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [hconj]
 have h1 : (p * (swap a b * p) * p⁻¹).SameCycle a x ↔
     (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x):=by
   constructor
   · rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;have:=congrArg (fun z => p⁻¹ z) hk;rw [conj_zpow] at this;simpa using this
   · rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ a))=x;rw [hk,_w p]
 rw [h1]
 have hpa : (swap a b * p).SameCycle a (p⁻¹ a) :=
   (_u p hab (p⁻¹ a)).mpr (Or.inl ⟨-1,by simp⟩)
 have h2 : (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x)↔(swap a b * p).SameCycle a (p⁻¹ x) :=
   ⟨fun h => hpa.trans h,fun h => hpa.symm.trans h⟩
 rw [h2,_u p hab (p⁻¹ x)];simp [sameCycle_symm_apply_right]

private lemma _ar {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   (p * swap a b).SameCycle x y↔p.SameCycle x y:=by
 have hconj : p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [hconj]
 have h1 : (p * (swap a b * p) * p⁻¹).SameCycle x y ↔
     (swap a b * p).SameCycle (p⁻¹ x) (p⁻¹ y):=by
   constructor
   · rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;have:=congrArg (fun z => p⁻¹ z) hk;rw [conj_zpow] at this;simpa using this
   · rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ x))=y;rw [hk,_w p]
 rw [h1];have ha' : ¬ p.SameCycle a (p⁻¹ x):=fun h => ha (sameCycle_symm_apply_right.mp h);have hb' : ¬ p.SameCycle b (p⁻¹ x):=fun h => hb (sameCycle_symm_apply_right.mp h);rw [_T p ha' hb']
 exact ⟨fun h => by
     have:=sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
     simpa using this,
   fun h => sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩

private lemma _av {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (swap a b * p) a=oL p a+oL p b:=by
 have horb : _A (swap a b * p) a=_A p a ∪ _A p b:=by
   ext x
   simp only [_k,mem_union];exact _u p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_b2 hab)]

private lemma _B {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (p * swap a b) a=oL p a+oL p b:=by
 have horb : _A (p * swap a b) a=_A p a ∪ _A p b:=by
   ext x
   simp only [_k,mem_union];exact _z p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_b2 hab)]

private lemma _aa {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (swap a b * p) x=oL p x:=by
 have horb : _A (swap a b * p) x=_A p x:=by
   ext y
   simp only [_k];exact _T p ha hb
 simp [oL,horb]

private lemma _a1 {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (p * swap a b) x=oL p x:=by
 have horb : _A (p * swap a b) x=_A p x:=by
   ext y
   simp only [_k];exact _ar p ha hb
 simp [oL,horb]

private def _g {m : ℕ} (p : Perm (Fin m)) : Perm (Fin (m+1)) where
 toFun:=Fin.cases 0 (fun i => (p i).succ)
 invFun:=Fin.cases 0 (fun i => (p⁻¹ i).succ)
 left_inv:=Fin.cases rfl (fun i => by simp)
 right_inv:=Fin.cases rfl (fun i => by simp)

private lemma _p {m : ℕ} (p : Perm (Fin m)) : _g p 0=0:=rfl

private lemma _l {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
   _g p i.succ=(p i).succ:=rfl

private lemma _bI {m : ℕ} : _g (1 : Perm (Fin m))=1:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _b9 {m : ℕ} (p q : Perm (Fin m)) : _g (p * q)=_g p * _g q:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _bZ {m : ℕ} (p : Perm (Fin m)) (k : ℕ) :
   _g (p ^ k)=(_g p) ^ k:=by
 induction k with
 | zero => exact _bI
 | succ k ih => rw [pow_succ,pow_succ,_b9,ih]

private lemma _h {m : ℕ} (p : Perm (Fin m)) (i j : Fin m) :
   (_g p).SameCycle i.succ j.succ↔p.SameCycle i j:=by
 constructor
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;rw [← _bZ,_l] at hk;exact _K (Fin.succ_injective _ hk)
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq
   exact _K (by rw [← _bZ,_l,hk])

private lemma _b {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
   ¬ (_g p).SameCycle i.succ 0:=by
 intro h;have:=h.symm.eq_of_left (_p p);exact Fin.succ_ne_zero i this.symm

private lemma _a6 {m : ℕ} (p : Perm (Fin m)) (a b : Fin m) :
   (_g p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv : (_g p)⁻¹ = _g p⁻¹ := by
   apply Equiv.ext;intro v
   refine Fin.cases ?_ (fun i => ?_) v
   · rw [Perm.inv_eq_iff_eq];simp [_p]
   · rw [Perm.inv_eq_iff_eq];simp [_l]
 have hpow : ∀ n : ℤ,(_g p ^ n) a.succ=((p ^ n) a).succ:=by
   intro n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,
       _l,zpow_add,zpow_one,Perm.mul_apply]
   | pred n ih =>
     rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,
       hinv,_l,zpow_add,zpow_neg_one,Perm.mul_apply]
 constructor
 · rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [hpow] at hk;exact Fin.succ_injective _ hk
 · rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [hpow,hk]

private lemma _v {m : ℕ} (p : Perm (Fin m)) : oL (_g p) 0=1 :=
 (_S (_g p) 0).mpr (_p p)

private lemma _n {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
   oL (_g p) i.succ=oL p i:=by
 have hbij : _A (_g p) i.succ=(_A p i).image Fin.succ:=by
   ext x
   refine Fin.cases ?_ (fun j => ?_) x
   · simp [_k,_b]
   · simp only [_k,mem_image,_h,Fin.succ_inj];exact ⟨fun h => ⟨j,h,rfl⟩,fun ⟨k,hk,hkj⟩ => hkj ▸ hk⟩
 simp only [oL,hbij,Finset.card_image_of_injective _ (Fin.succ_injective m)]

private lemma _bX {m : ℕ} (p : Perm (Fin m)) :
   (_g p).cycleType=p.cycleType:=by
 let f : Fin m ≃ {x : Fin (m+1) // x≠ 0} :=
   { toFun:=fun i => ⟨i.succ,Fin.succ_ne_zero i⟩
     invFun:=fun x => x.1.pred x.2
     left_inv:=fun i => Fin.pred_succ i
     right_inv:=fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
 have h : _g p=p.extendDomain f:=by
   apply Equiv.ext;intro x
   refine Fin.cases ?_ (fun i => ?_) x
   · rw [_p]
     symm
     exact Equiv.Perm.extendDomain_apply_not_subtype p f (b:=(0 : Fin (m+1))) (by simp)
   · rw [_l]
     symm
     exact Equiv.Perm.extendDomain_apply_image p f i
 rw [h,Equiv.Perm.cycleType_extendDomain f]

private lemma _d {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
   (_g p * swap u.succ (0 : Fin (m+1))).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 let t : Perm (Fin (m+1)):=swap u.succ 0;let q : Perm (Fin (m+1)):=_g p * t
 have hq0 : q 0=(p u).succ:=by simp [q,t,_l]
 have hqu : q u.succ=0:=by simp [q,t,_p]
 have hqne : ∀ i : Fin m,i≠ u→ q i.succ=(p i).succ:=by
   intro i hi;have hne : i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);simp [q,t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero i),_l]
 have hstep : ∀ i : Fin m,q.SameCycle i.succ (p i).succ:=by
   intro i
   by_cases hi : i=u
   · rw [hi];refine ⟨(2 : ℕ),?_⟩;rw [zpow_natCast,sq,Perm.mul_apply,hqu,hq0]
   · exact ⟨1,by simp [hqne i hi]⟩
 constructor
 · intro h
   by_contra hne
   have hinv : ∀ v : Fin (m+1),
       (v=0→ p.SameCycle a u) →
       (∀ i : Fin m,v=i.succ→ p.SameCycle a i) →
       (q v=0→ p.SameCycle a u)∧(∀ j : Fin m,q v=j.succ→ p.SameCycle a j):=by
     intro v
     refine Fin.cases ?_ (fun i => ?_) v
     · intro h0 _;have hau : p.SameCycle a u:=h0 rfl;rw [hq0]
       exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
         fun j hj => by rw [← Fin.succ_injective _ hj];exact hau.trans ⟨1,rfl⟩⟩
     · intro _ hs;have hai : p.SameCycle a i:=hs i rfl
       by_cases hi : i=u
       · rw [hi,hqu];exact ⟨fun _ => hi ▸ hai,fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
       · rw [hqne i hi]
         exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
           fun j hj => by rw [← Fin.succ_injective _ hj];exact hai.trans ⟨1,rfl⟩⟩
   have hinv_back : ∀ v : Fin (m+1),
       (v=0→ p.SameCycle a u) →
       (∀ i : Fin m,v=i.succ→ p.SameCycle a i) →
       (q⁻¹ v=0→ p.SameCycle a u)∧(∀ j : Fin m,q⁻¹ v=j.succ→ p.SameCycle a j):=by
     have hqinv0 : q⁻¹ 0=u.succ:=by rw [Perm.inv_eq_iff_eq];exact hqu.symm
     have hqinvpu : q⁻¹ (p u).succ=0:=by rw [Perm.inv_eq_iff_eq];exact hq0.symm
     intro v
     refine Fin.cases ?_ (fun i => ?_) v
     · intro h0 _;rw [hqinv0]
       exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
         fun j hj => by rw [← Fin.succ_injective _ hj];exact h0 rfl⟩
     · intro _ hs;have hai : p.SameCycle a i:=hs i rfl
       by_cases hi : i=p u
       · subst hi;rw [hqinvpu]
         exact ⟨fun _ => hai.trans ⟨-1,by simp⟩,fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
       · have hne' : p⁻¹ i≠ u:=fun heq => hi (by rw [← heq];simp)
         have hqinv : q⁻¹ i.succ=(p⁻¹ i).succ:=by
           rw [Perm.inv_eq_iff_eq];rw [hqne (p⁻¹ i) hne'];simp
         rw [hqinv]
         exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
           fun j hj => by rw [← Fin.succ_injective _ hj];exact hai.trans ⟨-1,rfl⟩⟩
   rcases h with ⟨k,hk⟩
   have hpred : ∀ n : ℤ,
       ((q ^ n) a.succ=0→ p.SameCycle a u) ∧
       (∀ j : Fin m,(q ^ n) a.succ=j.succ→ p.SameCycle a j):=by
     intro n
     induction n using Int.induction_on with
     | zero =>
       simp only [zpow_zero,Perm.coe_one,id_eq]
       exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
         fun j hj => by rw [Fin.succ_injective _ hj]⟩
     | succ n ih =>
       rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply]
       exact hinv _ ih.1 ih.2
     | pred n ih =>
       rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply]
       exact hinv_back _ ih.1 ih.2
   exact hne ((hpred k).2 b hk)
 · rintro ⟨k,hk⟩
   have hpow : ∀ n : ℤ,q.SameCycle a.succ ((p ^ n) a).succ:=by
     intro n
     induction n using Int.induction_on with
     | zero => simpa using SameCycle.refl q a.succ
     | succ n ih =>
       rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply]
       exact ih.trans (hstep ((p ^ (n : ℤ)) a))
     | pred n ih =>
       rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply]
       have hs:=hstep (p⁻¹ ((p ^ (-(n : ℤ))) a));rw [_w] at hs;exact ih.trans hs.symm
   have:=hpow k
   rwa [hk] at this

private lemma _j {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
   (swap u.succ (0 : Fin (m+1)) * _g p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv_eq : (swap u.succ (0 : Fin (m+1)) * _g p)⁻¹ = _g p⁻¹ * swap u.succ 0:=by
   rw [mul_inv_rev,swap_inv]
   congr 1
 rw [← _aj,hinv_eq,_d,_aj]

private lemma _aF {d : ℕ} (p q : Perm (Fin d)) :
   fullCycleType (q * p * q⁻¹)=fullCycleType p:=by
 simp [fullCycleType]

private lemma _ah {d : ℕ} (p : Perm (Fin d)) :
   fullCycleType p⁻¹ = fullCycleType p:=by
 simp [fullCycleType]

private lemma _D {d d' : ℕ} (h : d=d') {a b c : Multiset ℕ}
   (hr : ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z : Perm (Fin d'),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 subst h;exact hr

private lemma _x {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z=1) :
   Transitive x y z ↔ ∀ i j : Fin d,∃ g ∈ Subgroup.closure ({y,z} : Set (Perm (Fin d))),g i=j:=by
 have heq : Subgroup.closure ({x,y,z} : Set (Perm (Fin d))) =
     Subgroup.closure ({y,z} : Set (Perm (Fin d))):=by
   apply le_antisymm
   · rw [Subgroup.closure_le];intro u hu;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu;rcases hu with rfl | rfl | rfl
     · have hx : u=(y * z)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hxyz)
       rw [hx]
       exact Subgroup.inv_mem _ (Subgroup.mul_mem _
         (subset_closure (by simp)) (subset_closure (by simp)))
     · exact subset_closure (by simp)
     · exact subset_closure (by simp)
   · exact Subgroup.closure_mono (by intro u hu;rcases hu with rfl | rfl <;> simp)
 change (∀ i j : Fin d,∃ g ∈ Subgroup.closure ({x,y,z} : Set (Perm (Fin d))),g i=j)↔_;rw [heq]

private lemma _Y {d : ℕ} {a b c : Multiset ℕ}
   (h : ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=c∧fullCycleType z=b ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,hx,hy,hz,hxyz,htr⟩
 refine ⟨x⁻¹,z⁻¹,y⁻¹,by rw [_ah,hx],by rw [_ah,hz],
   by rw [_ah,hy],?_,?_⟩
 · have h1 : y * z=x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz)
   have h2 : z⁻¹ * y⁻¹ = x:=by
     have:=congrArg Inv.inv h1;simpa [mul_inv_rev] using this
   rw [mul_assoc,h2,inv_mul_cancel]
 · intro i j;rcases htr i j with ⟨g,hg,hgj⟩;refine ⟨g,?_,hgj⟩
   have hsub : Subgroup.closure ({x,y,z} : Set (Perm (Fin d))) ≤
       Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹} : Set (Perm (Fin d))):=by
     rw [Subgroup.closure_le];intro u hu;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu;rcases hu with rfl | rfl | rfl
     · simpa using Subgroup.inv_mem _
         (subset_closure (by simp : u⁻¹ ∈ ({u⁻¹,z⁻¹,y⁻¹} : Set (Perm (Fin d)))))
     · simpa using Subgroup.inv_mem _
         (subset_closure (by simp : u⁻¹ ∈ ({x⁻¹,z⁻¹,u⁻¹} : Set (Perm (Fin d)))))
     · simpa using Subgroup.inv_mem _
         (subset_closure (by simp : u⁻¹ ∈ ({x⁻¹,u⁻¹,y⁻¹} : Set (Perm (Fin d)))))
   exact hsub hg

private lemma _a7 {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (swap a b * p)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 classical
 let q:=swap a b * p;have hne : a≠ b:=fun h => hab (h ▸ SameCycle.refl p a);let ca:=p.cycleOf a;let cb:=p.cycleOf b;let qa:=q.cycleOf a;let r:=p * ca⁻¹ * cb⁻¹
 have hca_inv : ∀ x,p.SameCycle a x→ ca⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1 : p.SameCycle a (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_w p]
 have hca_inv_not : ∀ x,¬ p.SameCycle a x→ ca⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hcb_inv : ∀ x,p.SameCycle b x→ cb⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1 : p.SameCycle b (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_w p]
 have hcb_inv_not : ∀ x,¬ p.SameCycle b x→ cb⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hdisj_ab : ca.Disjoint cb:=by
   intro x
   by_cases hx : p.SameCycle a x
   · right;exact cycleOf_apply_of_not_sameCycle (fun h => hab (hx.trans h.symm))
   · left;exact cycleOf_apply_of_not_sameCycle hx
 have hr_a : ∀ x,p.SameCycle a x→ r x=x:=by
   intro x hx;have hnb : ¬ p.SameCycle b x:=fun h => hab (hx.trans h.symm);change p (ca⁻¹ (cb⁻¹ x))=x;rw [hcb_inv_not x hnb,hca_inv x hx,_w p]
 have hr_b : ∀ x,p.SameCycle b x→ r x=x:=by
   intro x hx;have hna : ¬ p.SameCycle a x:=fun h => hab (h.trans hx.symm);have hna' : ¬ p.SameCycle a (p⁻¹ x):=fun h => hna (sameCycle_symm_apply_right.mp h);change p (ca⁻¹ (cb⁻¹ x))=x;rw [hcb_inv x hx,hca_inv_not (p⁻¹ x) hna',_w p]
 have hdisj_ra : r.Disjoint ca:=by
   intro x
   by_cases hx : p.SameCycle a x
   · exact Or.inl (hr_a x hx)
   · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
 have hdisj_rb : r.Disjoint cb:=by
   intro x
   by_cases hx : p.SameCycle b x
   · exact Or.inl (hr_b x hx)
   · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
 have hp_eq : p=ca * cb * r:=by
   have h1 : ca * cb=cb * ca:=hdisj_ab.commute;have h2 : r * ca=ca * r:=hdisj_ra.commute;have h3 : r * cb=cb * r:=hdisj_rb.commute;have h4 : ca * cb⁻¹ = cb⁻¹ * ca:=hdisj_ab.inv_right.commute
   calc p=p * (ca⁻¹ * ca) * (cb⁻¹ * cb):=by simp
     _=(p * ca⁻¹ * cb⁻¹) * cb * ca:=by
       calc p * (ca⁻¹ * ca) * (cb⁻¹ * cb)
         = p * ca⁻¹ * (ca * cb⁻¹) * cb:=by simp [mul_assoc]
         _=p * ca⁻¹ * (cb⁻¹ * ca) * cb:=by rw [h4]
         _=(p * ca⁻¹ * cb⁻¹) * (ca * cb):=by simp [mul_assoc]
         _=(p * ca⁻¹ * cb⁻¹) * (cb * ca):=by rw [h1]
         _=(p * ca⁻¹ * cb⁻¹) * cb * ca:=by simp [mul_assoc]
     _=r * cb * ca:=rfl
     _=cb * r * ca:=by rw [h3]
     _=cb * (r * ca):=by rw [mul_assoc]
     _=cb * (ca * r):=by rw [h2]
     _=(cb * ca) * r:=by rw [← mul_assoc]
     _=(ca * cb) * r:=by rw [h1]
 have horb_q : _A q a=_A p a ∪ _A p b:=by
   ext x
   simp only [_k,mem_union];exact _u p hab x
 have hqa_ne : q a≠ a:=by
   intro h;have hqab : q.SameCycle a b:=(_u p hab b).mpr (Or.inr (SameCycle.refl p b));exact hne (hqab.eq_of_left h)
 have hqa_cyc : qa.IsCycle:=isCycle_cycleOf q hqa_ne
 have hqa_card : qa.support.card=oL p a+oL p b:=by
   rw [← _ap hqa_ne,horb_q,
     Finset.card_union_of_disjoint (_b2 hab)]
   rfl
 have hdisj_qar : qa.Disjoint r:=by
   intro x
   by_cases hx : p.SameCycle a x∨p.SameCycle b x
   · rcases hx with ha | hb
     · exact Or.inr (hr_a x ha)
     · exact Or.inr (hr_b x hb)
   · left;exact cycleOf_apply_of_not_sameCycle (fun h => hx ((_u p hab x).mp h))
 have hq_eq : q=qa * r:=by
   apply Equiv.ext;intro x
   by_cases hx : p.SameCycle a x∨p.SameCycle b x
   · have hrx : r x=x:=by rcases hx with ha | hb;exact hr_a x ha;exact hr_b x hb
     have hqx : q.SameCycle a x:=(_u p hab x).mpr hx;change q x=qa (r x);rw [hrx,hqx.cycleOf_apply]
   · push Not at hx
     have hrx : r x=p x:=by
       change p (ca⁻¹ (cb⁻¹ x))=p x;rw [hcb_inv_not x hx.2,hca_inv_not x hx.1]
     have hnq : ¬ q.SameCycle a (p x):=fun h => by
       rcases (_u p hab (p x)).mp h with h1 | h2
       · exact hx.1 (sameCycle_apply_right.mp h1)
       · exact hx.2 (sameCycle_apply_right.mp h2)
     have hqapx : qa (p x)=p x:=cycleOf_apply_of_not_sameCycle hnq
     have hqx : q x=p x:=by
       change swap a b (p x)=p x;apply swap_apply_of_ne_of_ne
       · intro h;exact hx.1 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p a))
       · intro h;exact hx.2 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p b))
     change q x=qa (r x);rw [hrx,hqapx,hqx]
 have hq_ct : q.cycleType={oL p a+oL p b}+r.cycleType:=by
   rw [hq_eq,hdisj_qar.cycleType_mul,hqa_cyc.cycleType,hqa_card]
 have hp_ct : p.cycleType=ca.cycleType+cb.cycleType+r.cycleType:=by
   have hdisj_abr : (ca * cb).Disjoint r:=hdisj_ra.symm.mul_left hdisj_rb.symm;rw [hp_eq,hdisj_abr.cycleType_mul,hdisj_ab.cycleType_mul]
 have hunit : ∀ u : Fin d,
     (p.cycleOf u).cycleType+(if p u=u then {1} else 0)={oL p u} ∧
     (p.cycleOf u).cycleType.sum+(if p u=u then 1 else 0)=oL p u:=by
   intro u
   by_cases hu : p u=u
   · have h1 : p.cycleOf u=1:=(cycleOf_eq_one_iff p).mpr hu;have h2 : oL p u=1:=(_S p u).mpr hu;simp [hu,h1,h2]
   · have h1 : (p.cycleOf u).IsCycle:=isCycle_cycleOf p hu;have h2 : oL p u=(p.cycleOf u).support.card:=_am hu;simp [hu,h1.cycleType,h2]
 have hua:=hunit a;have hub:=hunit b;have hqle:=_at q;have hple:=_at p
 have hfix_cnt : (if p a=a then 1 else 0)+(if p b=b then 1 else 0) +
     (d - q.cycleType.sum)=d - p.cycleType.sum:=by
   have h1 : q.cycleType.sum=oL p a+oL p b+r.cycleType.sum:=by rw [hq_ct];simp
   have h2 : p.cycleType.sum=ca.cycleType.sum+cb.cycleType.sum+r.cycleType.sum:=by
     rw [hp_ct];simp [add_assoc]
   have h3 : ca.cycleType.sum+(if p a=a then 1 else 0)=oL p a:=hua.2;have h4 : cb.cycleType.sum+(if p b=b then 1 else 0)=oL p b:=hub.2;omega
 have hrep : Multiset.replicate (d - p.cycleType.sum) 1 =
     (if p a=a then {1} else 0)+(if p b=b then {1} else 0) +
     Multiset.replicate (d - q.cycleType.sum) 1:=by
   rw [← hfix_cnt,replicate_add,replicate_add]
   congr 1;congr 1
   · split_ifs <;> simp
   · split_ifs <;> simp
 change q.cycleType+Multiset.replicate (d - q.cycleType.sum) 1+{oL p a,oL p b} =
   p.cycleType+Multiset.replicate (d - p.cycleType.sum) 1+{oL p a+oL p b}
 rw [hrep,hq_ct,hp_ct];have hpair : ({oL p a,oL p b} : Multiset ℕ)={oL p a}+{oL p b}:=rfl;rw [hpair,← hua.1,← hub.1];simp only [ca,cb];abel

private lemma _J {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (p * swap a b)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 have h : p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [h,_aF];exact _a7 p hab

private lemma _C {m : ℕ} (p : Perm (Fin m)) :
   fullCycleType (_g p)=fullCycleType p+{1}:=by
 have hle:=_at p;simp only [fullCycleType,_bX]
 have hsub : m+1 - p.cycleType.sum=(m - p.cycleType.sum)+1:=by omega
 rw [hsub,replicate_add,Multiset.replicate_one,add_assoc]

private lemma _s {d : ℕ} (p : Perm (Fin d)) (m : ℕ) :
   m * (fullCycleType p).count m=(Finset.univ.filter (fun u : Fin d => oL p u=m)).card:=by
 classical
 rcases m with _ | _ | m'
 · rw [zero_mul,eq_comm,Finset.card_eq_zero,Finset.filter_eq_empty_iff];intro u _;exact (_bt p u).ne'
 · change 1 * (fullCycleType p).count 1=(Finset.univ.filter (fun u : Fin d => oL p u=1)).card
   have hct : (fullCycleType p).count 1=d - p.cycleType.sum:=by
     simp only [fullCycleType,count_add,count_replicate_self]
     have h0 : p.cycleType.count 1=0:=count_eq_zero.mpr (fun h => by
       have:=p.two_le_of_mem_cycleType h;omega)
     omega
   rw [one_mul,hct,Perm.sum_cycleType]
   have hfilt : Finset.univ.filter (fun u : Fin d => oL p u=1)=Finset.univ \ p.support:=by
     ext u;simp [_S,Perm.mem_support]
   rw [hfilt,Finset.card_sdiff,Finset.inter_univ,card_univ,Fintype.card_fin]
 · set k:=m'+2
   have hct : (fullCycleType p).count k=(p.cycleFactorsFinset.filter (fun c => c.support.card=k)).card:=by
     have hne1 : 1≠ k:=by omega
     simp only [fullCycleType,count_add,count_replicate,hne1,↓reduceIte,add_zero];rw [Perm.cycleType_def,_aJ];rfl
   rw [hct];let S:=p.cycleFactorsFinset.filter (fun c => c.support.card=k)
   have hbi : Finset.univ.filter (fun u : Fin d => oL p u=k)=S.biUnion (fun c => c.support):=by
     ext u
     simp only [Finset.mem_filter,mem_univ,true_and,Finset.mem_biUnion,S];constructor
     · intro ho
       have hu_ne : p u≠ u:=fun hfix => by rw [(_S p u).mpr hfix] at ho;omega
       have hcy : p.cycleOf u ∈ p.cycleFactorsFinset :=
         p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
       refine ⟨p.cycleOf u,⟨hcy,?_⟩,?_⟩
       · rw [← _am hu_ne];exact ho
       · rw [Perm.mem_support,Perm.cycleOf_apply_self];exact hu_ne
     · rintro ⟨c,⟨hc_mem,hc_card⟩,hu_in⟩
       have hcu : c u=p u:=(p.mem_cycleFactorsFinset_iff.mp hc_mem).2 u hu_in
       have hu_ne : p u≠ u:=by rw [← hcu];exact Perm.mem_support.mp hu_in
       have hc_eq : p.cycleOf u=c:=by
         have h1 : p.cycleOf u ∈ p.cycleFactorsFinset :=
           p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
         by_contra hne
         have hd:=p.cycleFactorsFinset_pairwise_disjoint h1 hc_mem hne u;rcases hd with h0 | h0
         · rw [Perm.cycleOf_apply_self] at h0;exact hu_ne h0
         · exact Perm.mem_support.mp hu_in h0
       rw [_am hu_ne,hc_eq,hc_card]
   rw [hbi,Finset.card_biUnion]
   · calc k * S.card = ∑ _c ∈ S,k:=by rw [Finset.sum_const,smul_eq_mul,mul_comm]
       _ = ∑ c ∈ S,c.support.card:=Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2.symm)
   · intro c1 hc1 c2 hc2 hne;have hd:=p.cycleFactorsFinset_pairwise_disjoint (Finset.mem_filter.mp hc1).1 (Finset.mem_filter.mp hc2).1 hne;exact hd.disjoint_support

private lemma _i {d m : ℕ} {p : Perm (Fin d)}
   (hm : m ∈ fullCycleType p) : ∃ u : Fin d,oL p u=m:=by
 classical
 have hpos : 0 < (fullCycleType p).count m:=count_pos.mpr hm
 have hm_pos : 0 < m:=by
   by_contra h0
   have hm0 : m=0:=by omega
   subst hm0;simp only [fullCycleType,mem_add,Multiset.mem_replicate] at hm;rcases hm with h | ⟨_,h⟩
   · have:=p.two_le_of_mem_cycleType h;omega
   · omega
 have hcard : 0 < (Finset.univ.filter (fun u : Fin d => oL p u=m)).card:=by
   rw [← _s];exact Nat.mul_pos hm_pos hpos
 rcases Finset.card_pos.mp hcard with ⟨u,hu⟩;exact ⟨u,(Finset.mem_filter.mp hu).2⟩

private lemma _H {d : ℕ} (p : Perm (Fin d)) (u : Fin d) :
   oL p u ∈ fullCycleType p:=by
 classical
 rw [← count_pos];have h1:=_s p (oL p u)
 have hmem : u ∈ Finset.univ.filter (fun v : Fin d => oL p v=oL p u):=by simp
 have hpos : 0 < (Finset.univ.filter (fun v : Fin d => oL p v=oL p u)).card :=
   Finset.card_pos.mpr ⟨u,hmem⟩
 rw [← h1] at hpos;exact Nat.pos_of_mul_pos_left hpos

private lemma _c2 {d : ℕ} {a : Multiset ℕ} (ha : Branch d a)
   (hr2 : (a.filter (2≤ ·)).card=2) :
   ∃ p q : ℕ,2≤ p∧p≤ q∧a=p::ₘq::ₘMultiset.replicate (a.count 1) 1:=by
 have hne : a.filter (2≤ ·)≠ 0:=Multiset.card_pos.mp (by omega)
 rcases _L hne with ⟨p,hp_f,hp_le⟩
 have her_card : ((a.filter (2≤ ·)).erase p).card=1:=by
   rw [Multiset.card_erase_of_mem hp_f,hr2];rfl
 rcases card_eq_one.mp her_card with ⟨q,hq_er⟩
 have hfilt_eq : a.filter (2≤ ·)=p::ₘ{q}:=by
   rw [← cons_erase hp_f,hq_er]
 have hq_f : q ∈ a.filter (2≤ ·):=by rw [hfilt_eq];simp
 have ha_lt2 : a.filter (fun x => ¬ 2≤ x)=Multiset.replicate (a.count 1) 1:=by
   ext x;rw [Multiset.count_filter,count_replicate]
   by_cases hx1 : x=1
   · subst hx1;simp
   · simp only [if_neg (Ne.symm hx1)]
     split_ifs with h
     · rfl
     · exact count_eq_zero.mpr (fun hm => by have:=ha.1 x hm;omega)
 refine ⟨p,q,(Multiset.mem_filter.mp hp_f).2,hp_le q hq_f,?_⟩;have h1:=Multiset.filter_add_not (2≤ ·) a;rw [hfilt_eq,ha_lt2] at h1
 conv_lhs => rw [← h1]
 simp only [← singleton_add];abel

private lemma _aL {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z=1)
   (htr : Transitive x y z) (u : Fin m) :
   let t:=swap u.succ (0 : Fin (m+1));let ty:=swap (y u).succ (0 : Fin (m+1));let x':=_g x * ty;let y':=_g y * t;let z':=_g z
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1} ∧
   fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1} ∧
   fullCycleType z'=fullCycleType z+{1} ∧
   oL y' 0=oL y u+1∧oL z' 0=1∧y'.SameCycle u.succ 0 ∧
   (∀ e : Fin m,¬ y.SameCycle u e→ oL y' e.succ=oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
   (∀ e : Fin m,y.SameCycle u e→ oL y' e.succ=oL y e+1∧y'.SameCycle u.succ e.succ) ∧
   (∀ e : Fin m,oL z' e.succ=oL z e∧(∀ f : Fin m,z'.SameCycle e.succ f.succ↔z.SameCycle e f)):=by
 intro t ty x' y' z'
 have hty_conj : _g y * t=ty * _g y:=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   · simp [t,ty,_p,_l]
   · by_cases hi : i=u
     · subst hi;simp [t,ty,_p,_l]
     · have hne1 : i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);have hne2 : (y i).succ≠ (y u).succ:=fun h => hi (y.injective (Fin.succ_injective _ h))
       simp [t,ty,_l,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
         swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
 have hmul : x' * y' * z'=1:=by
   calc x' * y' * z'=_g x * ty * (_g y * t) * _g z:=rfl
     _=_g x * ty * (ty * _g y) * _g z:=by rw [hty_conj]
     _=_g x * (ty * ty) * _g y * _g z:=by group
     _=_g x * _g y * _g z:=by simp [ty]
     _=_g (x * y * z):=by rw [← _b9,← _b9]
     _=1:=by rw [hxyz,_bI]
 have htr' : Transitive x' y' z':=by
   rw [_x hmul];have htr_yz:=(_x hxyz).mp htr;let G:=Subgroup.closure ({y',z'} : Set (Perm (Fin (m+1))))
   have hy' : y' ∈ G:=subset_closure (by simp)
   have hz' : z' ∈ G:=subset_closure (by simp)
   have h0y : y' 0=(y u).succ:=by simp [y',t,_l]
   have hstep : ∀ a : Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,⟨z',hz',rfl⟩⟩
     by_cases hau : a=u
     · subst hau
       exact ⟨y' * y',G.mul_mem hy' hy',by simp [y',t,_p,_l]⟩
     · have hne : a.succ≠ u.succ:=fun h => hau (Fin.succ_injective _ h)
       exact ⟨y',hy',by simp [y',t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a),_l]⟩
   have hlift : ∀ g0 ∈ Subgroup.closure ({y,z} : Set (Perm (Fin m))),
       ∀ a : Fin m,∃ g ∈ G,g a.succ=(g0 a).succ:=by
     intro g0 hg0
     induction hg0 using closure_induction with
     | mem s hs =>
       intro a;rcases hs with rfl | rfl
       · exact (hstep a).1
       · exact (hstep a).2
     | one => intro a;exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro a;rcases ih2 a with ⟨g2,hg2,h2⟩;rcases ih1 (f2 a) with ⟨g1,hg1,h1⟩
       exact ⟨g1 * g2,G.mul_mem hg1 hg2,by simp [h2,h1]⟩
     | inv f _ ih =>
       intro a;rcases ih (f⁻¹ a) with ⟨g,hg,h⟩;refine ⟨g⁻¹,G.inv_mem hg,?_⟩
       have h' : g (f⁻¹ a).succ=a.succ:=by simpa using h
       rw [← h',_X g]
   have hreach0 : ∀ i : Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz (y u) i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 (y u) with ⟨g,hg,hgg⟩
     exact ⟨g * y',G.mul_mem hg hy',by simp [h0y,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hnx : ¬ (_g x).SameCycle (y u).succ 0:=_b x (y u);have hny : ¬ (_g y).SameCycle u.succ 0:=_b y u
 have hfx : fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}:=by
   have h:=_J (_g x) hnx;rw [_C,_n,_v] at h;have hpair : ({oL x (y u),1} : Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [hpair] at h;simpa [x',ty,add_assoc,add_comm,add_left_comm] using h
 have hfy : fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by
   have h:=_J (_g y) hny;rw [_C,_n,_v] at h;have hpair : ({oL y u,1} : Multiset ℕ)={oL y u}+{1}:=rfl;rw [hpair] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have hfz : fullCycleType z'=fullCycleType z+{1}:=_C z
 have hy_sc0 : y'.SameCycle u.succ 0 :=
   (_z (_g y) hny 0).mpr (Or.inr (SameCycle.refl _ 0))
 have hoL_y0 : oL y' 0=oL y u+1:=by
   rw [← _e hy_sc0,_B (_g y) hny,_n,_v]
 have hoL_z0 : oL z' 0=1:=_v z;refine ⟨hmul,htr',hfx,hfy,hfz,hoL_y0,hoL_z0,hy_sc0,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_g y).SameCycle u.succ e.succ:=fun h =>
     hne ((_h y u e).mp h)
   have h2 : ¬ (_g y).SameCycle (0 : Fin (m+1)) e.succ:=fun h =>
     _b y e h.symm
   refine ⟨by rw [_a1 (_g y) h1 h2,_n],fun hsc => ?_⟩
   rcases (_z (_g y) hny e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1 : (_g y).SameCycle u.succ e.succ:=(_h y u e).mpr hse
   have hsc : y'.SameCycle u.succ e.succ :=
     (_z (_g y) hny e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _e hsc,_B (_g y) hny,_n,_v,
     _e hse]
 · intro e;exact ⟨_n z e,fun f => _h z e f⟩

private lemma _bC {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z=1)
   (htr : Transitive x y z) (u : Fin m) :
   let t:=swap u.succ (0 : Fin (m+1));let ty:=swap (y u).succ (0 : Fin (m+1));let x':=_g x * ty;let y':=_g y;let z':=t * _g z
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1} ∧
   fullCycleType y'=fullCycleType y+{1} ∧
   fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} ∧
   oL y' 0=1∧oL z' 0=oL z u+1∧z'.SameCycle u.succ 0 ∧
   (∀ e : Fin m,¬ z.SameCycle u e→ oL z' e.succ=oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
   (∀ e : Fin m,z.SameCycle u e→ oL z' e.succ=oL z e+1∧z'.SameCycle u.succ e.succ) ∧
   (∀ e : Fin m,oL y' e.succ=oL y e∧(∀ f : Fin m,y'.SameCycle e.succ f.succ↔y.SameCycle e f)):=by
 intro t ty x' y' z'
 have hty_conj : ty * _g y=_g y * t:=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   · simp [t,ty,_p,_l]
   · by_cases hi : i=u
     · subst hi;simp [t,ty,_p,_l]
     · have hne1 : i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);have hne2 : (y i).succ≠ (y u).succ:=fun h => hi (y.injective (Fin.succ_injective _ h))
       simp [t,ty,_l,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
         swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
 have hmul : x' * y' * z'=1:=by
   calc x' * y' * z'=_g x * (ty * _g y) * (t * _g z):=by simp [x',y',z',mul_assoc]
     _=_g x * (_g y * t) * (t * _g z):=by rw [hty_conj]
     _=_g x * _g y * (t * t) * _g z:=by group
     _=_g x * _g y * _g z:=by simp [t]
     _=_g (x * y * z):=by rw [← _b9,← _b9]
     _=1:=by rw [hxyz,_bI]
 have htr' : Transitive x' y' z':=by
   rw [_x hmul];have htr_yz:=(_x hxyz).mp htr;let G:=Subgroup.closure ({y',z'} : Set (Perm (Fin (m+1))))
   have hy' : y' ∈ G:=subset_closure (by simp)
   have hz' : z' ∈ G:=subset_closure (by simp)
   have h0u : z' 0=u.succ:=by simp [z',t,_p]
   have hstep : ∀ a : Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨⟨y',hy',rfl⟩,?_⟩
     by_cases haz : z a=u
     · exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_l,_p,haz]⟩
     · have hne : (z a).succ≠ u.succ:=fun h => haz (Fin.succ_injective _ h)
       exact ⟨z',hz',by simp [z',t,_l,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (z a))]⟩
   have hlift : ∀ g0 ∈ Subgroup.closure ({y,z} : Set (Perm (Fin m))),
       ∀ a : Fin m,∃ g ∈ G,g a.succ=(g0 a).succ:=by
     intro g0 hg0
     induction hg0 using closure_induction with
     | mem s hs =>
       intro a;rcases hs with rfl | rfl
       · exact (hstep a).1
       · exact (hstep a).2
     | one => intro a;exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro a;rcases ih2 a with ⟨g2,hg2,h2⟩;rcases ih1 (f2 a) with ⟨g1,hg1,h1⟩
       exact ⟨g1 * g2,G.mul_mem hg1 hg2,by simp [h2,h1]⟩
     | inv f _ ih =>
       intro a;rcases ih (f⁻¹ a) with ⟨g,hg,h⟩;refine ⟨g⁻¹,G.inv_mem hg,?_⟩
       have h' : g (f⁻¹ a).succ=a.succ:=by simpa using h
       rw [← h',_X g]
   have hreach0 : ∀ i : Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * z',G.mul_mem hg hz',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hnx : ¬ (_g x).SameCycle (y u).succ 0:=_b x (y u);have hnz : ¬ (_g z).SameCycle u.succ 0:=_b z u
 have hfx : fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}:=by
   have h:=_J (_g x) hnx;rw [_C,_n,_v] at h;have hpair : ({oL x (y u),1} : Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [hpair] at h;simpa [x',ty,add_assoc,add_comm,add_left_comm] using h
 have hfy : fullCycleType y'=fullCycleType y+{1}:=_C y
 have hfz : fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_a7 (_g z) hnz;rw [_C,_n,_v] at h;have hpair : ({oL z u,1} : Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 have hz_sc0 : z'.SameCycle u.succ 0 :=
   (_u (_g z) hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
 have hoL_y0 : oL y' 0=1:=_v y
 have hoL_z0 : oL z' 0=oL z u+1:=by
   rw [← _e hz_sc0,_av (_g z) hnz,_n,_v]
 refine ⟨hmul,htr',hfx,hfy,hfz,hoL_y0,hoL_z0,hz_sc0,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_g z).SameCycle u.succ e.succ:=fun h =>
     hne ((_h z u e).mp h)
   have h2 : ¬ (_g z).SameCycle (0 : Fin (m+1)) e.succ:=fun h =>
     _b z e h.symm
   refine ⟨by rw [_aa (_g z) h1 h2,_n],fun hsc => ?_⟩
   rcases (_u (_g z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1 : (_g z).SameCycle u.succ e.succ:=(_h z u e).mpr hse
   have hsc : z'.SameCycle u.succ e.succ :=
     (_u (_g z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _e hsc,_av (_g z) hnz,_n,_v,
     _e hse]
 · intro e;exact ⟨_n y e,fun f => _h y e f⟩

private lemma _aK {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z=1)
   (htr : Transitive x y z) (u : Fin m) :
   let t:=swap u.succ (0 : Fin (m+1));let x':=t * _g x * t;let y':=t * _g y;let z':=_g z * t
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'=fullCycleType x+{1} ∧
   fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1} ∧
   fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} ∧
   (∀ e : Fin m,¬ y.SameCycle u e→ oL y' e.succ=oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
   (∀ e : Fin m,y.SameCycle u e→ oL y' e.succ=oL y e+1∧y'.SameCycle u.succ e.succ) ∧
   (∀ e : Fin m,¬ z.SameCycle u e→ oL z' e.succ=oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
   (∀ e : Fin m,z.SameCycle u e→ oL z' e.succ=oL z e+1∧z'.SameCycle u.succ e.succ):=by
 intro t x' y' z'
 have hmul : x' * y' * z'=1:=by
   calc x' * y' * z'=t * _g x * (t * t) * _g y * _g z * t:=by
         simp only [x',y',z',mul_assoc]
     _=t * (_g x * _g y * _g z) * t:=by simp [t,mul_assoc]
     _=t * _g (x * y * z) * t:=by rw [← _b9,← _b9]
     _=1:=by rw [hxyz,_bI,mul_one];simp [t]
 have htr' : Transitive x' y' z':=by
   rw [_x hmul];have htr_yz:=(_x hxyz).mp htr;let G:=Subgroup.closure ({y',z'} : Set (Perm (Fin (m+1))))
   have hy' : y' ∈ G:=subset_closure (by simp)
   have hz' : z' ∈ G:=subset_closure (by simp)
   have h0u : y' 0=u.succ:=by simp [y',t,_p]
   have hstep : ∀ a : Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,?_⟩
     · by_cases hay : y a=u
       · exact ⟨y' * y',G.mul_mem hy' hy',by simp [y',t,_l,_p,hay]⟩
       · have hne : (y a).succ≠ u.succ:=fun h => hay (Fin.succ_injective _ h)
         exact ⟨y',hy',by simp [y',t,_l,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (y a))]⟩
     · by_cases hau : a=u
       · subst hau
         exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_p,_l]⟩
       · have hne : a.succ≠ u.succ:=fun h => hau (Fin.succ_injective _ h)
         exact ⟨z',hz',by simp [z',t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a),_l]⟩
   have hlift : ∀ g0 ∈ Subgroup.closure ({y,z} : Set (Perm (Fin m))),
       ∀ a : Fin m,∃ g ∈ G,g a.succ=(g0 a).succ:=by
     intro g0 hg0
     induction hg0 using closure_induction with
     | mem s hs =>
       intro a;rcases hs with rfl | rfl
       · exact (hstep a).1
       · exact (hstep a).2
     | one => intro a;exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro a;rcases ih2 a with ⟨g2,hg2,h2⟩;rcases ih1 (f2 a) with ⟨g1,hg1,h1⟩
       exact ⟨g1 * g2,G.mul_mem hg1 hg2,by simp [h2,h1]⟩
     | inv f _ ih =>
       intro a;rcases ih (f⁻¹ a) with ⟨g,hg,h⟩;refine ⟨g⁻¹,G.inv_mem hg,?_⟩
       have h' : g (f⁻¹ a).succ=a.succ:=by simpa using h
       rw [← h',_X g]
   have hreach0 : ∀ i : Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * y',G.mul_mem hg hy',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hny : ¬ (_g y).SameCycle u.succ 0:=_b y u;have hnz : ¬ (_g z).SameCycle u.succ 0:=_b z u
 have hfx : fullCycleType x'=fullCycleType x+{1}:=by
   have htinv : t=t⁻¹ := by simp [t]
   rw [show x'=t * _g x * t⁻¹ by rw [← htinv],_aF,_C]
 have hfy : fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by
   have h:=_a7 (_g y) hny;rw [_C,_n,_v] at h;have hpair : ({oL y u,1} : Multiset ℕ)={oL y u}+{1}:=rfl;rw [hpair] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have hfz : fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_J (_g z) hnz;rw [_C,_n,_v] at h;have hpair : ({oL z u,1} : Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 refine ⟨hmul,htr',hfx,hfy,hfz,?_,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_g y).SameCycle u.succ e.succ:=fun h =>
     hne ((_h y u e).mp h)
   have h2 : ¬ (_g y).SameCycle (0 : Fin (m+1)) e.succ:=fun h =>
     _b y e h.symm
   refine ⟨by rw [_aa (_g y) h1 h2,_n],fun hsc => ?_⟩
   rcases (_u (_g y) hny e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1 : (_g y).SameCycle u.succ e.succ:=(_h y u e).mpr hse
   have hsc : y'.SameCycle u.succ e.succ :=
     (_u (_g y) hny e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _e hsc,_av (_g y) hny,_n,_v,
     _e hse]
 · intro e hne
   have h1 : ¬ (_g z).SameCycle u.succ e.succ:=fun h =>
     hne ((_h z u e).mp h)
   have h2 : ¬ (_g z).SameCycle (0 : Fin (m+1)) e.succ:=fun h =>
     _b z e h.symm
   refine ⟨by rw [_a1 (_g z) h1 h2,_n],fun hsc => ?_⟩
   rcases (_z (_g z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1 : (_g z).SameCycle u.succ e.succ:=(_h z u e).mpr hse
   have hsc : z'.SameCycle u.succ e.succ :=
     (_z (_g z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _e hsc,_B (_g z) hnz,_n,_v,
     _e hse]

private def _F (d : ℕ) (b c : Multiset ℕ) : Prop :=
 ∃ (x y z : Perm (Fin d)) (g : Fin d),
   x * y * z=1∧Transitive x y z ∧
   oL x g=b.card+c.card - 1 ∧
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   (∀ u : Fin d,∃ w : Fin d,y.SameCycle u w∧x.SameCycle g (y w)) ∧
   (∀ u : Fin d,∃ w : Fin d,z.SameCycle u w∧x.SameCycle g (y w))

private lemma _a9 {d d' : ℕ} (h : d=d') {b c : Multiset ℕ}
   (ht : _F d b c) : _F d' b c:=by
 subst h;exact ht

private lemma _ae {d : ℕ} {b c : Multiset ℕ}
   (ht : _F d b c) : _F d c b:=by
 rcases ht with ⟨x,y,z,g,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1:=by
   calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
     _=(x⁻¹ * (x * y * z) * x)⁻¹ := by group
     _=1:=by rw [hxyz];group
 have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
   have hsub : Subgroup.closure ({x,y,z} : Set (Perm (Fin d))) ≤
       Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹} : Set (Perm (Fin d))):=by
     rw [Subgroup.closure_le];intro s hs;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs;rcases hs with hs | hs | hs <;> rw [hs]
     · exact inv_inv x ▸ Subgroup.inv_mem _ (subset_closure (by simp))
     · exact inv_inv y ▸ Subgroup.inv_mem _ (subset_closure (by simp))
     · exact inv_inv z ▸ Subgroup.inv_mem _ (subset_closure (by simp))
   intro i j;rcases htr i j with ⟨p,hp,hij⟩;exact ⟨p,hsub hp,hij⟩
 have hzi : z⁻¹ = x * y:=by
   calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz,one_mul]
     _=x * y:=by group
 have hface_iff : ∀ w : Fin d,x⁻¹.SameCycle g (z⁻¹ w)↔x.SameCycle g (y w):=by
   intro w;rw [_aj,hzi,Perm.mul_apply]
   exact ⟨fun h => h.trans ⟨-1,by simp⟩,fun h => h.trans ⟨1,rfl⟩⟩
 have hgoL_inv : oL x⁻¹ g=oL x g:=by
   simp only [oL];congr 1;ext v;simp only [_k];exact _aj x g v
 refine ⟨x⁻¹,z⁻¹,y⁻¹,g,hxyz',htr',?_,?_,?_,?_,?_,?_⟩
 · rw [hgoL_inv,hgoL,add_comm]
 · rw [_ah,hfx,add_comm]
 · rw [_ah,hfz]
 · rw [_ah,hfy]
 · intro u;rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_aj z u w).mpr hw1,(hface_iff w).mpr hw2⟩
 · intro u;rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_aj y u w).mpr hw1,(hface_iff w).mpr hw2⟩

private lemma _bF : _F 1 {1} {1}:=by
 refine ⟨1,1,1,0,by simp,fun i j => ⟨1,Subgroup.one_mem _,Subsingleton.elim _ _⟩,
   ?_,?_,?_,?_,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩⟩
 · simp [oL,_b4 (rfl : (1 : Perm (Fin 1)) 0=0)]
 · simp [fullCycleType]
 · simp [fullCycleType]
 · simp [fullCycleType]

private lemma _bG (r : ℕ) :
   ∀ {d k s1 s2 : ℕ} {b c : Multiset ℕ},
   k≤ d →
   (∃ (x y z : Perm (Fin d)) (g u : Fin d),
     x * y * z=1∧Transitive x y z ∧
     oL x g=k ∧
     fullCycleType x=k::ₘMultiset.replicate (d - k) 1 ∧
     fullCycleType y=s1::ₘb∧fullCycleType z=s2::ₘc ∧
     oL y u=s1∧oL z u=s2 ∧
     (∀ v : Fin d,∃ w : Fin d,y.SameCycle v w∧x.SameCycle g (y w)) ∧
     (∀ v : Fin d,∃ w : Fin d,z.SameCycle v w∧x.SameCycle g (y w))) →
   ∃ (x y z : Perm (Fin (d+r))) (g u : Fin (d+r)),
     x * y * z=1∧Transitive x y z ∧
     oL x g=k ∧
     fullCycleType x=k::ₘMultiset.replicate (d+r - k) 1 ∧
     fullCycleType y=(s1+r)::ₘb∧fullCycleType z=(s2+r)::ₘc ∧
     oL y u=s1+r∧oL z u=s2+r ∧
     (∀ v : Fin (d+r),∃ w : Fin (d+r),y.SameCycle v w∧x.SameCycle g (y w)) ∧
     (∀ v : Fin (d+r),∃ w : Fin (d+r),z.SameCycle v w∧x.SameCycle g (y w)):=by
 induction r with
 | zero => intro d k s1 s2 b c _ h;simpa using h
 | succ r ih =>
   intro d k s1 s2 b c hk h0;rcases ih hk h0 with ⟨x,y,z,g,u,hxyz,htr,hgoL,hfx,hfy,hfz,hyu,hzu,hyf,hzf⟩;rcases _aK hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',_,hy_sc,_,hz_sc⟩;let t:=swap u.succ (0 : Fin (d+r+1));let x':=t * _g x * t;let y':=t * _g y;let z':=_g z * t;let g':=t g.succ
   have hsc_x' : ∀ a b : Fin (d+r+1),x'.SameCycle a b↔(_g x).SameCycle (t a) (t b):=by
     intro a b
     have hconj : x'=t * _g x * t⁻¹ := by simp [x',t]
     rw [hconj];constructor
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1 : (t * _g x * t⁻¹) ^ n=t * (_g x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply] at hn;have h2:=congrArg t hn
       have hti : t⁻¹ a=t a:=by simp [t]
       rw [hti] at h2;simpa [t] using h2
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1 : (t * _g x * t⁻¹) ^ n=t * (_g x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply]
       have hti : t⁻¹ a=t a:=by simp [t]
       rw [hti,hn];simp [t]
   have hgoL' : oL x' g'=k:=by
     have hcard : (_A x' g').card=(_A (_g x) g.succ).card:=by
       refine card_bij (fun a _ => t a) ?_ ?_ ?_
       · intro a ha;rw [_k] at ha ⊢;rw [hsc_x'] at ha;simpa [g',t] using ha
       · intro a1 _ a2 _ h;exact t.injective h
       · intro b hb;rw [_k] at hb
         refine ⟨t b,?_,by simp [t]⟩
         rw [_k,hsc_x'];simpa [g',t] using hb
     rw [oL,hcard,← oL,_n,hgoL]
   have hfx'' : fullCycleType x'=k::ₘMultiset.replicate (d+(r+1) - k) 1:=by
     change fullCycleType (t * _g x * t)=_;rw [hfx',hfx]
     have hrep : Multiset.replicate (d+r - k) 1+{1}=Multiset.replicate (d+(r+1) - k) 1:=by
       rw [add_comm,singleton_add,← Multiset.replicate_succ];congr 1;omega
     rw [cons_add,hrep]
   have hfy'' : fullCycleType y'=(s1+(r+1))::ₘb:=by
     rw [hfy,hyu] at hfy'
     have h1 : fullCycleType y'+{s1+r}=(s1+(r+1))::ₘb+{s1+r}:=by
       rw [hfy',show s1+r+1=s1+(r+1) by omega]
       simp only [← singleton_add];abel
     exact add_right_cancel h1
   have hfz'' : fullCycleType z'=(s2+(r+1))::ₘc:=by
     rw [hfz,hzu] at hfz'
     have h1 : fullCycleType z'+{s2+r}=(s2+(r+1))::ₘc+{s2+r}:=by
       rw [hfz',show s2+r+1=s2+(r+1) by omega]
       simp only [← singleton_add];abel
     exact add_right_cancel h1
   have hy_face_lift : ∀ e : Fin (d+r),x.SameCycle g (y e)→ x'.SameCycle g' (y' e.succ):=by
     intro e he;rw [hsc_x']
     have h1 : t g'=g.succ:=by simp [g',t]
     have h2 : t (y' e.succ)=(y e).succ:=by simp [y',t,_l]
     rw [h1,h2,_a6];exact he
   have h0_y : y'.SameCycle 0 u.succ:=⟨1,by simp [y',t,_p]⟩
   have h0_z : z'.SameCycle u.succ 0:=⟨1,by simp [z',t,_p]⟩
   refine ⟨x',y',z',g',u.succ,hxyz',htr',hgoL',hfx'',hfy'',hfz'',
     by rw [(hy_sc u (SameCycle.refl _ _)).1,hyu];omega,
     by rw [(hz_sc u (SameCycle.refl _ _)).1,hzu];omega,?_,?_⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_y.trans ((_j y u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hyf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_j y u e w).mpr hw1,hy_face_lift w hw2⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_z.symm.trans ((_d z u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hzf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_d z u e w).mpr hw1,hy_face_lift w hw2⟩

private lemma _P {d m y0 : ℕ} {b c : Multiset ℕ}
   (hm : 1≤ m) (hmy : m < y0) (hk_le : b.card+c.card≤ d)
   (ht : _F d b ((y0 - m)::ₘc)) :
   _F (d+m) (m::ₘb) (y0::ₘc):=by
 rcases ht with ⟨x,y,z,g,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 have hmem : y0 - m ∈ fullCycleType z:=by rw [hfz];exact mem_cons_self _ _
 rcases _i hmem with ⟨u0,hu0⟩;rcases hzf u0 with ⟨u,hu_sc,hu_face⟩
 have hu_oL : oL z u=y0 - m:=by rw [← _e hu_sc,hu0]
 have hxu_oL : oL x (y u)=b.card+((y0 - m)::ₘc).card - 1:=by
   rw [← _e hu_face,hgoL]
 rcases _bC hxyz htr u with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,hy0,hz0,hz_sc0,_,_,hy_sc1⟩;let x1:=_g x * swap (y u).succ (0 : Fin (d+1));let y1:=_g y;let z1:=swap u.succ (0 : Fin (d+1)) * _g z;let g1 : Fin (d+1):=g.succ
 have hk_eq : b.card+((y0 - m)::ₘc).card - 1=b.card+c.card:=by simp
 have hgoL1 : oL x1 g1=b.card+c.card+1:=by
   have hsc_gu : x1.SameCycle g1 (y u).succ:=(_d x (y u) g (y u)).mpr hu_face;rw [_e hsc_gu];have hns : ¬ (_g x).SameCycle (y u).succ 0:=_b x (y u);have ho:=_B (_g x) hns;rw [_n,_v,hxu_oL,hk_eq] at ho;exact ho
 have hfx1' : fullCycleType x1=(b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1:=by
   rw [hfx,hxu_oL,hk_eq] at hfx1
   have h1 : fullCycleType x1+{b.card+c.card} =
       ((b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1)+{b.card+c.card}:=by
     rw [hfx1]
     have hrep : d+1 - (b.card+c.card+1)=d - (b.card+c.card):=by omega
     rw [hrep];simp only [← singleton_add];abel
   exact add_right_cancel h1
 have hfy1' : fullCycleType y1=1::ₘb:=by
   rw [hfy1,hfy,add_comm,singleton_add]
 have hfz1' : fullCycleType z1=(y0 - m+1)::ₘc:=by
   rw [hfz,hu_oL] at hfz1
   have h1 : fullCycleType z1+{y0 - m}=(y0 - m+1)::ₘc+{y0 - m}:=by
     rw [hfz1];simp only [← singleton_add];abel
   exact add_right_cancel h1
 have hx1_g0 : x1.SameCycle g1 0:=by
   have hsc_gu : x1.SameCycle g1 (y u).succ:=(_d x (y u) g (y u)).mpr hu_face
   exact hsc_gu.trans ⟨1,by simp [x1,_p]⟩
 have hyf1 : ∀ v : Fin (d+1),∃ w : Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_p] using hx1_g0⟩
   · rcases hyf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_a6 y e w).mpr hw1,
       by simpa [y1,_l] using (_d x (y u) g (y w)).mpr hw2⟩
 have hzf1 : ∀ v : Fin (d+1),∃ w : Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_p] using hx1_g0⟩
   · rcases hzf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_j z u e w).mpr hw1,
       by simpa [y1,_l] using (_d x (y u) g (y w)).mpr hw2⟩
 have hbase1 : ∃ (x1 y1 z1 : Perm (Fin (d+1))) (g1 u1 : Fin (d+1)),
     x1 * y1 * z1=1∧Transitive x1 y1 z1 ∧
     oL x1 g1=b.card+c.card+1 ∧
     fullCycleType x1=(b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1 ∧
     fullCycleType y1=1::ₘb∧fullCycleType z1=(y0 - m+1)::ₘc ∧
     oL y1 u1=1∧oL z1 u1=y0 - m+1 ∧
     (∀ v : Fin (d+1),∃ w : Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w)) ∧
     (∀ v : Fin (d+1),∃ w : Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w)) :=
   ⟨x1,y1,z1,g1,0,hxyz1,htr1,hgoL1,hfx1',hfy1',hfz1',hy0,by rw [hz0,hu_oL],hyf1,hzf1⟩
 rcases _bG (m - 1) (by omega) hbase1 with
   ⟨xf,yf,zf,gf,_,hxyzf,htrf,hgoLf,hfxf,hfyf,hfzf,_,_,hyff,hzff⟩
 have hdim : d+1+(m - 1)=d+m:=by omega
 have h1m : 1+(m - 1)=m:=by omega
 have hy0m : y0 - m+1+(m - 1)=y0:=by omega
 have hcard_eq : (m::ₘb).card+(y0::ₘc).card - 1=b.card+c.card+1:=by simp;omega
 rw [h1m] at hfyf;rw [hy0m] at hfzf
 exact _a9 hdim ⟨xf,yf,zf,gf,hxyzf,htrf,by rw [hcard_eq];exact hgoLf,
   by rw [hcard_eq];exact hfxf,hfyf,hfzf,hyff,hzff⟩

private lemma _bL {d g : ℕ} {b c : Multiset ℕ} (_hd : 1≤ d) (hg : 1≤ g)
   (ht : _F d b c) :
   _F (d * g) (b.map (g * ·)) (c.map (g * ·)):=by
 by_cases hg1 : g=1
 · subst hg1;simp only [mul_one,one_mul,Multiset.map_id'];exact ht
 have hg2 : 2≤ g:=by omega
 rcases ht with ⟨x,y,z,gf,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 let z0 : Fin g:=⟨0,by omega⟩
 let glast : Fin g:=⟨g - 1,by omega⟩
 have hnot0 : ¬ (0 < z0.val):=by change ¬ (0 < 0);omega
 have hnot_glast : ¬ (glast.val+1 < g):=by change ¬ (g - 1+1 < g);omega
 let Xp : Perm (Fin d × Fin g) :=
   { toFun:=fun p => if p.2=z0 then (x p.1,z0) else p
     invFun:=fun p => if p.2=z0 then (x⁻¹ p.1,z0) else p
     left_inv:=fun ⟨e,k⟩ => by by_cases hk : k=z0 <;> simp [hk]
     right_inv:=fun ⟨e,k⟩ => by by_cases hk : k=z0 <;> simp [hk] }
 let Yp : Perm (Fin d × Fin g) :=
   { toFun:=fun p => if h : p.2.val+1 < g then (p.1,⟨p.2.val+1,h⟩) else (y p.1,z0)
     invFun:=fun p => if h : 0 < p.2.val then (p.1,⟨p.2.val - 1,by omega⟩) else (y⁻¹ p.1,glast)
     left_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk : k.val+1 < g
       · rw [dif_pos hk];dsimp only;rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)];exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
       · have hkl : k=glast:=Fin.ext (by change k.val=g - 1;omega)
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot0,_X,hkl]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk : 0 < k.val
       · have hlt : k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz : k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot_glast,_w,hkz] }
 let Zp : Perm (Fin d × Fin g) :=
   { toFun:=fun p => if h : 0 < p.2.val then (p.1,⟨p.2.val - 1,by omega⟩) else (z p.1,glast)
     invFun:=fun p => if h : p.2.val+1 < g then (p.1,⟨p.2.val+1,h⟩) else (z⁻¹ p.1,z0)
     left_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk : 0 < k.val
       · have hlt : k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz : k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot_glast,_X,hkz]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk : k.val+1 < g
       · rw [dif_pos hk];dsimp only;rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)];exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
       · have hkl : k=glast:=Fin.ext (by change k.val=g - 1;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot0,_w,hkl] }
 have hXYZ : Xp * Yp * Zp=1:=by
   apply Equiv.ext;rintro ⟨e,k⟩;change Xp (Yp (Zp (e,k)))=(e,k)
   by_cases hk : 0 < k.val
   · have hZp_v : Zp (e,k)=(e,⟨k.val - 1,by omega⟩):=by simp [Zp,hk]
     have hlt : k.val - 1+1 < g:=by omega
     have hkeq : (⟨k.val - 1+1,hlt⟩ : Fin g)=k:=Fin.ext (by change k.val - 1+1=k.val;omega)
     have hYp_v : Yp (e,⟨k.val - 1,by omega⟩)=(e,k):=by
       change (if h : k.val - 1+1 < g then (e,⟨k.val - 1+1,h⟩) else (y e,z0))=(e,k);rw [dif_pos hlt,hkeq]
     have hne0 : k≠ z0:=fun h => by have:=congrArg Fin.val h;change k.val=0 at this;omega
     have hXp_v : Xp (e,k)=(e,k):=by simp [Xp,hne0]
     rw [hZp_v,hYp_v,hXp_v]
   · have hkz : k=z0:=Fin.ext (by change k.val=0;omega)
     have hZp_v : Zp (e,k)=(z e,glast):=by simp [Zp,hk]
     have hYp_v : Yp (z e,glast)=(y (z e),z0):=by
       change (if h : glast.val+1 < g then (z e,⟨glast.val+1,h⟩) else (y (z e),z0))=_;rw [dif_neg hnot_glast]
     have hXp_v : Xp (y (z e),z0)=(x (y (z e)),z0):=by simp [Xp]
     have hxyz_e : x (y (z e))=e:=by
       have:=congrArg (fun p : Perm (Fin d) => p e) hxyz;simpa [Perm.mul_apply] using this
     rw [hZp_v,hYp_v,hXp_v,hxyz_e,hkz]
 have hYp_pow : ∀ (e : Fin d) (j : ℕ) (hj : j < g),(Yp ^ j) (e,z0)=(e,⟨j,hj⟩):=by
   intro e j
   induction j with
   | zero => intro _;simp [z0]
   | succ j ih =>
     intro hj
     rw [pow_succ',Perm.mul_apply,ih (by omega)]
     simp only [Yp,Equiv.coe_fn_mk,hj,↓reduceDIte]
 have hYp_g : ∀ e : Fin d,(Yp ^ g) (e,z0)=(y e,z0):=by
   intro e
   have hpow : Yp ^ g=Yp * Yp ^ (g - 1):=by rw [← pow_succ',Nat.sub_add_cancel hg]
   rw [hpow,Perm.mul_apply,hYp_pow e (g - 1) (by omega)]
   have hnot : ¬ (g - 1+1 < g):=by omega
   simp only [Yp,Equiv.coe_fn_mk,hnot,↓reduceDIte]
 have hYp_mg : ∀ (e : Fin d) (n : ℤ),(Yp ^ (n * (g : ℤ))) (e,z0)=((y ^ n) e,z0):=by
   intro e n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     have h1 : ((n : ℤ)+1) * (g : ℤ)=(g : ℤ)+(n : ℤ) * (g : ℤ):=by ring
     have h2 : (n : ℤ)+1=1+(n : ℤ):=by ring
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_one,Perm.mul_apply,zpow_natCast];exact hYp_g ((y ^ (n : ℤ)) e)
   | pred n ih =>
     have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ)+(-(n : ℤ)) * (g : ℤ):=by ring
     have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ):=by ring
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hYp_g,_w]
 have hZp_pow_down : ∀ (e : Fin d) (j : ℕ),j < g→ (Zp ^ j) (e,glast)=(e,⟨g - 1 - j,by omega⟩):=by
   intro e j
   induction j with
   | zero => intro _;simp [glast]
   | succ j ih =>
     intro hj
     rw [pow_succ',Perm.mul_apply,ih (by omega)]
     have hpos : 0 < g - 1 - j:=by omega
     simp only [Zp,Equiv.coe_fn_mk,hpos,↓reduceDIte]
     exact Prod.ext rfl (Fin.ext (by change g - 1 - j - 1=g - 1 - (j+1);omega))
 have hZp_g : ∀ e : Fin d,(Zp ^ g) (e,z0)=(z e,z0):=by
   intro e
   have hpow : Zp ^ g=Zp ^ (g - 1) * Zp:=by rw [← pow_succ,Nat.sub_add_cancel hg]
   rw [hpow,Perm.mul_apply]
   have hz_step : Zp (e,z0)=(z e,glast):=by
     simp only [Zp,Equiv.coe_fn_mk,hnot0,↓reduceDIte]
   rw [hz_step,hZp_pow_down (z e) (g - 1) (by omega)]
   exact Prod.ext rfl (Fin.ext (by change g - 1 - (g - 1)=0;omega))
 have hZp_mg : ∀ (e : Fin d) (n : ℤ),(Zp ^ (n * (g : ℤ))) (e,z0)=((z ^ n) e,z0):=by
   intro e n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     have h1 : ((n : ℤ)+1) * (g : ℤ)=(g : ℤ)+(n : ℤ) * (g : ℤ):=by ring
     have h2 : (n : ℤ)+1=1+(n : ℤ):=by ring
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_one,Perm.mul_apply,zpow_natCast];exact hZp_g ((z ^ (n : ℤ)) e)
   | pred n ih =>
     have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ)+(-(n : ℤ)) * (g : ℤ):=by ring
     have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ):=by ring
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hZp_g,_w]
 have hYp_sc_k : ∀ (e : Fin d) (k : Fin g),Yp.SameCycle (e,z0) (e,k):=fun e k =>
   ⟨k.val,by simpa using hYp_pow e k.val k.isLt⟩
 have hZp_sc_k : ∀ (e : Fin d) (k : Fin g),Zp.SameCycle (e,glast) (e,k):=fun e k =>
   ⟨((g - 1 - k.val : ℕ) : ℤ),by
     rw [zpow_natCast]
     have h:=hZp_pow_down e (g - 1 - k.val) (by omega)
     have heq : (⟨g - 1 - (g - 1 - k.val),by omega⟩ : Fin g)=k:=Fin.ext (by change g - 1 - (g - 1 - k.val)=k.val;omega)
     simpa [heq] using h⟩
 have hYp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g),Yp.SameCycle (e1,k1) (e2,k2)↔y.SameCycle e1 e2:=by
   intro e1 e2 k1 k2
   have hred : Yp.SameCycle (e1,k1) (e2,k2)↔Yp.SameCycle (e1,z0) (e2,z0) :=
     ⟨fun h => (hYp_sc_k e1 k1).trans (h.trans (hYp_sc_k e2 k2).symm),
      fun h => (hYp_sc_k e1 k1).symm.trans (h.trans (hYp_sc_k e2 k2))⟩
   rw [hred];constructor
   · rintro ⟨m,hm⟩
     let q : ℤ := m / (g : ℤ);let r : ℤ := m % (g : ℤ)
     have hm_eq : m=r+q * (g : ℤ):=by
       have:=Int.emod_add_mul_ediv m (g : ℤ);linarith
     have hr0 : 0≤ r:=Int.emod_nonneg m (by positivity)
     have hrg : r < (g : ℤ):=Int.emod_lt_of_pos m (by positivity)
     rw [hm_eq,zpow_add,Perm.mul_apply,hYp_mg] at hm;have hrn : r=(r.toNat : ℤ):=(Int.toNat_of_nonneg hr0).symm
     rw [hrn,zpow_natCast,hYp_pow ((y ^ q) e1) r.toNat (by omega)] at hm
     have h1 : (y ^ q) e1=e2:=congrArg Prod.fst hm;exact ⟨q,h1⟩
   · rintro ⟨n,hn⟩
     exact ⟨n * (g : ℤ),by rw [hYp_mg,hn]⟩
 have hZp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g),Zp.SameCycle (e1,k1) (e2,k2)↔z.SameCycle e1 e2:=by
   intro e1 e2 k1 k2
   have hsc0 : ∀ (e : Fin d) (k : Fin g),Zp.SameCycle (e,z0) (e,k):=fun e k =>
     (hZp_sc_k e z0).symm.trans (hZp_sc_k e k)
   have hred : Zp.SameCycle (e1,k1) (e2,k2)↔Zp.SameCycle (e1,z0) (e2,z0) :=
     ⟨fun h => (hsc0 e1 k1).trans (h.trans (hsc0 e2 k2).symm),
      fun h => (hsc0 e1 k1).symm.trans (h.trans (hsc0 e2 k2))⟩
   rw [hred];constructor
   · rintro ⟨m,hm⟩
     let q : ℤ := m / (g : ℤ);let r : ℤ := m % (g : ℤ)
     have hm_eq : m=r+q * (g : ℤ):=by
       have:=Int.emod_add_mul_ediv m (g : ℤ);linarith
     have hr0 : 0≤ r:=Int.emod_nonneg m (by positivity)
     have hrg : r < (g : ℤ):=Int.emod_lt_of_pos m (by positivity)
     rw [hm_eq,zpow_add,Perm.mul_apply,hZp_mg] at hm
     by_cases hr_zero : r=0
     · rw [hr_zero,zpow_zero,Perm.coe_one,id_eq] at hm;exact ⟨q,congrArg Prod.fst hm⟩
     · have hr1 : r=(r.toNat - 1 : ℕ)+1:=by omega
       have hr_lt : r.toNat - 1 < g:=by omega
       rw [hr1,zpow_add_one,Perm.mul_apply] at hm
       have hz_s : Zp ((z ^ q) e1,z0)=(z ((z ^ q) e1),glast):=by simp [Zp,z0]
       rw [hz_s,zpow_natCast,hZp_pow_down (z ((z ^ q) e1)) (r.toNat - 1) hr_lt] at hm;have h2:=congrArg (fun p : Fin d × Fin g => p.2.val) hm;simp [z0] at h2;omega
   · rintro ⟨n,hn⟩
     exact ⟨n * (g : ℤ),by rw [hZp_mg,hn]⟩
 have hXp_pow : ∀ (e : Fin d) (n : ℤ),(Xp ^ n) (e,z0)=((x ^ n) e,z0):=by
   intro e n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,
       zpow_add,zpow_one,Perm.mul_apply]
     simp [Xp]
   | pred n ih =>
     rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,
       zpow_add,zpow_neg_one,Perm.mul_apply]
     rw [Perm.inv_eq_iff_eq];simp [Xp]
 have hXp_sc0 : ∀ (e1 e2 : Fin d) (k : Fin g),Xp.SameCycle (e1,z0) (e2,k)↔k=z0∧x.SameCycle e1 e2:=by
   intro e1 e2 k;constructor
   · rintro ⟨n,hn⟩;rw [hXp_pow] at hn
     exact ⟨(congrArg Prod.snd hn).symm,⟨n,congrArg Prod.fst hn⟩⟩
   · rintro ⟨rfl,⟨n,hn⟩⟩;exact ⟨n,by rw [hXp_pow,hn]⟩
 have hXp_fix : ∀ (e : Fin d) (k : Fin g),k≠ z0→ Xp (e,k)=(e,k):=fun e k hk => by simp [Xp,hk]
 let φ : Fin d × Fin g ≃ Fin (d * g):=finProdFinEquiv
 let Φ : Perm (Fin d × Fin g) ≃* Perm (Fin (d * g)) :=
   MulEquiv.mk φ.permCongr (fun a b => by apply Equiv.ext;intro u;simp [Equiv.permCongr_apply])
 have hΦ_apply : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g),Φ P (φ u) = φ (P u):=fun P u => by
   simp [Φ,Equiv.permCongr_apply]
 let X := Φ Xp;let Y := Φ Yp;let Z := Φ Zp
 have hXYZ' : X * Y * Z=1:=by
   change Φ Xp * Φ Yp * Φ Zp=1;rw [← map_mul,← map_mul,hXYZ,map_one]
 have htr' : Transitive X Y Z:=by
   rw [_x hXYZ'];have htr_yz:=(_x hxyz).mp htr;let G:=Subgroup.closure ({Y,Z} : Set (Perm (Fin (d * g))))
   have hY_mem : Y ∈ G:=subset_closure (by simp)
   have hZ_mem : Z ∈ G:=subset_closure (by simp)
   have hlift_k : ∀ (e : Fin d) (k : Fin g),∃ p ∈ G,p (φ (e,z0)) = φ (e,k):=fun e k =>
     ⟨Y ^ k.val,G.pow_mem hY_mem _,by
       change (Φ Yp ^ k.val) (φ (e,z0)) = φ (e,k)
       rw [← map_pow,hΦ_apply,hYp_pow e k.val k.isLt]⟩
   have hlift_yz : ∀ p0 ∈ Subgroup.closure ({y,z} : Set (Perm (Fin d))),
       ∀ e : Fin d,∃ p ∈ G,p (φ (e,z0)) = φ (p0 e,z0):=by
     intro p0 hp0
     induction hp0 using closure_induction with
     | mem s hs =>
       intro e;rcases hs with rfl | rfl
       · exact ⟨Y ^ g,G.pow_mem hY_mem _,by
           change (Φ Yp ^ g) (φ (e,z0))=_
           rw [← map_pow,hΦ_apply,hYp_g]⟩
       · exact ⟨Z ^ g,G.pow_mem hZ_mem _,by
           change (Φ Zp ^ g) (φ (e,z0))=_
           rw [← map_pow,hΦ_apply,hZp_g]⟩
     | one => intro e;exact ⟨1,G.one_mem,rfl⟩
     | mul a b _ _ iha ihb =>
       intro e;rcases ihb e with ⟨pb,hpb,hb⟩;rcases iha (b e) with ⟨pa,hpa,ha⟩
       exact ⟨pa * pb,G.mul_mem hpa hpb,by rw [Perm.mul_apply,hb,ha];rfl⟩
     | inv a _ iha =>
       intro e;rcases iha (a⁻¹ e) with ⟨pa,hpa,ha⟩;refine ⟨pa⁻¹,G.inv_mem hpa,?_⟩;rw [Perm.inv_eq_iff_eq];simpa using ha.symm
   intro i j;rcases φ.surjective i with ⟨⟨ei,ki⟩,rfl⟩;rcases φ.surjective j with ⟨⟨ej,kj⟩,rfl⟩;rcases hlift_k ei ki with ⟨p1,hp1,h1⟩;rcases htr_yz ei ej with ⟨p0,hp0,h0⟩;rcases hlift_yz p0 hp0 ei with ⟨p2,hp2,h2⟩;rcases hlift_k ej kj with ⟨p3,hp3,h3⟩;refine ⟨p3 * p2 * p1⁻¹,G.mul_mem (G.mul_mem hp3 hp2) (G.inv_mem hp1),?_⟩;rw [Perm.mul_apply,Perm.mul_apply,Perm.inv_eq_iff_eq.mpr h1.symm,h2,h0,h3]
 have hsc_congr : ∀ (P : Perm (Fin d × Fin g)) (u v : Fin d × Fin g),
     (Φ P).SameCycle (φ u) (φ v)↔P.SameCycle u v:=by
   intro P u v;constructor
   · rintro ⟨n,hn⟩;refine ⟨n,?_⟩
     rw [← map_zpow,hΦ_apply] at hn;exact φ.injective hn
   · rintro ⟨n,hn⟩;refine ⟨n,?_⟩
     rw [← map_zpow,hΦ_apply,hn]
 have hoL_congr : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g),
     oL (Φ P) (φ u)=oL P u:=by
   intro P u;simp only [oL];refine card_bij (fun a _ => φ.symm a) ?_ ?_ ?_
   · intro a ha;rw [_k] at ha ⊢
     have:=(hsc_congr P u (φ.symm a)).mp (by simpa using ha);exact this
   · intro a1 _ a2 _ h;exact φ.symm.injective h
   · intro v hv;refine ⟨φ v,?_,φ.symm_apply_apply v⟩;rw [_k,hsc_congr];exact _k.mp hv
 have hoL_Y : ∀ (e : Fin d) (k : Fin g),oL Yp (e,k)=g * oL y e:=by
   intro e k
   have horb : _A Yp (e,k)=_A y e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_k,hYp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_Z : ∀ (e : Fin d) (k : Fin g),oL Zp (e,k)=g * oL z e:=by
   intro e k
   have horb : _A Zp (e,k)=_A z e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_k,hZp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_X0 : ∀ e : Fin d,oL Xp (e,z0)=oL x e:=by
   intro e;simp only [oL];refine card_bij (fun p _ => p.1) ?_ ?_ ?_
   · intro ⟨e',k'⟩ h;rw [_k,hXp_sc0] at h;exact _k.mpr h.2
   · intro ⟨e1,k1⟩ h1 ⟨e2,k2⟩ h2 heq;rw [_k,hXp_sc0] at h1 h2;exact Prod.ext heq (h1.1.trans h2.1.symm)
   · intro e' he';exact ⟨(e',z0),_k.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl,_k.mp he'⟩),rfl⟩
 have hoL_Xk : ∀ (e : Fin d) (k : Fin g),k≠ z0→ oL Xp (e,k)=1:=fun e k hk =>
   (_S Xp (e,k)).mpr (hXp_fix e k hk)
 have hmap_fct : ∀ (P : Perm (Fin d × Fin g)) (p : Perm (Fin d)),
     (∀ e k,oL P (e,k)=g * oL p e) →
     fullCycleType (Φ P)=(fullCycleType p).map (g * ·):=by
   intro P p hoL_P
   classical
   ext m
   by_cases hm0 : m=0
   · subst hm0
     have h1 : (fullCycleType (Φ P)).count 0=0:=count_eq_zero.mpr (fun h => by
       rcases _i h with ⟨u,hu⟩;exact (_bt _ u).ne' hu)
     have h2 : ((fullCycleType p).map (g * ·)).count 0=0:=count_eq_zero.mpr (fun h => by
       rcases Multiset.mem_map.mp h with ⟨q,hq,h0⟩;rcases _i hq with ⟨u,hu⟩;have hq_pos : 0 < q:=hu ▸ _bt p u
       exact (Nat.mul_pos (by omega : 0 < g) hq_pos).ne' h0)
     rw [h1,h2]
   have hm_pos : 0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_s]
   have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL (Φ P) u=m)).card =
       (Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1=m)).card:=by
     refine card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
     · intro u hu;rw [Finset.mem_filter] at hu ⊢;refine ⟨mem_univ _,?_⟩;have h1:=hoL_P (φ.symm u).1 (φ.symm u).2;rw [Prod.mk.eta] at h1;rw [← h1,← hoL_congr,Equiv.apply_symm_apply];exact hu.2
     · intro u1 _ u2 _ h;exact φ.symm.injective h
     · intro v hv;rw [Finset.mem_filter] at hv;refine ⟨φ v,?_,φ.symm_apply_apply v⟩;rw [Finset.mem_filter];refine ⟨mem_univ _,?_⟩;rw [hoL_congr,hoL_P];exact hv.2
   rw [hcard_eq]
   by_cases hdvd : g ∣ m
   · rcases hdvd with ⟨q,rfl⟩
     have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1=g * q) =
         (Finset.univ.filter (fun e : Fin d => oL p e=q)) ×ˢ Finset.univ:=by
       ext ⟨e,k⟩;simp [Nat.mul_right_inj (by omega : g≠ 0)]
     rw [hfilt,card_product,card_univ,Fintype.card_fin,← _s]
     have hcnt : ((fullCycleType p).map (g * ·)).count (g * q)=(fullCycleType p).count q:=by
       rw [Multiset.count_map_eq_count' (fun a => g * a) (fullCycleType p)
         (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h) q]
     rw [hcnt];ring
   · have hemp : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1=m) = ∅ := by
       rw [Finset.filter_eq_empty_iff];intro ⟨e,k⟩ _ h;exact hdvd ⟨oL p e,h.symm⟩
     have hcnt0 : ((fullCycleType p).map (g * ·)).count m=0:=count_eq_zero.mpr (fun h => by
       rcases Multiset.mem_map.mp h with ⟨q,_,hq⟩;exact hdvd ⟨q,hq.symm⟩)
     rw [hemp,Finset.card_empty,hcnt0,mul_zero]
 have hfx' : fullCycleType X=(b.card+c.card - 1)::ₘMultiset.replicate (d * g - (b.card+c.card - 1)) 1:=by
   classical
   have hX_add : fullCycleType X=fullCycleType x+Multiset.replicate (d * (g - 1)) 1:=by
     ext m
     by_cases hm0 : m=0
     · subst hm0
       have h1 : (fullCycleType X).count 0=0:=count_eq_zero.mpr (fun h => by
         rcases _i h with ⟨u,hu⟩;exact (_bt _ u).ne' hu)
       have h2 : (fullCycleType x+Multiset.replicate (d * (g - 1)) 1).count 0=0:=by
         simp only [count_add,count_replicate,one_ne_zero,↓reduceIte,add_zero]
         exact count_eq_zero.mpr (fun h => by
           rcases _i h with ⟨u,hu⟩;exact (_bt _ u).ne' hu)
       rw [h1,h2]
     have hm_pos : 0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_s,count_add,mul_add,_s]
     have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL X u=m)).card =
         (Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u=m)).card:=by
       refine card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
       · intro u hu;rw [Finset.mem_filter] at hu ⊢
         exact ⟨mem_univ _,by rw [← hoL_congr];simpa using hu.2⟩
       · intro u1 _ u2 _ h;exact φ.symm.injective h
       · intro v hv;rw [Finset.mem_filter] at hv
         exact ⟨φ v,Finset.mem_filter.mpr ⟨mem_univ _,by rw [hoL_congr];exact hv.2⟩,φ.symm_apply_apply v⟩
     rw [hcard_eq]
     by_cases hm1 : m=1
     · subst hm1
       have hpart : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u=1) =
           ((Finset.univ.filter (fun e : Fin d => oL x e=1)) ×ˢ ({z0} : Finset (Fin g))) ∪
           (Finset.univ ×ˢ (Finset.univ.erase z0)):=by
         ext ⟨e,k⟩
         simp only [Finset.mem_filter,mem_univ,true_and,mem_union,mem_product,
           Finset.mem_singleton,Finset.mem_erase]
         by_cases hk : k=z0
         · subst hk;simp [hoL_X0]
         · simp [hk,hoL_Xk e k hk]
       rw [hpart,Finset.card_union_of_disjoint,card_product,card_product,
         Finset.card_singleton,mul_one,card_univ,Fintype.card_fin,
         Finset.card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
         count_replicate_self,one_mul]
       rw [Finset.disjoint_left];intro ⟨e,k⟩ h1 h2;simp only [mem_product,Finset.mem_singleton,Finset.mem_erase] at h1 h2;exact h2.2.1 h1.2
     · have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u=m) =
           (Finset.univ.filter (fun e : Fin d => oL x e=m)) ×ˢ ({z0} : Finset (Fin g)):=by
         ext ⟨e,k⟩
         simp only [Finset.mem_filter,mem_univ,true_and,mem_product,Finset.mem_singleton]
         by_cases hk : k=z0
         · subst hk;simp [hoL_X0]
         · simp [hk,hoL_Xk e k hk,Ne.symm hm1]
       rw [hfilt,card_product,Finset.card_singleton,mul_one,count_replicate,
         if_neg (Ne.symm hm1),mul_zero,add_zero]
   rw [hX_add,hfx,cons_add,← replicate_add]
   congr 1
   have hkd : b.card+c.card - 1≤ d:=by
     have h1:=congrArg Multiset.sum hfx
     have hsumx : (fullCycleType x).sum=d:=by
       simp only [fullCycleType,sum_add,sum_replicate,smul_eq_mul,mul_one];have:=_at x;omega
     rw [hsumx] at h1;simp only [Multiset.sum_cons,sum_replicate,smul_eq_mul,mul_one] at h1;omega
   have : d - (b.card+c.card - 1)+d * (g - 1)=d * g - (b.card+c.card - 1):=by
     have hdg : d+d * (g - 1)=d * g:=by
       calc d+d * (g - 1)=d * 1+d * (g - 1):=by ring
         _=d * (1+(g - 1)):=by rw [← Nat.mul_add]
         _=d * g:=by congr 1;omega
     omega
   rw [this]
 have hcard_map : (b.map (g * ·)).card+(c.map (g * ·)).card - 1=b.card+c.card - 1:=by simp
 refine ⟨X,Y,Z,φ (gf,z0),hXYZ',htr',?_,?_,?_,?_,?_,?_⟩
 · rw [hcard_map,hoL_congr,hoL_X0,hgoL]
 · rw [hcard_map];exact hfx'
 · rw [← hfy];exact hmap_fct Yp y hoL_Y
 · rw [← hfz];exact hmap_fct Zp z hoL_Z
 · intro u;rcases φ.surjective u with ⟨⟨e,k⟩,rfl⟩;rcases hyf e with ⟨w,hw1,hw2⟩;refine ⟨φ (w,glast),(hsc_congr Yp _ _).mpr ((hYp_sc_iff e w k glast).mpr hw1),?_⟩
   have hYw : Y (φ (w,glast)) = φ (y w,z0):=by
     rw [show Y = Φ Yp from rfl,hΦ_apply]
     congr 1
     change (if h : glast.val+1 < g then (w,⟨glast.val+1,h⟩) else (y w,z0))=(y w,z0);rw [dif_neg hnot_glast]
   rw [hYw,hsc_congr,hXp_sc0];exact ⟨rfl,hw2⟩
 · intro u;rcases φ.surjective u with ⟨⟨e,k⟩,rfl⟩;rcases hzf e with ⟨w,hw1,hw2⟩;refine ⟨φ (w,glast),(hsc_congr Zp _ _).mpr ((hZp_sc_iff e w k glast).mpr hw1),?_⟩
   have hYw : Y (φ (w,glast)) = φ (y w,z0):=by
     rw [show Y = Φ Yp from rfl,hΦ_apply]
     congr 1
     change (if h : glast.val+1 < g then (w,⟨glast.val+1,h⟩) else (y w,z0))=(y w,z0);rw [dif_neg hnot_glast]
   rw [hYw,hsc_congr,hXp_sc0];exact ⟨rfl,hw2⟩

private lemma _ay {d xb yc : ℕ} {b c : Multiset ℕ}
   (hb3 : 3≤ b.card) (hc3 : 3≤ c.card)
   (hbpos : ∀ x ∈ b,0 < x) (hcpos : ∀ x ∈ c,0 < x)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hg1 : (b+c).gcd=1) (hle : b.card+c.card - 1≤ d)
   (hxb_in : xb ∈ b) (hxb_b : ∀ y ∈ b,xb≤ y) (hxb_c : ∀ y ∈ c,xb≤ y)
   (hyc_in : yc ∈ c) (hxb_lt : xb < yc) :
   ∃ y ∈ c,xb < y ∧
     ((b.erase xb)+((y - xb)::ₘ(c.erase y))).gcd * (b.card+c.card - 2)≤ d - xb:=by
 set b_rest:=b.erase xb
 have hbr_sum : b_rest.sum=d - xb:=by
   have:=congrArg Multiset.sum (cons_erase hxb_in);rw [hbsum,Multiset.sum_cons] at this;dsimp only [b_rest];omega
 have hbr_card : b_rest.card=b.card - 1:=Multiset.card_erase_of_mem hxb_in;set c1:=(yc - xb)::ₘ(c.erase yc);set g1:=(b_rest+c1).gcd
 by_cases h1 : g1 * (b.card+c.card - 2)≤ d - xb
 · exact ⟨yc,hyc_in,hxb_lt,h1⟩
 · have hxb_gap : xb≤ d+2 - (b.card+c.card) :=
     _as (by omega) (by omega) hbsum hcsum hle hxb_b hxb_c
   have hg1_ge2 : 2≤ g1:=by
     have hg1_pos : 0 < g1:=_I (by simp [c1]) (fun z hz => by
       rcases mem_add.mp hz with h | h
       · exact hbpos z (mem_of_mem_erase h)
       · rcases Multiset.mem_cons.mp h with rfl | h'
         · omega
         · exact hcpos z (mem_of_mem_erase h'))
     by_contra hlt;have hg1_1 : g1=1:=by omega
     rw [hg1_1,one_mul] at h1;omega
   have hce_ne : c.erase yc≠ 0:=by
     intro h0;have:=congrArg Multiset.card h0;rw [Multiset.card_erase_of_mem hyc_in] at this;simp at this;omega
   rcases exists_mem_of_ne_zero hce_ne with ⟨y2,hy2_er⟩;have hy2_in : y2 ∈ c:=mem_of_mem_erase hy2_er;have hg1_dvd_br : ∀ z ∈ b_rest,g1 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inl hz))
   have hg1_dvd_c1 : ∀ z ∈ c.erase yc,g1 ∣ z:=fun z hz =>
     gcd_dvd (mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
   have hg1_dvd_sub1 : g1 ∣ yc - xb:=gcd_dvd (mem_add.mpr (Or.inr (mem_cons_self _ _)))
   have hg1_ndvd_xb : ¬ g1 ∣ xb:=by
     intro hdvd
     have hdvd_yc : g1 ∣ yc:=by
       have : yc=(yc - xb)+xb:=by omega
       rw [this];exact Nat.dvd_add hg1_dvd_sub1 hdvd
     have hall : ∀ z ∈ b+c,g1 ∣ z:=by
       intro z hz;rcases mem_add.mp hz with h | h
       · by_cases hzx : z=xb;rwa [hzx];exact hg1_dvd_br z ((mem_erase_of_ne hzx).mpr h)
       · by_cases hzy : z=yc;rwa [hzy];exact hg1_dvd_c1 z ((mem_erase_of_ne hzy).mpr h)
     have h1' : g1 ∣ (b+c).gcd:=dvd_gcd.mpr hall
     rw [hg1] at h1';have:=Nat.le_of_dvd (by decide) h1';omega
   have hxb_lt2 : xb < y2:=by
     have hle2 : xb≤ y2:=hxb_c y2 hy2_in;have hne2 : y2≠ xb:=fun h => hg1_ndvd_xb (h ▸ hg1_dvd_c1 y2 hy2_er);omega
   set c2:=(y2 - xb)::ₘ(c.erase y2);set g2:=(b_rest+c2).gcd
   by_cases h2 : g2 * (b.card+c.card - 2)≤ d - xb
   · exact ⟨y2,hy2_in,hxb_lt2,h2⟩
   · exfalso
     have hg2_ge2 : 2≤ g2:=by
       have hg2_pos : 0 < g2:=_I (by simp [c2]) (fun z hz => by
         rcases mem_add.mp hz with h | h
         · exact hbpos z (mem_of_mem_erase h)
         · rcases Multiset.mem_cons.mp h with rfl | h'
           · omega
           · exact hcpos z (mem_of_mem_erase h'))
       by_contra hlt;have hg2_1 : g2=1:=by omega
       rw [hg2_1,one_mul] at h2;omega
     have hg2_dvd_br : ∀ z ∈ b_rest,g2 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inl hz))
     have hg2_dvd_c2 : ∀ z ∈ c.erase y2,g2 ∣ z:=fun z hz =>
       gcd_dvd (mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
     have hcop : Nat.Coprime g1 g2:=by
       rw [Nat.Coprime];apply Nat.eq_one_of_dvd_one;set p:=Nat.gcd g1 g2;have hp1 : p ∣ g1:=Nat.gcd_dvd_left g1 g2;have hp2 : p ∣ g2:=Nat.gcd_dvd_right g1 g2;have hp_yc : p ∣ yc:=dvd_trans hp2 (hg2_dvd_c2 yc (_bW hyc_in hy2_er))
       have hp_xb : p ∣ xb:=by
         have hsub : p ∣ yc - xb:=dvd_trans hp1 hg1_dvd_sub1
         have : xb=yc - (yc - xb):=by omega
         rw [this];exact Nat.dvd_sub hp_yc hsub
       have hall : ∀ z ∈ b+c,p ∣ z:=by
         intro z hz;rcases mem_add.mp hz with h | h
         · by_cases hzx : z=xb;rwa [hzx];exact dvd_trans hp1 (hg1_dvd_br z ((mem_erase_of_ne hzx).mpr h))
         · by_cases hzy : z=yc;rwa [hzy];exact dvd_trans hp1 (hg1_dvd_c1 z ((mem_erase_of_ne hzy).mpr h))
       rw [← hg1];exact dvd_gcd.mpr hall
     have hbr_ge : b_rest.card * (g1 * g2)≤ b_rest.sum:=by
       apply _a;intro z hz;exact Nat.le_of_dvd (hbpos z (mem_of_mem_erase hz)) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_br z hz) (hg2_dvd_br z hz))
     set c_rem:=(c.erase yc).erase y2
     have hcr_card : c_rem.card=c.card - 2:=by
       dsimp only [c_rem];rw [Multiset.card_erase_of_mem hy2_er,Multiset.card_erase_of_mem hyc_in];simp only [Nat.pred_eq_sub_one];omega
     have hcr_ge : c_rem.card * (g1 * g2)≤ c_rem.sum:=by
       apply _a;intro z hz;have hz1 : z ∈ c.erase yc:=mem_of_mem_erase hz;have hzc : z ∈ c:=mem_of_mem_erase hz1
       have hz2 : z ∈ c.erase y2:=by
         have h1':=cons_erase hy2_er;have h2':=cons_erase hyc_in
         have h3' : c=y2::ₘyc::ₘc_rem:=by
           rw [← h2',← h1',cons_swap]
         have h4' : c.erase y2=yc::ₘc_rem:=by rw [h3',erase_cons_head]
         rw [h4'];exact Multiset.mem_cons_of_mem hz
       exact Nat.le_of_dvd (hcpos z hzc) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_c1 z hz1) (hg2_dvd_c2 z hz2))
     have hcr_sum_le : c_rem.sum+2≤ d - xb:=by
       have h1':=congrArg Multiset.sum (cons_erase hy2_er);have h2':=congrArg Multiset.sum (cons_erase hyc_in);rw [hcsum,Multiset.sum_cons] at h2';rw [Multiset.sum_cons] at h1';have hyc_pos:=hcpos yc hyc_in;dsimp only [c_rem];omega
     have hsum_ineq : (b.card+c.card - 3) * (g1 * g2)+2≤ 2 * (d - xb):=by
       have hA : (b.card - 1) * (g1 * g2)≤ d - xb:=by rwa [hbr_card,hbr_sum] at hbr_ge
       have hB : (c.card - 2) * (g1 * g2)+2≤ d - xb:=by
         rw [hcr_card] at hcr_ge;omega
       have hC : (b.card+c.card - 3) * (g1 * g2)=(b.card - 1) * (g1 * g2)+(c.card - 2) * (g1 * g2):=by
         rw [← Nat.add_mul];congr 1;omega
       omega
     have hne_g : g1≠ g2:=by
       intro heq
       have : g1 ∣ Nat.gcd g1 g1:=by rw [Nat.gcd_self]
       rw [Nat.Coprime,← heq] at hcop;rw [hcop] at this
       have:=Nat.le_of_dvd (by decide) this;omega
     set mn:=min g1 g2
     have hmn_pos : 0 < mn:=by omega
     have h3mn : 3 * mn≤ g1 * g2:=by
       by_cases hle' : g1≤ g2
       · have hmn_eq : mn=g1:=min_eq_left hle'
         have hg2_3 : 3≤ g2:=by omega
         rw [hmn_eq,mul_comm 3 g1];exact Nat.mul_le_mul_left g1 hg2_3
       · have hmn_eq : mn=g2:=min_eq_right (le_of_not_ge hle')
         have hg1_3 : 3≤ g1:=by omega
         rw [hmn_eq];exact Nat.mul_le_mul_right g2 hg1_3
     have hmn_lt : d - xb < mn * (b.card+c.card - 2):=by
       by_cases hle' : g1≤ g2
       · have hmn_eq : mn=g1:=min_eq_left hle';rw [hmn_eq];omega
       · have hmn_eq : mn=g2:=min_eq_right (le_of_not_ge hle');rw [hmn_eq];omega
     have hcontra : 3 * mn * (b.card+c.card - 3) < 2 * mn * (b.card+c.card - 2):=by
       have hL : (b.card+c.card - 3) * (3 * mn)≤ (b.card+c.card - 3) * (g1 * g2) :=
         Nat.mul_le_mul_left _ h3mn
       have hL' : 3 * mn * (b.card+c.card - 3)=(b.card+c.card - 3) * (3 * mn):=by ring
       have hR' : 2 * mn * (b.card+c.card - 2)=2 * (mn * (b.card+c.card - 2)):=by ring
       omega
     have hcontra2 : mn * (3 * (b.card+c.card - 3)) < mn * (2 * (b.card+c.card - 2)):=by
       calc mn * (3 * (b.card+c.card - 3))=3 * mn * (b.card+c.card - 3):=by ring
         _ < 2 * mn * (b.card+c.card - 2):=hcontra
         _=mn * (2 * (b.card+c.card - 2)):=by ring
     have hcontra3 : 3 * (b.card+c.card - 3) < 2 * (b.card+c.card - 2) :=
       Nat.lt_of_mul_lt_mul_left hcontra2
     omega

private lemma _U (n : ℕ) :
   ∀ {d : ℕ} {b c : Multiset ℕ},
   b.card+c.card=n →
   b≠ 0→ c≠ 0 →
   (∀ x ∈ b,0 < x)→ (∀ x ∈ c,0 < x) →
   b.sum=d→ c.sum=d →
   (b+c).gcd * (b.card+c.card - 1)≤ d →
   _F d b c:=by
 induction n using Nat.strong_induction_on with
 | h n ih =>
   have h_gcd1 : ∀ {d : ℕ} {b c : Multiset ℕ},
       b.card+c.card=n →
       b≠ 0→ c≠ 0 →
       (∀ x ∈ b,0 < x)→ (∀ x ∈ c,0 < x) →
       b.sum=d→ c.sum=d →
       (b+c).gcd=1→ b.card+c.card - 1≤ d →
       _F d b c:=by
     intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgcd hle;have hb_pos_c : 1≤ b.card:=Multiset.card_pos.mpr hb0;have hc_pos_c : 1≤ c.card:=Multiset.card_pos.mpr hc0
     by_cases hb1 : b.card=1
     · rcases card_eq_one.mp hb1 with ⟨bv,rfl⟩
       have hbv : bv=d:=by simpa using hbsum
       subst bv
       have hn1 : 1+c.card=n:=by simpa using hn
       by_cases hc1 : c.card=1
       · rcases card_eq_one.mp hc1 with ⟨cv,rfl⟩
         have hcv : cv=d:=by simpa using hcsum
         subst cv
         have hd1 : d=1:=by
           have hdvd : d ∣ ({d}+{d} : Multiset ℕ).gcd:=dvd_gcd.mpr (fun x hx => by
             simp only [mem_add,Multiset.mem_singleton] at hx
             rcases hx with rfl | rfl <;> exact dvd_refl _)
           rw [hgcd] at hdvd
           have hd_pos : 0 < d:=hbpos d (by simp)
           have:=Nat.le_of_dvd (by decide) hdvd
           omega
         subst hd1;exact _bF
       · rcases exists_mem_of_ne_zero hc0 with ⟨c0,hc0_in⟩;set c_rest:=c.erase c0
         have hcr_ne : c_rest≠ 0:=by
           intro h0;have:=congrArg Multiset.card h0;rw [Multiset.card_erase_of_mem hc0_in] at this;simp at this;omega
         have hcr_pos : ∀ x ∈ c_rest,0 < x:=fun x hx => hcpos x (mem_of_mem_erase hx)
         have hcr_sum : c_rest.sum=d - c0:=by
           have:=congrArg Multiset.sum (cons_erase hc0_in);rw [hcsum,Multiset.sum_cons] at this;dsimp only [c_rest];omega
         have hc0_lt : c0 < d:=by
           rcases exists_mem_of_ne_zero hcr_ne with ⟨z,hz⟩;have h1:=Multiset.le_sum_of_mem hz;have h2:=hcr_pos z hz;omega
         have hcr_card : c_rest.card=c.card - 1:=Multiset.card_erase_of_mem hc0_in
         have hgd' : ({d - c0}+c_rest).gcd * (({d - c0} : Multiset ℕ).card+c_rest.card - 1)≤ d - c0:=by
           have h1 : c_rest.card * ({d - c0}+c_rest).gcd≤ c_rest.sum :=
             _a (fun z hz => Nat.le_of_dvd (hcr_pos z hz)
               (gcd_dvd (mem_add.mpr (Or.inr hz))))
           simp only [Multiset.card_singleton];rw [hcr_sum] at h1
           have : 1+c_rest.card - 1=c_rest.card:=by omega
           rw [this,mul_comm];exact h1
         have hsub:=ih (n - 1) (by omega) (d:=d - c0) (b:={d - c0}) (c:=c_rest)
           (by simp [hcr_card];omega) (by simp) hcr_ne (by intro x hx;simp at hx;omega) hcr_pos
           (by simp) hcr_sum hgd'
         have hsub_s:=_ae hsub
         have hcr_le : c_rest.card+(0 : Multiset ℕ).card≤ d - c0:=by
           have:=_a (m:=1) (s:=c_rest) (fun z hz => hcr_pos z hz);simp [hcr_sum] at this ⊢;omega
         have hatt:=_P (d:=d - c0) (m:=c0) (y0:=d) (b:=c_rest) (c:=0)
           (hcpos c0 hc0_in) hc0_lt hcr_le hsub_s
         have hres:=_ae (_a9 (d':=d) (by omega) hatt)
         rwa [cons_erase hc0_in] at hres
     · by_cases hc1 : c.card=1
       · rcases card_eq_one.mp hc1 with ⟨cv,rfl⟩
         have hcv : cv=d:=by simpa using hcsum
         subst cv
         have hn1 : b.card+1=n:=by simpa using hn
         rcases exists_mem_of_ne_zero hb0 with ⟨b0,hb0_in⟩;set b_rest:=b.erase b0
         have hbr_ne : b_rest≠ 0:=by
           intro h0;have:=congrArg Multiset.card h0;rw [Multiset.card_erase_of_mem hb0_in] at this;simp at this;omega
         have hbr_pos : ∀ x ∈ b_rest,0 < x:=fun x hx => hbpos x (mem_of_mem_erase hx)
         have hbr_sum : b_rest.sum=d - b0:=by
           have:=congrArg Multiset.sum (cons_erase hb0_in);rw [hbsum,Multiset.sum_cons] at this;dsimp only [b_rest];omega
         have hb0_lt : b0 < d:=by
           rcases exists_mem_of_ne_zero hbr_ne with ⟨z,hz⟩;have h1:=Multiset.le_sum_of_mem hz;have h2:=hbr_pos z hz;omega
         have hbr_card : b_rest.card=b.card - 1:=Multiset.card_erase_of_mem hb0_in
         have hgd' : (b_rest+{d - b0}).gcd * (b_rest.card+({d - b0} : Multiset ℕ).card - 1)≤ d - b0:=by
           have h1 : b_rest.card * (b_rest+{d - b0}).gcd≤ b_rest.sum :=
             _a (fun z hz => Nat.le_of_dvd (hbr_pos z hz)
               (gcd_dvd (mem_add.mpr (Or.inl hz))))
           simp only [Multiset.card_singleton];rw [hbr_sum] at h1
           have : b_rest.card+1 - 1=b_rest.card:=by omega
           rw [this,mul_comm];exact h1
         have hsub:=ih (n - 1) (by omega) (d:=d - b0) (b:=b_rest) (c:={d - b0})
           (by simp [hbr_card];omega) hbr_ne (by simp) hbr_pos (by intro x hx;simp at hx;omega)
           hbr_sum (by simp) hgd'
         have hbr_le : b_rest.card+(0 : Multiset ℕ).card≤ d - b0:=by
           have:=_a (m:=1) (s:=b_rest) (fun z hz => hbr_pos z hz);simp [hbr_sum] at this ⊢;omega
         have hatt:=_P (d:=d - b0) (m:=b0) (y0:=d) (b:=b_rest) (c:=0)
           (hbpos b0 hb0_in) hb0_lt hbr_le hsub
         have hres:=_a9 (d':=d) (by omega) hatt
         rwa [cons_erase hb0_in] at hres
       ·
         have hb2 : 2≤ b.card:=by omega
         have hc2 : 2≤ c.card:=by omega
         have hcase_card2 : ∀ {b' c' : Multiset ℕ},
             b'.card=2→ 2≤ c'.card→ b'.card+c'.card=n →
             (∀ x ∈ b',0 < x)→ (∀ x ∈ c',0 < x) →
             b'.sum=d→ c'.sum=d→ (b'+c').gcd=1→ b'.card+c'.card - 1≤ d →
             _F d b' c':=by
           intro b' c' hb'2 hc'2 hn' hb'pos hc'pos hb'sum hc'sum hgcd' hle';rcases Multiset.card_eq_two.mp hb'2 with ⟨u1,u2,rfl⟩
           have hord : ∃ b1 b2 : ℕ,({u1,u2} : Multiset ℕ)={b1,b2}∧b1≤ b2:=by
             by_cases h12 : u1≤ u2
             · exact ⟨u1,u2,rfl,h12⟩
             · exact ⟨u2,u1,pair_comm u1 u2,by omega⟩
           rcases hord with ⟨b1,b2,hpair,hb12⟩;rw [hpair] at hb'pos hb'sum hgcd' hle' hn' ⊢
           have hn'' : 2+c'.card=n:=by simpa using hn'
           have hle'' : 2+c'.card - 1≤ d:=by simpa using hle'
           have hc'_ne : c'≠ 0:=Multiset.card_pos.mp (by omega)
           rcases _E hc'_ne with ⟨cmax,hcmax_in,hcmax_ge⟩
           have hb1_pos : 0 < b1:=hb'pos b1 (by simp)
           have hb2_pos : 0 < b2:=hb'pos b2 (by simp)
           have hb12_sum : b1+b2=d:=by simpa using hb'sum
           by_cases hlt_max : b1 < cmax
           · set c_er:=c'.erase cmax;set c2:=(cmax - b1)::ₘc_er
             have hc2_sum : c2.sum=d - b1:=by
               have:=congrArg Multiset.sum (cons_erase hcmax_in);rw [hc'sum,Multiset.sum_cons] at this;simp only [c2,c_er,Multiset.sum_cons];omega
             have hc2_pos : ∀ z ∈ c2,0 < z:=fun z hz => by
               rcases Multiset.mem_cons.mp hz with rfl | h'
               · omega
               · exact hc'pos z (mem_of_mem_erase h')
             have hc2_card : c2.card=c'.card:=by
               simp only [c2,card_cons,c_er,Multiset.card_erase_of_mem hcmax_in,Nat.pred_eq_sub_one];omega
             have hgd2 : ({b2}+c2).gcd * (({b2} : Multiset ℕ).card+c2.card - 1)≤ d - b1:=by
               have h1 : c2.card * ({b2}+c2).gcd≤ c2.sum :=
                 _a (fun z hz => Nat.le_of_dvd (hc2_pos z hz)
                   (gcd_dvd (mem_add.mpr (Or.inr hz))))
               simp only [Multiset.card_singleton];rw [hc2_sum] at h1
               have : 1+c2.card - 1=c2.card:=by omega
               rw [this,mul_comm];exact h1
             have hsub:=ih (n - 1) (by omega) (d:=d - b1) (b:={b2}) (c:=c2)
               (by simp [hc2_card];omega) (by simp) (by simp [c2])
               (fun z hz => by simp at hz;omega) hc2_pos (by simp;omega) hc2_sum hgd2
             have hle_att : ({b2} : Multiset ℕ).card+c_er.card≤ d - b1:=by
               have h1:=_a (m:=1) (s:=c2) (fun z hz => hc2_pos z hz);simp only [mul_one,hc2_sum,c2,card_cons] at h1;simp only [Multiset.card_singleton];omega
             have hatt:=_P (d:=d - b1) (m:=b1) (y0:=cmax) (b:={b2}) (c:=c_er)
               hb1_pos hlt_max hle_att hsub
             have hres:=_a9 (d':=d) (by omega) hatt
             have hbe : (b1::ₘ({b2} : Multiset ℕ))={b1,b2}:=rfl;rw [hbe,cons_erase hcmax_in] at hres;exact hres
           ·
             rcases _L hc'_ne with ⟨x,hx_in,hx_le⟩;set c_er:=c'.erase x
             have hcer_ne : c_er≠ 0:=by
               intro h0;have:=congrArg Multiset.card h0;rw [Multiset.card_erase_of_mem hx_in] at this;simp at this;omega
             have hcer_pos : ∀ z ∈ c_er,0 < z:=fun z hz => hc'pos z (mem_of_mem_erase hz)
             have hcer_sum : c_er.sum=d - x:=by
               have:=congrArg Multiset.sum (cons_erase hx_in);rw [hc'sum,Multiset.sum_cons] at this;dsimp only [c_er];omega
             have hcer_card : c_er.card=c'.card - 1:=Multiset.card_erase_of_mem hx_in
             have hx_lt_b2 : x < b2:=by
               by_contra hge
               have hxe : x=b2:=by have:=hx_le cmax hcmax_in;omega
               have hb1e : b1=b2:=by have:=hx_le cmax hcmax_in;omega
               have hcall : ∀ z ∈ c',z=b2:=fun z hz => by
                 have:=hx_le z hz;have:=hcmax_ge z hz;omega
               have hcs : c'.sum=c'.card * b2:=by
                 have h1 : c'=Multiset.replicate c'.card b2:=eq_replicate.mpr ⟨rfl,hcall⟩
                 conv_lhs => rw [h1];simp [smul_eq_mul]
               have hgcd_all : b2 ∣ ({b1,b2}+c').gcd:=dvd_gcd.mpr (fun z hz => by
                 rcases mem_add.mp hz with h | h
                 · simp at h;rcases h with rfl | rfl
                   · rw [hb1e]
                   · exact dvd_refl _
                 · rw [hcall z h])
               rw [hgcd'] at hgcd_all
               have hb2_1 : b2=1:=by have:=Nat.le_of_dvd (by decide) hgcd_all;omega
               rw [hb2_1] at hb1e hcs hb12_sum hle';simp at hle' hcs hb12_sum;omega
             have hx_le_gap : x≤ d+2 - (2+c'.card) :=
               _as (b:={b1,b2}) (c:=c') (by simp) hc'2 (by simp;omega) hc'sum
                 (by simp at hle' ⊢;omega) (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> have:=hx_le cmax hcmax_in <;> omega) hx_le
             have htry_b2 : (({b1,b2 - x} : Multiset ℕ)+c_er).gcd * (2+c_er.card - 1)≤ d - x→ _F d {b1,b2} c':=by
               intro hgd1
               have hsub:=ih (n - 1) (by omega) (d:=d - x) (b:={b1,b2 - x}) (c:=c_er)
                 (by simp [hcer_card];omega) (by simp) hcer_ne
                 (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> omega) hcer_pos
                 (by simp;omega) hcer_sum (by simpa using hgd1)
               have hsub_s:=_ae hsub;have hpair_sw : ({b1,b2 - x} : Multiset ℕ)=(b2 - x)::ₘ{b1}:=pair_comm _ _;rw [hpair_sw] at hsub_s
               have hatt:=_P (d:=d - x) (m:=x) (y0:=b2) (b:=c_er) (c:={b1})
                 (hc'pos x hx_in) hx_lt_b2 (by simp [hcer_card];omega) hsub_s
               have hres:=_ae (_a9 (d':=d) (by omega) hatt)
               have hbe : (b2::ₘ({b1} : Multiset ℕ))={b1,b2}:=pair_comm _ _;rw [hbe,cons_erase hx_in] at hres;exact hres
             by_cases hgd1 : (({b1,b2 - x} : Multiset ℕ)+c_er).gcd * (2+c_er.card - 1)≤ d - x
             · exact htry_b2 hgd1
             ·
               set g1:=(({b1,b2 - x} : Multiset ℕ)+c_er).gcd;have hgd1_gt : d - x < g1 * (2+c_er.card - 1):=Nat.lt_of_not_le hgd1
               have hg1_pos : 0 < g1:=_I (by simp) (fun z hz => by
                 rcases mem_add.mp hz with h | h
                 · simp at h;rcases h with rfl | rfl <;> omega
                 · exact hcer_pos z h)
               have hg1_dvd_cer : ∀ z ∈ c_er,g1 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inr hz))
               have hg1_ge : c_er.card * g1≤ d - x:=by
                 rw [← hcer_sum];exact _a (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz))
               have hg1_dvd_sum : g1 ∣ d - x:=by
                 have h1 : g1 ∣ b1:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have h2 : g1 ∣ b2 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have : d - x=b1+(b2 - x):=by omega
                 rw [this];exact Nat.dvd_add h1 h2
               have hcer_eq_g1 : d - x=c_er.card * g1:=by
                 rcases hg1_dvd_sum with ⟨q,hq⟩
                 have hq1 : c_er.card≤ q:=Nat.le_of_mul_le_mul_left (by rw [mul_comm,← hq];exact hg1_ge) hg1_pos
                 have hq2 : q < c_er.card+1:=by
                   have : g1 * q < g1 * (2+c_er.card - 1):=by rw [← hq];exact hgd1_gt
                   have:=Nat.lt_of_mul_lt_mul_left this;omega
                 have hqe : q=c_er.card:=by omega
                 rw [hq,hqe,mul_comm]
               have hall_g1 : ∀ z ∈ c_er,z=g1:=by
                 intro z hz;have hz_ge : g1≤ z:=Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz)
                 by_contra hne
                 have hz_gt : g1+1≤ z:=by omega
                 have hrest:=_a (s:=c_er.erase z) (m:=g1)
                   (fun w hw => Nat.le_of_dvd (hcer_pos w (mem_of_mem_erase hw))
                     (hg1_dvd_cer w (mem_of_mem_erase hw)))
                 have hs:=congrArg Multiset.sum (cons_erase hz);have hc':=Multiset.card_erase_of_mem hz;rw [hc',Nat.pred_eq_sub_one] at hrest;rw [hcer_sum,hcer_eq_g1,Multiset.sum_cons] at hs
                 have : c_er.card * g1=(c_er.card - 1) * g1+g1:=by
                   have h1 : 1≤ c_er.card:=Multiset.card_pos.mpr hcer_ne
                   conv_lhs => rw [(by omega : c_er.card=(c_er.card - 1)+1)]
                   rw [Nat.add_mul,one_mul]
                 omega
               have hg1_ndvd_x : ¬ g1 ∣ x:=by
                 intro hdx
                 have hdb1 : g1 ∣ b1:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have hdb2x : g1 ∣ b2 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have hdb2 : g1 ∣ b2:=by
                   have : b2=(b2 - x)+x:=by omega
                   rw [this];exact Nat.dvd_add hdb2x hdx
                 have hall : ∀ z ∈ ({b1,b2} : Multiset ℕ)+c',g1 ∣ z:=by
                   intro z hz;rcases mem_add.mp hz with h | h
                   · simp at h;rcases h with rfl | rfl
                     · exact hdb1
                     · exact hdb2
                   · by_cases hzx : z=x
                     · rwa [hzx]
                     · exact hg1_dvd_cer z ((mem_erase_of_ne hzx).mpr h)
                 have h1:=dvd_gcd.mpr hall;rw [hgcd'] at h1
                 have hg1_1 : g1=1:=by have:=Nat.le_of_dvd (by decide) h1;omega
                 rw [hg1_1,one_mul] at hgd1_gt;omega
               have hx_lt_b1 : x < b1:=by
                 rcases exists_mem_of_ne_zero hcer_ne with ⟨z0,hz0⟩;have hz0_eq : z0=g1:=hall_g1 z0 hz0;have hz0_in : z0 ∈ c':=mem_of_mem_erase hz0;have hle1 : x≤ g1:=hz0_eq ▸ hx_le z0 hz0_in;have hne1 : x≠ g1:=fun h => hg1_ndvd_x (h ▸ dvd_refl g1);have hle2 : g1≤ b1:=le_trans (hz0_eq ▸ hcmax_ge z0 hz0_in) (le_of_not_gt hlt_max);omega
               set g2:=(({b2,b1 - x} : Multiset ℕ)+c_er).gcd
               have hgd2 : g2 * (2+c_er.card - 1)≤ d - x:=by
                 by_contra h2
                 have h2_gt : d - x < g2 * (2+c_er.card - 1):=Nat.lt_of_not_le h2;have hg2_dvd_cer : ∀ z ∈ c_er,g2 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inr hz))
                 have hg2_ge : c_er.card * g2≤ d - x:=by
                   rw [← hcer_sum];exact _a (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg2_dvd_cer z hz))
                 have hg2_dvd_sum : g2 ∣ d - x:=by
                   have h1 : g2 ∣ b2:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                   have h2' : g2 ∣ b1 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                   have : d - x=b2+(b1 - x):=by omega
                   rw [this];exact Nat.dvd_add h1 h2'
                 rcases hg2_dvd_sum with ⟨q,hq⟩
                 have hg2_pos : 0 < g2:=_I (by simp) (fun z hz => by
                   rcases mem_add.mp hz with h | h
                   · simp at h;rcases h with rfl | rfl <;> omega
                   · exact hcer_pos z h)
                 have hq1 : c_er.card≤ q:=Nat.le_of_mul_le_mul_left (by rw [mul_comm,← hq];exact hg2_ge) hg2_pos
                 have hq2 : q < c_er.card+1:=by
                   have : g2 * q < g2 * (2+c_er.card - 1):=by rw [← hq];exact h2_gt
                   have:=Nat.lt_of_mul_lt_mul_left this;omega
                 have hcer_eq_g2 : d - x=c_er.card * g2:=by rw [hq,(by omega : q=c_er.card),mul_comm]
                 have hg12 : g1=g2:=Nat.eq_of_mul_eq_mul_left (Multiset.card_pos.mpr hcer_ne) (hcer_eq_g1.symm.trans hcer_eq_g2)
                 have hdb2 : g1 ∣ b2:=hg12 ▸ gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have hdb2x : g1 ∣ b2 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have : x=b2 - (b2 - x):=by omega
                 exact hg1_ndvd_x (this ▸ Nat.dvd_sub hdb2 hdb2x)
               have hsub:=ih (n - 1) (by omega) (d:=d - x) (b:={b2,b1 - x}) (c:=c_er)
                 (by simp [hcer_card];omega) (by simp) hcer_ne
                 (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> omega) hcer_pos
                 (by simp;omega) hcer_sum
                 (by change g2 * (({b2,b1 - x} : Multiset ℕ).card+c_er.card - 1)≤ d - x;simpa using hgd2)
               have hsub_s:=_ae hsub;have hpair_sw : ({b2,b1 - x} : Multiset ℕ)=(b1 - x)::ₘ{b2}:=pair_comm _ _;rw [hpair_sw] at hsub_s
               have hatt:=_P (d:=d - x) (m:=x) (y0:=b1) (b:=c_er) (c:={b2})
                 (hc'pos x hx_in) hx_lt_b1 (by simp [hcer_card];omega) hsub_s
               have hres:=_ae (_a9 (d':=d) (by omega) hatt)
               have hbe : (b1::ₘ({b2} : Multiset ℕ))={b1,b2}:=rfl;rw [hbe,cons_erase hx_in] at hres;exact hres
         by_cases hb2' : b.card=2
         · exact hcase_card2 hb2' hc2 hn hbpos hcpos hbsum hcsum hgcd hle
         · by_cases hc2' : c.card=2
           · exact _ae (hcase_card2 hc2' hb2 (by omega) hcpos hbpos hcsum hbsum
               (by rwa [add_comm]) (by omega))
           · have hb3 : 3≤ b.card:=by omega
             have hc3 : 3≤ c.card:=by omega
             rcases _L hb0 with ⟨xb,hxb_in,hxb_le⟩;rcases _L hc0 with ⟨xc,hxc_in,hxc_le⟩;rcases _E hc0 with ⟨yc,hyc_in,hyc_ge⟩;rcases _E hb0 with ⟨yb,hyb_in,hyb_ge⟩
             have hnot_all_eq : ¬ (yc≤ xb∧yb≤ xc):=by
               rintro ⟨h1,h2⟩
               have hall : ∀ z ∈ b+c,z=xb:=by
                 intro z hz;rcases mem_add.mp hz with h | h
                 · have:=hxb_le z h;have:=hyb_ge z h;have:=hxc_le yc hyc_in;omega
                 · have:=hxc_le z h;have:=hyc_ge z h;have:=hxb_le yb hyb_in;omega
               have hgd_xb : xb ∣ (b+c).gcd:=dvd_gcd.mpr (fun z hz => by rw [hall z hz])
               rw [hgcd] at hgd_xb
               have hxb1 : xb=1:=by
                 have:=hbpos xb hxb_in;have:=Nat.le_of_dvd (by decide) hgd_xb;omega
               have hbs : b.sum=b.card:=by
                 have h1' : b=Multiset.replicate b.card 1:=eq_replicate.mpr ⟨rfl,fun z hz => hxb1 ▸ hall z (mem_add.mpr (Or.inl hz))⟩
                 conv_lhs => rw [h1'];simp
               have hcs : c.sum=c.card:=by
                 have h1' : c=Multiset.replicate c.card 1:=eq_replicate.mpr ⟨rfl,fun z hz => hxb1 ▸ hall z (mem_add.mpr (Or.inr hz))⟩
                 conv_lhs => rw [h1'];simp
               omega
             by_cases hside : xb≤ xc∧xb < yc
             · rcases _ay hb3 hc3 hbpos hcpos hbsum hcsum hgcd hle
                   hxb_in hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz)) hyc_in hside.2 with
                 ⟨y,hy_in,hxb_lty,hgd_next⟩
               set b_er:=b.erase xb;set c_er:=c.erase y
               have hber_sum : b_er.sum=d - xb:=by
                 have:=congrArg Multiset.sum (cons_erase hxb_in);rw [hbsum,Multiset.sum_cons] at this;dsimp only [b_er];omega
               have hcer_sum : ((y - xb)::ₘc_er).sum=d - xb:=by
                 have:=congrArg Multiset.sum (cons_erase hy_in);rw [hcsum,Multiset.sum_cons] at this;simp only [Multiset.sum_cons,c_er];omega
               have hber_card : b_er.card=b.card - 1:=Multiset.card_erase_of_mem hxb_in;have hcer_card : c_er.card=c.card - 1:=Multiset.card_erase_of_mem hy_in
               have hxb_gap : xb≤ d+2 - (b.card+c.card) :=
                 _as hb2 hc2 hbsum hcsum hle hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz))
               have hsub:=ih (n - 1) (by omega) (d:=d - xb) (b:=b_er) (c:=(y - xb)::ₘc_er)
                 (by simp [hber_card,hcer_card];omega)
                 (Multiset.card_pos.mp (by omega)) (by simp)
                 (fun z hz => hbpos z (mem_of_mem_erase hz))
                 (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h';omega;exact hcpos z (mem_of_mem_erase h'))
                 hber_sum hcer_sum (by simpa [hber_card,hcer_card,(by omega : b.card - 1+(c.card - 1+1) - 1=b.card+c.card - 2)] using hgd_next)
               have hatt:=_P (d:=d - xb) (m:=xb) (y0:=y) (b:=b_er) (c:=c_er)
                 (hbpos xb hxb_in) hxb_lty (by omega) hsub
               have hxb_le_d : xb≤ d:=hbsum ▸ Multiset.le_sum_of_mem hxb_in
               have hres:=_a9 (d':=d) (by omega) hatt
               rw [cons_erase hxb_in,cons_erase hy_in] at hres;exact hres
             · have hside2 : xc≤ xb∧xc < yb:=by
                 have h1 : xb≤ yb:=hxb_le yb hyb_in;have h2 : xc≤ yc:=hxc_le yc hyc_in
                 by_cases hle' : xb≤ xc
                 · have : yc≤ xb:=by omega
                   omega
                 · omega
               rcases _ay hc3 hb3 hcpos hbpos hcsum hbsum (by rwa [add_comm]) (by omega)
                   hxc_in hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz)) hyb_in hside2.2 with
                 ⟨y,hy_in,hxc_lty,hgd_next⟩
               set c_er:=c.erase xc;set b_er:=b.erase y
               have hcer_sum : c_er.sum=d - xc:=by
                 have:=congrArg Multiset.sum (cons_erase hxc_in);rw [hcsum,Multiset.sum_cons] at this;dsimp only [c_er];omega
               have hber_sum : ((y - xc)::ₘb_er).sum=d - xc:=by
                 have:=congrArg Multiset.sum (cons_erase hy_in);rw [hbsum,Multiset.sum_cons] at this;simp only [Multiset.sum_cons,b_er];omega
               have hcer_card : c_er.card=c.card - 1:=Multiset.card_erase_of_mem hxc_in;have hber_card : b_er.card=b.card - 1:=Multiset.card_erase_of_mem hy_in
               have hxc_gap : xc≤ d+2 - (c.card+b.card) :=
                 _as hc2 hb2 hcsum hbsum (by omega) hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz))
               have hsub:=ih (n - 1) (by omega) (d:=d - xc) (b:=c_er) (c:=(y - xc)::ₘb_er)
                 (by simp [hcer_card,hber_card];omega)
                 (Multiset.card_pos.mp (by omega)) (by simp)
                 (fun z hz => hcpos z (mem_of_mem_erase hz))
                 (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h';omega;exact hbpos z (mem_of_mem_erase h'))
                 hcer_sum hber_sum (by simpa [hcer_card,hber_card,(by omega : c.card - 1+(b.card - 1+1) - 1=c.card+b.card - 2)] using hgd_next)
               have hatt:=_P (d:=d - xc) (m:=xc) (y0:=y) (b:=c_er) (c:=b_er)
                 (hcpos xc hxc_in) hxc_lty (by omega) hsub
               have hxc_le_d : xc≤ d:=hcsum ▸ Multiset.le_sum_of_mem hxc_in
               have hres:=_ae (_a9 (d':=d) (by omega) hatt)
               rw [cons_erase hxc_in,cons_erase hy_in] at hres;exact hres
   intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgd
   have hbc_ne : b+c≠ 0:=by
     intro h;have:=congrArg Multiset.card h;simp at this;exact hb0 this.1
   have hbc_pos : ∀ x ∈ b+c,0 < x:=fun x hx => by
     rcases mem_add.mp hx with h | h;exact hbpos x h;exact hcpos x h
   have hg_pos : 0 < (b+c).gcd:=_I hbc_ne hbc_pos
   have hd_pos : 1≤ d:=by
     rcases exists_mem_of_ne_zero hb0 with ⟨x,hx⟩;have h1 : x≤ b.sum:=Multiset.le_sum_of_mem hx;have:=hbpos x hx;omega
   set g:=(b+c).gcd;have hgb : ∀ x ∈ b,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inl hx));have hgc : ∀ x ∈ c,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inr hx));have hdb:=_aC hg_pos hgb;have hdc:=_aC hg_pos hgc
   have hdg : g ∣ d:=by rw [← hbsum];exact ⟨(b.map (· / g)).sum,by rw [← hdb.2,mul_comm]⟩
   set b':=b.map (· / g);set c':=c.map (· / g);set d':=d / g
   have hb'sum : b'.sum=d':=by
     apply Nat.eq_of_mul_eq_mul_right hg_pos;rw [hdb.2,hbsum,Nat.div_mul_cancel hdg]
   have hc'sum : c'.sum=d':=by
     apply Nat.eq_of_mul_eq_mul_right hg_pos;rw [hdc.2,hcsum,Nat.div_mul_cancel hdg]
   have hb'pos : ∀ y ∈ b',0 < y:=fun y hy => by
     rcases Multiset.mem_map.mp hy with ⟨x,hx,rfl⟩;exact Nat.div_pos (Nat.le_of_dvd (hbpos x hx) (hgb x hx)) hg_pos
   have hc'pos : ∀ y ∈ c',0 < y:=fun y hy => by
     rcases Multiset.mem_map.mp hy with ⟨x,hx,rfl⟩;exact Nat.div_pos (Nat.le_of_dvd (hcpos x hx) (hgc x hx)) hg_pos
   have hg'_eq1 : (b'+c').gcd=1:=by
     apply Nat.eq_one_of_dvd_one
     have hdvd_all : ∀ x ∈ b+c,g * (b'+c').gcd ∣ x:=by
       intro x hx;have hgx : g ∣ x:=gcd_dvd hx
       have hx_in : x / g ∈ b'+c':=by
         rcases mem_add.mp hx with h | h
         · exact mem_add.mpr (Or.inl (mem_map_of_mem _ h))
         · exact mem_add.mpr (Or.inr (mem_map_of_mem _ h))
       have h3:=Nat.mul_dvd_mul_left g (gcd_dvd hx_in)
       rwa [Nat.mul_div_cancel' hgx] at h3
     have h5 : g * (b'+c').gcd≤ g:=Nat.le_of_dvd hg_pos (dvd_gcd.mpr hdvd_all)
     have hpos' : 0 < (b'+c').gcd:=_I (by simp [b',c',hb0]) (fun y hy => by
       rcases mem_add.mp hy with h | h;exact hb'pos y h;exact hc'pos y h)
     have hle1 : (b'+c').gcd≤ 1:=Nat.le_of_mul_le_mul_left (by simpa using h5 : g * (b'+c').gcd≤ g * 1) hg_pos
     have heq1 : (b'+c').gcd=1:=by omega
     rw [heq1]
   have hd'_pos : 1≤ d':=Nat.div_pos (Nat.le_of_dvd hd_pos hdg) hg_pos
   have hle' : b'.card+c'.card - 1≤ d':=by
     rw [Multiset.card_map,Multiset.card_map]
     have : g * (b.card+c.card - 1)≤ g * d':=by rwa [Nat.mul_div_cancel' hdg]
     exact Nat.le_of_mul_le_mul_left this hg_pos
   have ht':=h_gcd1 (d:=d') (b:=b') (c:=c') (by simp [b',c',hn]) (by simp [b',hb0]) (by simp [c',hc0])
     hb'pos hc'pos hb'sum hc'sum hg'_eq1 hle'
   have hinf:=_bL hd'_pos hg_pos ht';rw [hdb.1,hdc.1] at hinf;exact _a9 (Nat.div_mul_cancel hdg) hinf

private def _t (d : ℕ) (b c : Multiset ℕ) (w : ℕ) : Prop :=
 ∃ (x y z : Perm (Fin d)) (g u : Fin d),
   x * y * z=1∧Transitive x y z ∧
   oL x g=b.card+c.card - 1 ∧
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   oL y u=w∧oL x (y u)=1 ∧
   (∀ v : Fin d,∃ e : Fin d,y.SameCycle v e∧x.SameCycle g (y e)) ∧
   (∀ v : Fin d,∃ e : Fin d,z.SameCycle v e∧x.SameCycle g (y e))

private lemma _a4 {d d' : ℕ} (h : d=d') {b c : Multiset ℕ} {w : ℕ}
   (ht : _t d b c w) : _t d' b c w:=by
 subst h;exact ht

private lemma _be {d g w0 : ℕ} {b c : Multiset ℕ}
   (_hd : 1≤ d) (hg2 : 2≤ g) (hw0 : w0 ∈ b)
   (ht : _F d b c) :
   _t (d * g) (b.map (g * ·)) (c.map (g * ·)) (g * w0):=by
 have hg : 1≤ g:=by omega
 rcases ht with ⟨x,y,z,gf,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 let z0 : Fin g:=⟨0,by omega⟩
 let glast : Fin g:=⟨g - 1,by omega⟩
 have hnot0 : ¬ (0 < z0.val):=by change ¬ (0 < 0);omega
 have hnot_glast : ¬ (glast.val+1 < g):=by change ¬ (g - 1+1 < g);omega
 let Xp : Perm (Fin d × Fin g) :=
   { toFun:=fun p => if p.2=z0 then (x p.1,z0) else p
     invFun:=fun p => if p.2=z0 then (x⁻¹ p.1,z0) else p
     left_inv:=fun ⟨e,k⟩ => by by_cases hk : k=z0 <;> simp [hk]
     right_inv:=fun ⟨e,k⟩ => by by_cases hk : k=z0 <;> simp [hk] }
 let Yp : Perm (Fin d × Fin g) :=
   { toFun:=fun p => if h : p.2.val+1 < g then (p.1,⟨p.2.val+1,h⟩) else (y p.1,z0)
     invFun:=fun p => if h : 0 < p.2.val then (p.1,⟨p.2.val - 1,by omega⟩) else (y⁻¹ p.1,glast)
     left_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk : k.val+1 < g
       · rw [dif_pos hk];dsimp only;rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)];exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
       · have hkl : k=glast:=Fin.ext (by change k.val=g - 1;omega)
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot0,_X,hkl]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk : 0 < k.val
       · have hlt : k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz : k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot_glast,_w,hkz] }
 let Zp : Perm (Fin d × Fin g) :=
   { toFun:=fun p => if h : 0 < p.2.val then (p.1,⟨p.2.val - 1,by omega⟩) else (z p.1,glast)
     invFun:=fun p => if h : p.2.val+1 < g then (p.1,⟨p.2.val+1,h⟩) else (z⁻¹ p.1,z0)
     left_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk : 0 < k.val
       · have hlt : k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz : k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot_glast,_X,hkz]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk : k.val+1 < g
       · rw [dif_pos hk];dsimp only;rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)];exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
       · have hkl : k=glast:=Fin.ext (by change k.val=g - 1;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot0,_w,hkl] }
 have hXYZ : Xp * Yp * Zp=1:=by
   apply Equiv.ext;rintro ⟨e,k⟩;change Xp (Yp (Zp (e,k)))=(e,k)
   by_cases hk : 0 < k.val
   · have hZp_v : Zp (e,k)=(e,⟨k.val - 1,by omega⟩):=by simp [Zp,hk]
     have hlt : k.val - 1+1 < g:=by omega
     have hkeq : (⟨k.val - 1+1,hlt⟩ : Fin g)=k:=Fin.ext (by change k.val - 1+1=k.val;omega)
     have hYp_v : Yp (e,⟨k.val - 1,by omega⟩)=(e,k):=by
       change (if h : k.val - 1+1 < g then (e,⟨k.val - 1+1,h⟩) else (y e,z0))=(e,k);rw [dif_pos hlt,hkeq]
     have hne0 : k≠ z0:=fun h => by have:=congrArg Fin.val h;change k.val=0 at this;omega
     have hXp_v : Xp (e,k)=(e,k):=by simp [Xp,hne0]
     rw [hZp_v,hYp_v,hXp_v]
   · have hkz : k=z0:=Fin.ext (by change k.val=0;omega)
     have hZp_v : Zp (e,k)=(z e,glast):=by simp [Zp,hk]
     have hYp_v : Yp (z e,glast)=(y (z e),z0):=by
       change (if h : glast.val+1 < g then (z e,⟨glast.val+1,h⟩) else (y (z e),z0))=_;rw [dif_neg hnot_glast]
     have hXp_v : Xp (y (z e),z0)=(x (y (z e)),z0):=by simp [Xp]
     have hxyz_e : x (y (z e))=e:=by
       have:=congrArg (fun p : Perm (Fin d) => p e) hxyz;simpa [Perm.mul_apply] using this
     rw [hZp_v,hYp_v,hXp_v,hxyz_e,hkz]
 have hYp_pow : ∀ (e : Fin d) (j : ℕ) (hj : j < g),(Yp ^ j) (e,z0)=(e,⟨j,hj⟩):=by
   intro e j
   induction j with
   | zero => intro _;simp [z0]
   | succ j ih =>
     intro hj
     rw [pow_succ',Perm.mul_apply,ih (by omega)]
     simp only [Yp,Equiv.coe_fn_mk,hj,↓reduceDIte]
 have hYp_g : ∀ e : Fin d,(Yp ^ g) (e,z0)=(y e,z0):=by
   intro e
   have hpow : Yp ^ g=Yp * Yp ^ (g - 1):=by rw [← pow_succ',Nat.sub_add_cancel hg]
   rw [hpow,Perm.mul_apply,hYp_pow e (g - 1) (by omega)]
   have hnot : ¬ (g - 1+1 < g):=by omega
   simp only [Yp,Equiv.coe_fn_mk,hnot,↓reduceDIte]
 have hYp_mg : ∀ (e : Fin d) (n : ℤ),(Yp ^ (n * (g : ℤ))) (e,z0)=((y ^ n) e,z0):=by
   intro e n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     have h1 : ((n : ℤ)+1) * (g : ℤ)=(g : ℤ)+(n : ℤ) * (g : ℤ):=by ring
     have h2 : (n : ℤ)+1=1+(n : ℤ):=by ring
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_one,Perm.mul_apply,zpow_natCast];exact hYp_g ((y ^ (n : ℤ)) e)
   | pred n ih =>
     have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ)+(-(n : ℤ)) * (g : ℤ):=by ring
     have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ):=by ring
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hYp_g,_w]
 have hZp_pow_down : ∀ (e : Fin d) (j : ℕ),j < g→ (Zp ^ j) (e,glast)=(e,⟨g - 1 - j,by omega⟩):=by
   intro e j
   induction j with
   | zero => intro _;simp [glast]
   | succ j ih =>
     intro hj
     rw [pow_succ',Perm.mul_apply,ih (by omega)]
     have hpos : 0 < g - 1 - j:=by omega
     simp only [Zp,Equiv.coe_fn_mk,hpos,↓reduceDIte]
     exact Prod.ext rfl (Fin.ext (by change g - 1 - j - 1=g - 1 - (j+1);omega))
 have hZp_g : ∀ e : Fin d,(Zp ^ g) (e,z0)=(z e,z0):=by
   intro e
   have hpow : Zp ^ g=Zp ^ (g - 1) * Zp:=by rw [← pow_succ,Nat.sub_add_cancel hg]
   rw [hpow,Perm.mul_apply]
   have hz_step : Zp (e,z0)=(z e,glast):=by
     simp only [Zp,Equiv.coe_fn_mk,hnot0,↓reduceDIte]
   rw [hz_step,hZp_pow_down (z e) (g - 1) (by omega)]
   exact Prod.ext rfl (Fin.ext (by change g - 1 - (g - 1)=0;omega))
 have hZp_mg : ∀ (e : Fin d) (n : ℤ),(Zp ^ (n * (g : ℤ))) (e,z0)=((z ^ n) e,z0):=by
   intro e n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     have h1 : ((n : ℤ)+1) * (g : ℤ)=(g : ℤ)+(n : ℤ) * (g : ℤ):=by ring
     have h2 : (n : ℤ)+1=1+(n : ℤ):=by ring
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_one,Perm.mul_apply,zpow_natCast];exact hZp_g ((z ^ (n : ℤ)) e)
   | pred n ih =>
     have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ)+(-(n : ℤ)) * (g : ℤ):=by ring
     have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ):=by ring
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hZp_g,_w]
 have hYp_sc_k : ∀ (e : Fin d) (k : Fin g),Yp.SameCycle (e,z0) (e,k):=fun e k =>
   ⟨k.val,by simpa using hYp_pow e k.val k.isLt⟩
 have hZp_sc_k : ∀ (e : Fin d) (k : Fin g),Zp.SameCycle (e,glast) (e,k):=fun e k =>
   ⟨((g - 1 - k.val : ℕ) : ℤ),by
     rw [zpow_natCast]
     have h:=hZp_pow_down e (g - 1 - k.val) (by omega)
     have heq : (⟨g - 1 - (g - 1 - k.val),by omega⟩ : Fin g)=k :=
       Fin.ext (by change g - 1 - (g - 1 - k.val)=k.val;omega)
     simpa [heq] using h⟩
 have hYp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g),Yp.SameCycle (e1,k1) (e2,k2)↔y.SameCycle e1 e2:=by
   intro e1 e2 k1 k2
   have hred : Yp.SameCycle (e1,k1) (e2,k2)↔Yp.SameCycle (e1,z0) (e2,z0) :=
     ⟨fun h => (hYp_sc_k e1 k1).trans (h.trans (hYp_sc_k e2 k2).symm),
      fun h => (hYp_sc_k e1 k1).symm.trans (h.trans (hYp_sc_k e2 k2))⟩
   rw [hred];constructor
   · rintro ⟨m,hm⟩
     let q : ℤ := m / (g : ℤ);let r : ℤ := m % (g : ℤ)
     have hm_eq : m=r+q * (g : ℤ):=by
       have:=Int.emod_add_mul_ediv m (g : ℤ);linarith
     have hr0 : 0≤ r:=Int.emod_nonneg m (by positivity)
     have hrg : r < (g : ℤ):=Int.emod_lt_of_pos m (by positivity)
     rw [hm_eq,zpow_add,Perm.mul_apply,hYp_mg] at hm;have hrn : r=(r.toNat : ℤ):=(Int.toNat_of_nonneg hr0).symm
     rw [hrn,zpow_natCast,hYp_pow ((y ^ q) e1) r.toNat (by omega)] at hm
     exact ⟨q,congrArg Prod.fst hm⟩
   · rintro ⟨n,hn⟩
     exact ⟨n * (g : ℤ),by rw [hYp_mg,hn]⟩
 have hZp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g),Zp.SameCycle (e1,k1) (e2,k2)↔z.SameCycle e1 e2:=by
   intro e1 e2 k1 k2
   have hsc0 : ∀ (e : Fin d) (k : Fin g),Zp.SameCycle (e,z0) (e,k):=fun e k =>
     (hZp_sc_k e z0).symm.trans (hZp_sc_k e k)
   have hred : Zp.SameCycle (e1,k1) (e2,k2)↔Zp.SameCycle (e1,z0) (e2,z0) :=
     ⟨fun h => (hsc0 e1 k1).trans (h.trans (hsc0 e2 k2).symm),
      fun h => (hsc0 e1 k1).symm.trans (h.trans (hsc0 e2 k2))⟩
   rw [hred];constructor
   · rintro ⟨m,hm⟩
     let q : ℤ := m / (g : ℤ);let r : ℤ := m % (g : ℤ)
     have hm_eq : m=r+q * (g : ℤ):=by
       have:=Int.emod_add_mul_ediv m (g : ℤ);linarith
     have hr0 : 0≤ r:=Int.emod_nonneg m (by positivity)
     have hrg : r < (g : ℤ):=Int.emod_lt_of_pos m (by positivity)
     rw [hm_eq,zpow_add,Perm.mul_apply,hZp_mg] at hm
     by_cases hr_zero : r=0
     · rw [hr_zero,zpow_zero,Perm.coe_one,id_eq] at hm;exact ⟨q,congrArg Prod.fst hm⟩
     · have hr1 : r=(r.toNat - 1 : ℕ)+1:=by omega
       have hr_lt : r.toNat - 1 < g:=by omega
       rw [hr1,zpow_add_one,Perm.mul_apply] at hm
       have hz_s : Zp ((z ^ q) e1,z0)=(z ((z ^ q) e1),glast):=by simp [Zp,z0]
       rw [hz_s,zpow_natCast,hZp_pow_down (z ((z ^ q) e1)) (r.toNat - 1) hr_lt] at hm;have h2:=congrArg (fun p : Fin d × Fin g => p.2.val) hm;simp [z0] at h2;omega
   · rintro ⟨n,hn⟩
     exact ⟨n * (g : ℤ),by rw [hZp_mg,hn]⟩
 have hXp_pow : ∀ (e : Fin d) (n : ℤ),(Xp ^ n) (e,z0)=((x ^ n) e,z0):=by
   intro e n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,
       zpow_add,zpow_one,Perm.mul_apply]
     simp [Xp]
   | pred n ih =>
     rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,
       zpow_add,zpow_neg_one,Perm.mul_apply]
     rw [Perm.inv_eq_iff_eq];simp [Xp]
 have hXp_sc0 : ∀ (e1 e2 : Fin d) (k : Fin g),Xp.SameCycle (e1,z0) (e2,k)↔k=z0∧x.SameCycle e1 e2:=by
   intro e1 e2 k;constructor
   · rintro ⟨n,hn⟩;rw [hXp_pow] at hn
     exact ⟨(congrArg Prod.snd hn).symm,⟨n,congrArg Prod.fst hn⟩⟩
   · rintro ⟨rfl,⟨n,hn⟩⟩;exact ⟨n,by rw [hXp_pow,hn]⟩
 have hXp_fix : ∀ (e : Fin d) (k : Fin g),k≠ z0→ Xp (e,k)=(e,k):=fun e k hk => by simp [Xp,hk]
 let φ : Fin d × Fin g ≃ Fin (d * g):=finProdFinEquiv
 let Φ : Perm (Fin d × Fin g) ≃* Perm (Fin (d * g)) :=
   MulEquiv.mk φ.permCongr (fun a b => by apply Equiv.ext;intro u;simp [Equiv.permCongr_apply])
 have hΦ_apply : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g),Φ P (φ u) = φ (P u):=fun P u => by
   simp [Φ,Equiv.permCongr_apply]
 let X := Φ Xp;let Y := Φ Yp;let Z := Φ Zp
 have hXYZ' : X * Y * Z=1:=by
   change Φ Xp * Φ Yp * Φ Zp=1;rw [← map_mul,← map_mul,hXYZ,map_one]
 have htr' : Transitive X Y Z:=by
   rw [_x hXYZ'];have htr_yz:=(_x hxyz).mp htr;let G:=Subgroup.closure ({Y,Z} : Set (Perm (Fin (d * g))))
   have hY_mem : Y ∈ G:=subset_closure (by simp)
   have hZ_mem : Z ∈ G:=subset_closure (by simp)
   have hlift_k : ∀ (e : Fin d) (k : Fin g),∃ p ∈ G,p (φ (e,z0)) = φ (e,k):=fun e k =>
     ⟨Y ^ k.val,G.pow_mem hY_mem _,by
       change (Φ Yp ^ k.val) (φ (e,z0)) = φ (e,k)
       rw [← map_pow,hΦ_apply,hYp_pow e k.val k.isLt]⟩
   have hlift_yz : ∀ p0 ∈ Subgroup.closure ({y,z} : Set (Perm (Fin d))),
       ∀ e : Fin d,∃ p ∈ G,p (φ (e,z0)) = φ (p0 e,z0):=by
     intro p0 hp0
     induction hp0 using closure_induction with
     | mem s hs =>
       intro e;rcases hs with rfl | rfl
       · exact ⟨Y ^ g,G.pow_mem hY_mem _,by
           change (Φ Yp ^ g) (φ (e,z0))=_
           rw [← map_pow,hΦ_apply,hYp_g]⟩
       · exact ⟨Z ^ g,G.pow_mem hZ_mem _,by
           change (Φ Zp ^ g) (φ (e,z0))=_
           rw [← map_pow,hΦ_apply,hZp_g]⟩
     | one => intro e;exact ⟨1,G.one_mem,rfl⟩
     | mul a b _ _ iha ihb =>
       intro e;rcases ihb e with ⟨pb,hpb,hb⟩;rcases iha (b e) with ⟨pa,hpa,ha⟩
       exact ⟨pa * pb,G.mul_mem hpa hpb,by rw [Perm.mul_apply,hb,ha];rfl⟩
     | inv a _ iha =>
       intro e;rcases iha (a⁻¹ e) with ⟨pa,hpa,ha⟩;refine ⟨pa⁻¹,G.inv_mem hpa,?_⟩;rw [Perm.inv_eq_iff_eq];simpa using ha.symm
   intro i j;rcases φ.surjective i with ⟨⟨ei,ki⟩,rfl⟩;rcases φ.surjective j with ⟨⟨ej,kj⟩,rfl⟩;rcases hlift_k ei ki with ⟨p1,hp1,h1⟩;rcases htr_yz ei ej with ⟨p0,hp0,h0⟩;rcases hlift_yz p0 hp0 ei with ⟨p2,hp2,h2⟩;rcases hlift_k ej kj with ⟨p3,hp3,h3⟩;refine ⟨p3 * p2 * p1⁻¹,G.mul_mem (G.mul_mem hp3 hp2) (G.inv_mem hp1),?_⟩;rw [Perm.mul_apply,Perm.mul_apply,Perm.inv_eq_iff_eq.mpr h1.symm,h2,h0,h3]
 have hsc_congr : ∀ (P : Perm (Fin d × Fin g)) (u v : Fin d × Fin g),
     (Φ P).SameCycle (φ u) (φ v)↔P.SameCycle u v:=by
   intro P u v;constructor
   · rintro ⟨n,hn⟩;refine ⟨n,?_⟩
     rw [← map_zpow,hΦ_apply] at hn;exact φ.injective hn
   · rintro ⟨n,hn⟩;refine ⟨n,?_⟩
     rw [← map_zpow,hΦ_apply,hn]
 have hoL_congr : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g),
     oL (Φ P) (φ u)=oL P u:=by
   intro P u;simp only [oL];refine card_bij (fun a _ => φ.symm a) ?_ ?_ ?_
   · intro a ha;rw [_k] at ha ⊢
     exact (hsc_congr P u (φ.symm a)).mp (by simpa using ha)
   · intro a1 _ a2 _ h;exact φ.symm.injective h
   · intro v hv;refine ⟨φ v,?_,φ.symm_apply_apply v⟩;rw [_k,hsc_congr];exact _k.mp hv
 have hoL_Y : ∀ (e : Fin d) (k : Fin g),oL Yp (e,k)=g * oL y e:=by
   intro e k
   have horb : _A Yp (e,k)=_A y e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_k,hYp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_Z : ∀ (e : Fin d) (k : Fin g),oL Zp (e,k)=g * oL z e:=by
   intro e k
   have horb : _A Zp (e,k)=_A z e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_k,hZp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_X0 : ∀ e : Fin d,oL Xp (e,z0)=oL x e:=by
   intro e;simp only [oL];refine card_bij (fun p _ => p.1) ?_ ?_ ?_
   · intro ⟨e',k'⟩ h;rw [_k,hXp_sc0] at h;exact _k.mpr h.2
   · intro ⟨e1,k1⟩ h1 ⟨e2,k2⟩ h2 heq;rw [_k,hXp_sc0] at h1 h2;exact Prod.ext heq (h1.1.trans h2.1.symm)
   · intro e' he';exact ⟨(e',z0),_k.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl,_k.mp he'⟩),rfl⟩
 have hoL_Xk : ∀ (e : Fin d) (k : Fin g),k≠ z0→ oL Xp (e,k)=1:=fun e k hk =>
   (_S Xp (e,k)).mpr (hXp_fix e k hk)
 have hmap_fct : ∀ (P : Perm (Fin d × Fin g)) (p : Perm (Fin d)),
     (∀ e k,oL P (e,k)=g * oL p e) →
     fullCycleType (Φ P)=(fullCycleType p).map (g * ·):=by
   intro P p hoL_P
   classical
   ext m
   by_cases hm0 : m=0
   · subst hm0
     have h1 : (fullCycleType (Φ P)).count 0=0:=count_eq_zero.mpr (fun h => by
       rcases _i h with ⟨u,hu⟩;exact (_bt _ u).ne' hu)
     have h2 : ((fullCycleType p).map (g * ·)).count 0=0:=count_eq_zero.mpr (fun h => by
       rcases Multiset.mem_map.mp h with ⟨q,hq,h0⟩;rcases _i hq with ⟨u,hu⟩;have hq_pos : 0 < q:=hu ▸ _bt p u
       exact (Nat.mul_pos (by omega : 0 < g) hq_pos).ne' h0)
     rw [h1,h2]
   have hm_pos : 0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_s]
   have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL (Φ P) u=m)).card =
       (Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1=m)).card:=by
     refine card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
     · intro u hu;rw [Finset.mem_filter] at hu ⊢;refine ⟨mem_univ _,?_⟩;have h1:=hoL_P (φ.symm u).1 (φ.symm u).2;rw [Prod.mk.eta] at h1;rw [← h1,← hoL_congr,Equiv.apply_symm_apply];exact hu.2
     · intro u1 _ u2 _ h;exact φ.symm.injective h
     · intro v hv;rw [Finset.mem_filter] at hv;refine ⟨φ v,?_,φ.symm_apply_apply v⟩;rw [Finset.mem_filter];refine ⟨mem_univ _,?_⟩;rw [hoL_congr,hoL_P];exact hv.2
   rw [hcard_eq]
   by_cases hdvd : g ∣ m
   · rcases hdvd with ⟨q,rfl⟩
     have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1=g * q) =
         (Finset.univ.filter (fun e : Fin d => oL p e=q)) ×ˢ Finset.univ:=by
       ext ⟨e,k⟩;simp [Nat.mul_right_inj (by omega : g≠ 0)]
     rw [hfilt,card_product,card_univ,Fintype.card_fin,← _s]
     have hcnt : ((fullCycleType p).map (g * ·)).count (g * q)=(fullCycleType p).count q:=by
       rw [Multiset.count_map_eq_count' (fun a => g * a) (fullCycleType p)
         (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h) q]
     rw [hcnt];ring
   · have hemp : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1=m) = ∅ := by
       rw [Finset.filter_eq_empty_iff];intro ⟨e,k⟩ _ h;exact hdvd ⟨oL p e,h.symm⟩
     have hcnt0 : ((fullCycleType p).map (g * ·)).count m=0:=count_eq_zero.mpr (fun h => by
       rcases Multiset.mem_map.mp h with ⟨q,_,hq⟩;exact hdvd ⟨q,hq.symm⟩)
     rw [hemp,Finset.card_empty,hcnt0,mul_zero]
 have hfx' : fullCycleType X=(b.card+c.card - 1)::ₘMultiset.replicate (d * g - (b.card+c.card - 1)) 1:=by
   classical
   have hX_add : fullCycleType X=fullCycleType x+Multiset.replicate (d * (g - 1)) 1:=by
     ext m
     by_cases hm0 : m=0
     · subst hm0
       have h1 : (fullCycleType X).count 0=0:=count_eq_zero.mpr (fun h => by
         rcases _i h with ⟨u,hu⟩;exact (_bt _ u).ne' hu)
       have h2 : (fullCycleType x+Multiset.replicate (d * (g - 1)) 1).count 0=0:=by
         simp only [count_add,count_replicate,one_ne_zero,↓reduceIte,add_zero]
         exact count_eq_zero.mpr (fun h => by
           rcases _i h with ⟨u,hu⟩;exact (_bt _ u).ne' hu)
       rw [h1,h2]
     have hm_pos : 0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_s,count_add,mul_add,_s]
     have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL X u=m)).card =
         (Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u=m)).card:=by
       refine card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
       · intro u hu;rw [Finset.mem_filter] at hu ⊢
         exact ⟨mem_univ _,by rw [← hoL_congr];simpa using hu.2⟩
       · intro u1 _ u2 _ h;exact φ.symm.injective h
       · intro v hv;rw [Finset.mem_filter] at hv
         exact ⟨φ v,Finset.mem_filter.mpr ⟨mem_univ _,by rw [hoL_congr];exact hv.2⟩,φ.symm_apply_apply v⟩
     rw [hcard_eq]
     by_cases hm1 : m=1
     · subst hm1
       have hpart : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u=1) =
           ((Finset.univ.filter (fun e : Fin d => oL x e=1)) ×ˢ ({z0} : Finset (Fin g))) ∪
           (Finset.univ ×ˢ (Finset.univ.erase z0)):=by
         ext ⟨e,k⟩
         simp only [Finset.mem_filter,mem_univ,true_and,mem_union,mem_product,
           Finset.mem_singleton,Finset.mem_erase]
         by_cases hk : k=z0
         · subst hk;simp [hoL_X0]
         · simp [hk,hoL_Xk e k hk]
       rw [hpart,Finset.card_union_of_disjoint,card_product,card_product,
         Finset.card_singleton,mul_one,card_univ,Fintype.card_fin,
         Finset.card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
         count_replicate_self,one_mul]
       rw [Finset.disjoint_left];intro ⟨e,k⟩ h1 h2;simp only [mem_product,Finset.mem_singleton,Finset.mem_erase] at h1 h2;exact h2.2.1 h1.2
     · have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u=m) =
           (Finset.univ.filter (fun e : Fin d => oL x e=m)) ×ˢ ({z0} : Finset (Fin g)):=by
         ext ⟨e,k⟩
         simp only [Finset.mem_filter,mem_univ,true_and,mem_product,Finset.mem_singleton]
         by_cases hk : k=z0
         · subst hk;simp [hoL_X0]
         · simp [hk,hoL_Xk e k hk,Ne.symm hm1]
       rw [hfilt,card_product,Finset.card_singleton,mul_one,count_replicate,
         if_neg (Ne.symm hm1),mul_zero,add_zero]
   rw [hX_add,hfx,cons_add,← replicate_add]
   congr 1
   have hkd : b.card+c.card - 1≤ d:=by
     have h1:=congrArg Multiset.sum hfx
     have hsumx : (fullCycleType x).sum=d:=by
       simp only [fullCycleType,sum_add,sum_replicate,smul_eq_mul,mul_one];have:=_at x;omega
     rw [hsumx] at h1;simp only [Multiset.sum_cons,sum_replicate,smul_eq_mul,mul_one] at h1;omega
   have : d - (b.card+c.card - 1)+d * (g - 1)=d * g - (b.card+c.card - 1):=by
     have hdg : d+d * (g - 1)=d * g:=by
       calc d+d * (g - 1)=d * 1+d * (g - 1):=by ring
         _=d * (1+(g - 1)):=by rw [← Nat.mul_add]
         _=d * g:=by congr 1;omega
     omega
   rw [this]
 have hcard_map : (b.map (g * ·)).card+(c.map (g * ·)).card - 1=b.card+c.card - 1:=by simp
 have hmem_w0 : w0 ∈ fullCycleType y:=by rw [hfy];exact hw0
 rcases _i hmem_w0 with ⟨e0,he0⟩
 have hYu : oL Y (φ (e0,z0))=g * w0:=by
   rw [show Y = Φ Yp from rfl,hoL_congr,hoL_Y,he0]
 have hzu : oL X (Y (φ (e0,z0)))=1:=by
   have hlt1 : z0.val+1 < g:=by change 0+1 < g;omega
   have hY_eq : Y (φ (e0,z0)) = φ (e0,⟨1,hlt1⟩):=by
     rw [show Y = Φ Yp from rfl,hΦ_apply]
     congr 1
     change (if h : z0.val+1 < g then (e0,⟨z0.val+1,h⟩) else (y e0,z0))=_;rw [dif_pos hlt1]
   rw [hY_eq,show X = Φ Xp from rfl,hoL_congr]
   exact hoL_Xk e0 ⟨1,hlt1⟩ (fun h => by have:=congrArg Fin.val h;change 1=0 at this;omega)
 refine ⟨X,Y,Z,φ (gf,z0),φ (e0,z0),hXYZ',htr',?_,?_,?_,?_,hYu,hzu,?_,?_⟩
 · rw [hcard_map,show X = Φ Xp from rfl,hoL_congr,hoL_X0,hgoL]
 · rw [hcard_map];exact hfx'
 · rw [← hfy];exact hmap_fct Yp y hoL_Y
 · rw [← hfz];exact hmap_fct Zp z hoL_Z
 · intro u;rcases φ.surjective u with ⟨⟨e,k⟩,rfl⟩;rcases hyf e with ⟨w,hw1,hw2⟩;refine ⟨φ (w,glast),(hsc_congr Yp _ _).mpr ((hYp_sc_iff e w k glast).mpr hw1),?_⟩
   have hYw : Y (φ (w,glast)) = φ (y w,z0):=by
     rw [show Y = Φ Yp from rfl,hΦ_apply]
     congr 1
     change (if h : glast.val+1 < g then (w,⟨glast.val+1,h⟩) else (y w,z0))=(y w,z0);rw [dif_neg hnot_glast]
   rw [hYw,hsc_congr,hXp_sc0];exact ⟨rfl,hw2⟩
 · intro u;rcases φ.surjective u with ⟨⟨e,k⟩,rfl⟩;rcases hzf e with ⟨w,hw1,hw2⟩;refine ⟨φ (w,glast),(hsc_congr Zp _ _).mpr ((hZp_sc_iff e w k glast).mpr hw1),?_⟩
   have hYw : Y (φ (w,glast)) = φ (y w,z0):=by
     rw [show Y = Φ Yp from rfl,hΦ_apply]
     congr 1
     change (if h : glast.val+1 < g then (w,⟨glast.val+1,h⟩) else (y w,z0))=(y w,z0);rw [dif_neg hnot_glast]
   rw [hYw,hsc_congr,hXp_sc0];exact ⟨rfl,hw2⟩

private lemma _ba (r : ℕ) :
   ∀ {d k s1 s2 : ℕ} {b c : Multiset ℕ},
   k≤ d →
   (∃ (x y z : Perm (Fin d)) (g u u0 : Fin d),
     x * y * z=1∧Transitive x y z ∧
     oL x g=k ∧
     fullCycleType x=k::ₘMultiset.replicate (d - k) 1 ∧
     fullCycleType y=s1::ₘb∧fullCycleType z=s2::ₘc ∧
     oL y u=s1∧oL z u=s2 ∧
     oL y u0=s1∧oL x (y u0)=1∧y.SameCycle u u0 ∧
     (∀ v : Fin d,∃ w : Fin d,y.SameCycle v w∧x.SameCycle g (y w)) ∧
     (∀ v : Fin d,∃ w : Fin d,z.SameCycle v w∧x.SameCycle g (y w))) →
   ∃ (x y z : Perm (Fin (d+r))) (g u u0 : Fin (d+r)),
     x * y * z=1∧Transitive x y z ∧
     oL x g=k ∧
     fullCycleType x=k::ₘMultiset.replicate (d+r - k) 1 ∧
     fullCycleType y=(s1+r)::ₘb∧fullCycleType z=(s2+r)::ₘc ∧
     oL y u=s1+r∧oL z u=s2+r ∧
     oL y u0=s1+r∧oL x (y u0)=1∧y.SameCycle u u0 ∧
     (∀ v : Fin (d+r),∃ w : Fin (d+r),y.SameCycle v w∧x.SameCycle g (y w)) ∧
     (∀ v : Fin (d+r),∃ w : Fin (d+r),z.SameCycle v w∧x.SameCycle g (y w)):=by
 induction r with
 | zero =>
   intro d k s1 s2 b c _ h;simpa using h
 | succ r ih =>
   intro d k s1 s2 b c hk h
   rcases ih hk h with ⟨x,y,z,g,u,u0,hxyz,htr,hgoL,hfx,hfy,hfz,hyu,hzu,hyu0,hxu0,
     hyuu0,hyf,hzf⟩
   rcases _aK hxyz htr u with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,_,hy_sc,_,hz_sc⟩;let t:=swap u.succ (0 : Fin (d+r+1));let x1:=t * _g x * t;let y1:=t * _g y;let z1:=_g z * t;let g1:=t g.succ
   have hsc_x1 : ∀ a b : Fin (d+r+1),x1.SameCycle a b↔(_g x).SameCycle (t a) (t b):=by
     intro a b
     have hconj : x1=t * _g x * t⁻¹ := by simp [x1,t]
     rw [hconj];constructor
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1 : (t * _g x * t⁻¹) ^ n=t * (_g x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply] at hn;have h2:=congrArg t hn
       have hti : t⁻¹ a=t a:=by simp [t]
       rw [hti] at h2;simpa [t] using h2
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1 : (t * _g x * t⁻¹) ^ n=t * (_g x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply]
       have hti : t⁻¹ a=t a:=by simp [t]
       rw [hti,hn];simp [t]
   have hoL_x1 : ∀ a : Fin (d+r),oL x1 (t a.succ)=oL x a:=by
     intro a
     have hcard : (_A x1 (t a.succ)).card=(_A (_g x) a.succ).card:=by
       refine card_bij (fun v _ => t v) ?_ ?_ ?_
       · intro v hv;rw [_k] at hv ⊢;rw [hsc_x1] at hv;simpa [t] using hv
       · intro v1 _ v2 _ hv;exact t.injective hv
       · intro v hv;rw [_k] at hv
         refine ⟨t v,?_,by simp [t]⟩
         rw [_k,hsc_x1];simpa [t] using hv
     rw [oL,hcard,← oL,_n]
   have hfx1' : fullCycleType x1=k::ₘMultiset.replicate (d+(r+1) - k) 1:=by
     rw [hfx1,hfx]
     have hrep : Multiset.replicate (d+r - k) 1+{1}=Multiset.replicate (d+(r+1) - k) 1:=by
       rw [add_comm,singleton_add,← Multiset.replicate_succ];congr 1;omega
     rw [cons_add,hrep]
   have hfy1' : fullCycleType y1=(s1+(r+1))::ₘb:=by
     rw [hfy,hyu] at hfy1
     have h2 : fullCycleType y1+{s1+r}=((s1+(r+1))::ₘb)+{s1+r}:=by
       rw [hfy1,show s1+r+1=s1+(r+1) by omega]
       simp only [← singleton_add];abel
     exact add_right_cancel h2
   have hfz1' : fullCycleType z1=(s2+(r+1))::ₘc:=by
     rw [hfz,hzu] at hfz1
     have h2 : fullCycleType z1+{s2+r}=((s2+(r+1))::ₘc)+{s2+r}:=by
       rw [hfz1,show s2+r+1=s2+(r+1) by omega]
       simp only [← singleton_add];abel
     exact add_right_cancel h2
   have hy_face_lift : ∀ e : Fin (d+r),x.SameCycle g (y e)→ x1.SameCycle g1 (y1 e.succ):=by
     intro e he;rw [hsc_x1]
     have h1 : t g1=g.succ:=by simp [g1,t]
     have h2 : t (y1 e.succ)=(y e).succ:=by simp [y1,t,_l]
     rw [h1,h2,_a6];exact he
   have h0_y : y1.SameCycle 0 u.succ:=⟨1,by simp [y1,t,_p]⟩
   have h0_z : z1.SameCycle u.succ 0:=⟨1,by simp [z1,t,_p]⟩
   have hx_u0_oL : oL x1 (y1 u0.succ)=1:=by
     have hy1_eq : y1 u0.succ=t (y u0).succ:=by simp [y1,_l]
     rw [hy1_eq,hoL_x1,hxu0]
   refine ⟨x1,y1,z1,g1,u.succ,u0.succ,hxyz1,htr1,by rw [hoL_x1,hgoL],hfx1',hfy1',hfz1',
     by rw [(hy_sc u (SameCycle.refl _ _)).1,hyu];omega,
     by rw [(hz_sc u (SameCycle.refl _ _)).1,hzu];omega,
     by rw [(hy_sc u0 hyuu0).1,hyu0];omega,
     hx_u0_oL,(_j y u u u0).mpr hyuu0,?_,?_⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_y.trans ((_j y u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hyf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_j y u e w).mpr hw1,hy_face_lift w hw2⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_z.symm.trans ((_d z u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hzf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_d z u e w).mpr hw1,hy_face_lift w hw2⟩

private lemma _a0 {d w y0 : ℕ} {b c : Multiset ℕ}
   (hw : 2≤ w) (hwy : w < y0) (hk_le : b.card+c.card≤ d)
   (ht : _F d b ((y0 - w)::ₘc)) :
   _t (d+w) (w::ₘb) (y0::ₘc) w:=by
 rcases ht with ⟨x,y,z,g,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 have hmem : y0 - w ∈ fullCycleType z:=by rw [hfz];exact mem_cons_self _ _
 rcases _i hmem with ⟨u0,hu0⟩;rcases hzf u0 with ⟨u,hu_sc,hu_face⟩
 have hu_oL : oL z u=y0 - w:=by rw [← _e hu_sc,hu0]
 have hxu_oL : oL x (y u)=b.card+((y0 - w)::ₘc).card - 1:=by
   rw [← _e hu_face,hgoL]
 rcases _bC hxyz htr u with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,hy0,hz0,_,_,_,_⟩;let x1:=_g x * swap (y u).succ (0 : Fin (d+1));let y1:=_g y;let z1:=swap u.succ (0 : Fin (d+1)) * _g z;let g1 : Fin (d+1):=g.succ
 have hL : b.card+((y0 - w)::ₘc).card - 1=b.card+c.card:=by simp
 rw [hL] at hfx hgoL hxu_oL
 have hg1_oL : oL x1 g1=b.card+c.card+1:=by
   have hsc_gu : x1.SameCycle g1 (y u).succ:=(_d x (y u) g (y u)).mpr hu_face
   rw [_e hsc_gu,_B (_g x) (_b x (y u)),
     _n,_v,hxu_oL]
 have hfx1' : fullCycleType x1=(b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1:=by
   rw [hfx,hxu_oL] at hfx1
   have hsub : d+1 - (b.card+c.card+1)=d - (b.card+c.card):=by omega
   have h2 : fullCycleType x1+{b.card+c.card} =
       ((b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1)+{b.card+c.card}:=by
     rw [hfx1,hsub];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfy1' : fullCycleType y1=1::ₘb:=by
   rw [hfy1,hfy,add_comm,singleton_add]
 have hfz1' : fullCycleType z1=(y0 - w+1)::ₘc:=by
   rw [hfz,hu_oL] at hfz1
   have h2 : fullCycleType z1+{y0 - w}=((y0 - w+1)::ₘc)+{y0 - w}:=by
     rw [hfz1];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hz0' : oL z1 0=y0 - w+1:=by rw [hz0,hu_oL]
 have hx1_g0 : x1.SameCycle g1 0:=by
   have hsc_gu : x1.SameCycle g1 (y u).succ:=(_d x (y u) g (y u)).mpr hu_face
   exact hsc_gu.trans ⟨1,by simp [x1,_p]⟩
 have hyf1 : ∀ v : Fin (d+1),∃ e : Fin (d+1),y1.SameCycle v e∧x1.SameCycle g1 (y1 e):=by
   intro v
   refine Fin.cases ⟨0,SameCycle.refl _ _,by simpa [y1,_p] using hx1_g0⟩ (fun e => ?_) v
   rcases hyf e with ⟨w0,hw1,hw2⟩
   exact ⟨w0.succ,(_a6 y e w0).mpr hw1,
     by simpa [y1,_l] using (_d x (y u) g (y w0)).mpr hw2⟩
 have hzf1 : ∀ v : Fin (d+1),∃ e : Fin (d+1),z1.SameCycle v e∧x1.SameCycle g1 (y1 e):=by
   intro v
   refine Fin.cases ⟨0,SameCycle.refl _ _,by simpa [y1,_p] using hx1_g0⟩ (fun e => ?_) v
   rcases hzf e with ⟨w0,hw1,hw2⟩
   exact ⟨w0.succ,(_j z u e w0).mpr hw1,
     by simpa [y1,_l] using (_d x (y u) g (y w0)).mpr hw2⟩

 rcases _aK hxyz1 htr1 (0 : Fin (d+1)) with
   ⟨hxyz2,htr2,hfx2,hfy2,hfz2,_,hy2_sc,_,hz2_sc⟩
 let t2:=swap (0 : Fin (d+1)).succ (0 : Fin (d+1+1));let x2:=t2 * _g x1 * t2;let y2:=t2 * _g y1;let z2:=_g z1 * t2;let g2:=t2 g1.succ
 have hsc_x2 : ∀ a b : Fin (d+1+1),x2.SameCycle a b↔(_g x1).SameCycle (t2 a) (t2 b):=by
   intro a b
   have hconj : x2=t2 * _g x1 * t2⁻¹ := by simp [x2,t2]
   rw [hconj];constructor
   · rintro ⟨n,hn⟩
     refine ⟨n,?_⟩;have h1 : (t2 * _g x1 * t2⁻¹) ^ n=t2 * (_g x1) ^ n * t2⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply] at hn;have h2:=congrArg t2 hn
     have hti : t2⁻¹ a=t2 a:=by simp [t2]
     rw [hti] at h2;simpa [t2] using h2
   · rintro ⟨n,hn⟩
     refine ⟨n,?_⟩;have h1 : (t2 * _g x1 * t2⁻¹) ^ n=t2 * (_g x1) ^ n * t2⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply]
     have hti : t2⁻¹ a=t2 a:=by simp [t2]
     rw [hti,hn];simp [t2]
 have hoL_x2 : ∀ a : Fin (d+1),oL x2 (t2 a.succ)=oL x1 a:=by
   intro a
   have hcard : (_A x2 (t2 a.succ)).card=(_A (_g x1) a.succ).card:=by
     refine card_bij (fun v _ => t2 v) ?_ ?_ ?_
     · intro v hv;rw [_k] at hv ⊢;rw [hsc_x2] at hv;simpa [t2] using hv
     · intro v1 _ v2 _ hv;exact t2.injective hv
     · intro v hv;rw [_k] at hv
       refine ⟨t2 v,?_,by simp [t2]⟩
       rw [_k,hsc_x2];simpa [t2] using hv
   rw [oL,hcard,← oL,_n]
 have hx2_fix_y20 : oL x2 (y2 0)=1:=by
   have hy20_eq : y2 0=(0 : Fin (d+1)).succ:=by simp [y2,t2,_p]
   rw [hy20_eq]
   exact (_S x2 _).mpr (by simp [x2,t2,_p])
 have hfx2' : fullCycleType x2 =
     (b.card+c.card+1)::ₘMultiset.replicate (d+1+1 - (b.card+c.card+1)) 1:=by
   rw [hfx2,hfx1']
   have hrep : Multiset.replicate (d+1 - (b.card+c.card+1)) 1+{1} =
       Multiset.replicate (d+1+1 - (b.card+c.card+1)) 1:=by
     rw [add_comm,singleton_add,← Multiset.replicate_succ];congr 1;omega
   rw [cons_add,hrep]
 have hfy2' : fullCycleType y2=2::ₘb:=by
   rw [hfy1',hy0] at hfy2
   have h2 : fullCycleType y2+{1}=(2::ₘb)+{1}:=by
     rw [hfy2];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfz2' : fullCycleType z2=(y0 - w+2)::ₘc:=by
   rw [hfz1',hz0'] at hfz2
   have h2 : fullCycleType z2+{y0 - w+1}=((y0 - w+2)::ₘc)+{y0 - w+1}:=by
     rw [hfz2,show y0 - w+1+1=y0 - w+2 by omega]
     simp only [← singleton_add];abel
   exact add_right_cancel h2
 have h0_y2 : y2.SameCycle 0 (0 : Fin (d+1)).succ:=⟨1,by simp [y2,t2,_p]⟩
 have h0_z2 : z2.SameCycle (0 : Fin (d+1)).succ 0:=⟨1,by simp [z2,t2,_p]⟩
 have hy2_0' : oL y2 0=2:=by
   rw [_e h0_y2,(hy2_sc 0 (SameCycle.refl _ _)).1,hy0]
 have hz2_0' : oL z2 0=y0 - w+2:=by
   rw [← _e h0_z2,(hz2_sc 0 (SameCycle.refl _ _)).1,hz0']
 have hy2_face_lift : ∀ e : Fin (d+1),x1.SameCycle g1 (y1 e)→ x2.SameCycle g2 (y2 e.succ):=by
   intro e he;rw [hsc_x2]
   have h1 : t2 g2=g1.succ:=by simp [g2,t2]
   have h2 : t2 (y2 e.succ)=(y1 e).succ:=by simp [y2,t2,_l]
   rw [h1,h2,_a6];exact he
 have hyf2 : ∀ v : Fin (d+1+1),∃ e : Fin (d+1+1),y2.SameCycle v e∧x2.SameCycle g2 (y2 e):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · rcases hyf1 0 with ⟨w0,hw1,hw2⟩;exact ⟨w0.succ,h0_y2.trans ((_j y1 0 0 w0).mpr hw1),hy2_face_lift w0 hw2⟩
   · rcases hyf1 e with ⟨w0,hw1,hw2⟩;exact ⟨w0.succ,(_j y1 0 e w0).mpr hw1,hy2_face_lift w0 hw2⟩
 have hzf2 : ∀ v : Fin (d+1+1),∃ e : Fin (d+1+1),z2.SameCycle v e∧x2.SameCycle g2 (y2 e):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · rcases hzf1 0 with ⟨w0,hw1,hw2⟩;exact ⟨w0.succ,h0_z2.symm.trans ((_d z1 0 0 w0).mpr hw1),hy2_face_lift w0 hw2⟩
   · rcases hzf1 e with ⟨w0,hw1,hw2⟩;exact ⟨w0.succ,(_d z1 0 e w0).mpr hw1,hy2_face_lift w0 hw2⟩
 rcases _ba (w - 2) (by omega : b.card+c.card+1≤ d+1+1)
   ⟨x2,y2,z2,g2,0,0,hxyz2,htr2,by rw [hoL_x2,hg1_oL],hfx2',hfy2',hfz2',
     hy2_0',hz2_0',hy2_0',hx2_fix_y20,SameCycle.refl _ _,hyf2,hzf2⟩ with
   ⟨xf,yf,zf,gf,_,uf,hxyzf,htrf,hgfoL,hfxf,hfyf,hfzf,_,_,hyuf,hxuf,_,hyff,hzff⟩
 have hdim : d+1+1+(w - 2)=d+w:=by omega
 have hcard : (w::ₘb).card+(y0::ₘc).card - 1=b.card+c.card+1:=by
   simp only [card_cons];omega
 have hw_eq : 2+(w - 2)=w:=by omega
 have hy0_eq : y0 - w+2+(w - 2)=y0:=by omega
 rw [hw_eq] at hfyf hyuf;rw [hy0_eq] at hfzf;rw [← hcard] at hgfoL hfxf;exact _a4 hdim ⟨xf,yf,zf,gf,uf,hxyzf,htrf,hgfoL,hfxf,hfyf,hfzf,hyuf,hxuf,hyff,hzff⟩

private lemma _au (r : ℕ) :
   ∀ {d k s1 s2 w : ℕ} {b c : Multiset ℕ},
   k≤ d →
   (∃ (x y z : Perm (Fin d)) (g u u0 : Fin d),
     x * y * z=1∧Transitive x y z ∧
     oL x g=k ∧
     fullCycleType x=k::ₘMultiset.replicate (d - k) 1 ∧
     fullCycleType y=s1::ₘb∧fullCycleType z=s2::ₘc ∧
     oL y u=s1∧oL z u=s2 ∧
     oL y u0=w∧oL x (y u0)=1 ∧ ¬ y.SameCycle u u0 ∧
     (∀ v : Fin d,∃ e : Fin d,y.SameCycle v e∧x.SameCycle g (y e)) ∧
     (∀ v : Fin d,∃ e : Fin d,z.SameCycle v e∧x.SameCycle g (y e))) →
   ∃ (x y z : Perm (Fin (d+r))) (g u u0 : Fin (d+r)),
     x * y * z=1∧Transitive x y z ∧
     oL x g=k ∧
     fullCycleType x=k::ₘMultiset.replicate (d+r - k) 1 ∧
     fullCycleType y=(s1+r)::ₘb∧fullCycleType z=(s2+r)::ₘc ∧
     oL y u=s1+r∧oL z u=s2+r ∧
     oL y u0=w∧oL x (y u0)=1 ∧ ¬ y.SameCycle u u0 ∧
     (∀ v : Fin (d+r),∃ e : Fin (d+r),y.SameCycle v e∧x.SameCycle g (y e)) ∧
     (∀ v : Fin (d+r),∃ e : Fin (d+r),z.SameCycle v e∧x.SameCycle g (y e)):=by
 induction r with
 | zero =>
   intro d k s1 s2 w b c _ h;simpa using h
 | succ r ih =>
   intro d k s1 s2 w b c hk h
   rcases ih hk h with ⟨x,y,z,g,u,u0,hxyz,htr,hgoL,hfx,hfy,hfz,hyu,hzu,hyu0,hxu0,
     hne_sc,hyf,hzf⟩
   rcases _aK hxyz htr u with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,hy_other1,hy_sc,_,hz_sc⟩;let t:=swap u.succ (0 : Fin (d+r+1));let x1:=t * _g x * t;let y1:=t * _g y;let z1:=_g z * t;let g1:=t g.succ
   have hsc_x1 : ∀ a b : Fin (d+r+1),x1.SameCycle a b↔(_g x).SameCycle (t a) (t b):=by
     intro a b
     have hconj : x1=t * _g x * t⁻¹ := by simp [x1,t]
     rw [hconj];constructor
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1 : (t * _g x * t⁻¹) ^ n=t * (_g x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply] at hn;have h2:=congrArg t hn
       have hti : t⁻¹ a=t a:=by simp [t]
       rw [hti] at h2;simpa [t] using h2
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1 : (t * _g x * t⁻¹) ^ n=t * (_g x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply]
       have hti : t⁻¹ a=t a:=by simp [t]
       rw [hti,hn];simp [t]
   have hoL_x1 : ∀ a : Fin (d+r),oL x1 (t a.succ)=oL x a:=by
     intro a
     have hcard : (_A x1 (t a.succ)).card=(_A (_g x) a.succ).card:=by
       refine card_bij (fun v _ => t v) ?_ ?_ ?_
       · intro v hv;rw [_k] at hv ⊢;rw [hsc_x1] at hv;simpa [t] using hv
       · intro v1 _ v2 _ hv;exact t.injective hv
       · intro v hv;rw [_k] at hv
         refine ⟨t v,?_,by simp [t]⟩
         rw [_k,hsc_x1];simpa [t] using hv
     rw [oL,hcard,← oL,_n]
   have hfx1' : fullCycleType x1=k::ₘMultiset.replicate (d+(r+1) - k) 1:=by
     rw [hfx1,hfx]
     have hrep : Multiset.replicate (d+r - k) 1+{1}=Multiset.replicate (d+(r+1) - k) 1:=by
       rw [add_comm,singleton_add,← Multiset.replicate_succ];congr 1;omega
     rw [cons_add,hrep]
   have hfy1' : fullCycleType y1=(s1+(r+1))::ₘb:=by
     rw [hfy,hyu] at hfy1
     have h2 : fullCycleType y1+{s1+r}=((s1+(r+1))::ₘb)+{s1+r}:=by
       rw [hfy1,show s1+r+1=s1+(r+1) by omega]
       simp only [← singleton_add];abel
     exact add_right_cancel h2
   have hfz1' : fullCycleType z1=(s2+(r+1))::ₘc:=by
     rw [hfz,hzu] at hfz1
     have h2 : fullCycleType z1+{s2+r}=((s2+(r+1))::ₘc)+{s2+r}:=by
       rw [hfz1,show s2+r+1=s2+(r+1) by omega]
       simp only [← singleton_add];abel
     exact add_right_cancel h2
   have hy_face_lift : ∀ e : Fin (d+r),x.SameCycle g (y e)→ x1.SameCycle g1 (y1 e.succ):=by
     intro e he;rw [hsc_x1]
     have h1 : t g1=g.succ:=by simp [g1,t]
     have h2 : t (y1 e.succ)=(y e).succ:=by simp [y1,t,_l]
     rw [h1,h2,_a6];exact he
   have h0_y : y1.SameCycle 0 u.succ:=⟨1,by simp [y1,t,_p]⟩
   have h0_z : z1.SameCycle u.succ 0:=⟨1,by simp [z1,t,_p]⟩
   have hx_u0_oL : oL x1 (y1 u0.succ)=1:=by
     have hy1_eq : y1 u0.succ=t (y u0).succ:=by simp [y1,_l]
     rw [hy1_eq,hoL_x1,hxu0]
   refine ⟨x1,y1,z1,g1,u.succ,u0.succ,hxyz1,htr1,by rw [hoL_x1,hgoL],hfx1',hfy1',hfz1',
     by rw [(hy_sc u (SameCycle.refl _ _)).1,hyu];omega,
     by rw [(hz_sc u (SameCycle.refl _ _)).1,hzu];omega,
     by rw [(hy_other1 u0 hne_sc).1,hyu0],hx_u0_oL,(hy_other1 u0 hne_sc).2,?_,?_⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hyf u with ⟨e0,he1,he2⟩;exact ⟨e0.succ,h0_y.trans ((_j y u u e0).mpr he1),hy_face_lift e0 he2⟩
     · rcases hyf e with ⟨e0,he1,he2⟩;exact ⟨e0.succ,(_j y u e e0).mpr he1,hy_face_lift e0 he2⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hzf u with ⟨e0,he1,he2⟩;exact ⟨e0.succ,h0_z.symm.trans ((_d z u u e0).mpr he1),hy_face_lift e0 he2⟩
     · rcases hzf e with ⟨e0,he1,he2⟩;exact ⟨e0.succ,(_d z u e e0).mpr he1,hy_face_lift e0 he2⟩

private lemma _aw {d m y0 w : ℕ} {b c : Multiset ℕ}
   (hm : 1≤ m) (hmy : m < y0) (hL2 : 2≤ b.card+c.card) (hk_le : b.card+c.card≤ d)
   (ht : _t d b ((y0 - m)::ₘc) w) :
   _t (d+m) (m::ₘb) (y0::ₘc) w:=by
 rcases ht with ⟨x,y,z,g,ud,hxyz,htr,hgoL,hfx,hfy,hfz,hyud,hxud,hyf,hzf⟩
 have hL : b.card+((y0 - m)::ₘc).card - 1=b.card+c.card:=by simp
 rw [hL] at hfx hgoL
 have hmem : y0 - m ∈ fullCycleType z:=by rw [hfz];exact mem_cons_self _ _
 rcases _i hmem with ⟨u0,hu0⟩;rcases hzf u0 with ⟨u,hu_sc,hu_face⟩
 have hu_oL : oL z u=y0 - m:=by rw [← _e hu_sc,hu0]
 have hxu_oL : oL x (y u)=b.card+c.card:=by rw [← _e hu_face,hgoL]
 rcases _bC hxyz htr u with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,hy0,hz0,_,_,_,hy_sc1⟩;let x1:=_g x * swap (y u).succ (0 : Fin (d+1));let y1:=_g y;let z1:=swap u.succ (0 : Fin (d+1)) * _g z;let g1 : Fin (d+1):=g.succ
 have hg1_oL : oL x1 g1=b.card+c.card+1:=by
   have hsc_gu : x1.SameCycle g1 (y u).succ:=(_d x (y u) g (y u)).mpr hu_face
   rw [_e hsc_gu,_B (_g x) (_b x (y u)),
     _n,_v,hxu_oL]
 have hfx1' : fullCycleType x1=(b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1:=by
   rw [hfx,hxu_oL] at hfx1
   have hsub : d+1 - (b.card+c.card+1)=d - (b.card+c.card):=by omega
   have h2 : fullCycleType x1+{b.card+c.card} =
       ((b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1)+{b.card+c.card}:=by
     rw [hfx1,hsub];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfy1' : fullCycleType y1=1::ₘb:=by
   rw [hfy1,hfy,add_comm,singleton_add]
 have hfz1' : fullCycleType z1=(y0 - m+1)::ₘc:=by
   rw [hfz,hu_oL] at hfz1
   have h2 : fullCycleType z1+{y0 - m}=((y0 - m+1)::ₘc)+{y0 - m}:=by
     rw [hfz1];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hz0' : oL z1 0=y0 - m+1:=by rw [hz0,hu_oL]
 have hx1_g0 : x1.SameCycle g1 0:=by
   have hsc_gu : x1.SameCycle g1 (y u).succ:=(_d x (y u) g (y u)).mpr hu_face
   exact hsc_gu.trans ⟨1,by simp [x1,_p]⟩
 have hne_x : ¬ x.SameCycle (y u) (y ud):=fun h => by
   have:=_e h;omega
 have hx1_ud : oL x1 (y1 ud.succ)=1:=by
   have hy1ud : y1 ud.succ=(y ud).succ:=_l y ud;rw [hy1ud]
   have hna : ¬ (_g x).SameCycle (y u).succ (y ud).succ:=fun h =>
     hne_x ((_h x _ _).mp h)
   have hnb : ¬ (_g x).SameCycle (0 : Fin (d+1)) (y ud).succ:=fun h =>
     _b x (y ud) h.symm
   rw [_a1 (_g x) hna hnb,_n,hxud]
 have hy1_ud : oL y1 ud.succ=w:=by rw [(hy_sc1 ud).1,hyud]
 have hy1_ne0 : ¬ y1.SameCycle 0 ud.succ:=fun h => _b y ud h.symm
 have hyf1 : ∀ v : Fin (d+1),∃ e : Fin (d+1),y1.SameCycle v e∧x1.SameCycle g1 (y1 e):=by
   intro v
   refine Fin.cases ⟨0,SameCycle.refl _ _,by simpa [y1,_p] using hx1_g0⟩ (fun e => ?_) v
   rcases hyf e with ⟨w0,hw1,hw2⟩
   exact ⟨w0.succ,(_a6 y e w0).mpr hw1,
     by simpa [y1,_l] using (_d x (y u) g (y w0)).mpr hw2⟩
 have hzf1 : ∀ v : Fin (d+1),∃ e : Fin (d+1),z1.SameCycle v e∧x1.SameCycle g1 (y1 e):=by
   intro v
   refine Fin.cases ⟨0,SameCycle.refl _ _,by simpa [y1,_p] using hx1_g0⟩ (fun e => ?_) v
   rcases hzf e with ⟨w0,hw1,hw2⟩
   exact ⟨w0.succ,(_j z u e w0).mpr hw1,
     by simpa [y1,_l] using (_d x (y u) g (y w0)).mpr hw2⟩
 rcases _au (m - 1) (by omega : b.card+c.card+1≤ d+1)
   ⟨x1,y1,z1,g1,0,ud.succ,hxyz1,htr1,hg1_oL,hfx1',hfy1',hfz1',hy0,hz0',
     hy1_ud,hx1_ud,hy1_ne0,hyf1,hzf1⟩ with
   ⟨xf,yf,zf,gf,_,uf,hxyzf,htrf,hgfoL,hfxf,hfyf,hfzf,_,_,hyuf,hxuf,_,hyff,hzff⟩
 have hdim : d+1+(m - 1)=d+m:=by omega
 have hcard : (m::ₘb).card+(y0::ₘc).card - 1=b.card+c.card+1:=by
   simp only [card_cons];omega
 have hm_eq : 1+(m - 1)=m:=by omega
 have hy0_eq : y0 - m+1+(m - 1)=y0:=by omega
 rw [hm_eq] at hfyf;rw [hy0_eq] at hfzf;rw [← hcard] at hgfoL hfxf;exact _a4 hdim ⟨xf,yf,zf,gf,uf,hxyzf,htrf,hgfoL,hfxf,hfyf,hfzf,hyuf,hxuf,hyff,hzff⟩

private lemma _aQ {d k : ℕ} (p : Perm (Fin d)) (u0 : Fin d)
   (hcnt : 2≤ (fullCycleType p).count k) (hk : 0 < k) :
   ∃ u : Fin d,oL p u=k ∧ ¬ p.SameCycle u u0:=by
 by_contra hno
 push Not at hno
 have hsub : Finset.univ.filter (fun v : Fin d => oL p v=k) ⊆ _A p u0:=by
   intro v hv;rw [Finset.mem_filter] at hv;exact _k.mpr (hno v hv.2).symm
 have hle:=Finset.card_le_card hsub;rw [← _s p k] at hle
 by_cases hu0 : oL p u0=k
 · change k * (fullCycleType p).count k≤ oL p u0 at hle;rw [hu0] at hle;nlinarith
 · have hemp : Finset.univ.filter (fun v : Fin d => oL p v=k) = ∅ := by
     rw [Finset.eq_empty_iff_forall_notMem];intro v hv;rw [Finset.mem_filter] at hv;have hsc:=hno v hv.2
     exact hu0 (by rw [← _e hsc,hv.2])
   have h0:=_s p k;rw [hemp,Finset.card_empty] at h0;nlinarith

private lemma _al {d m x0 w : ℕ} {b c : Multiset ℕ}
   (hm : 1≤ m) (hmx : m < x0) (hw_in : w ∈ b) (hL2 : 2≤ b.card+c.card)
   (hk_le : b.card+c.card≤ d)
   (ht : _t d ((x0 - m)::ₘb) c w) :
   _t (d+m) (x0::ₘb) (m::ₘc) w:=by
 rcases ht with ⟨x,y,z,g,ud,hxyz,htr,hgoL,hfx,hfy,hfz,hyud,hxud,hyf,hzf⟩
 have hL : ((x0 - m)::ₘb).card+c.card - 1=b.card+c.card:=by simp
 rw [hL] at hfx hgoL
 have hu_ex : ∃ u : Fin d,oL y u=x0 - m ∧ ¬ y.SameCycle u ud:=by
   by_cases hxw : x0 - m=w
   · have hcnt : 2≤ (fullCycleType y).count (x0 - m):=by
       rw [hfy,Multiset.count_cons_self];have h1 : 1≤ b.count (x0 - m):=count_pos.mpr (hxw ▸ hw_in);omega
     exact _aQ y ud hcnt (by omega)
   · have hmem : x0 - m ∈ fullCycleType y:=by rw [hfy];exact mem_cons_self _ _
     rcases _i hmem with ⟨u,hu⟩
     exact ⟨u,hu,fun h => hxw (by rw [← hu,_e h,hyud])⟩
 rcases hu_ex with ⟨u0,hu0,hne_u0⟩;rcases hyf u0 with ⟨u,hu_sc,hu_face⟩
 have hu_oL : oL y u=x0 - m:=by rw [← _e hu_sc,hu0]
 have hne_sc : ¬ y.SameCycle u ud:=fun h => hne_u0 (hu_sc.trans h)
 have hxu_oL : oL x (y u)=b.card+c.card:=by rw [← _e hu_face,hgoL]
 rcases _aL hxyz htr u with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,hy0,hz0,hy_sc0,hy_other1,hy_same1,hz_sc1⟩;let x1:=_g x * swap (y u).succ (0 : Fin (d+1));let y1:=_g y * swap u.succ (0 : Fin (d+1));let z1:=_g z;let g1 : Fin (d+1):=g.succ
 have hg1_sc_yu : x1.SameCycle g1 (y u).succ :=
   (_d x (y u) g (y u)).mpr hu_face
 have hg1_oL : oL x1 g1=b.card+c.card+1:=by
   rw [_e hg1_sc_yu,_B (_g x) (_b x (y u)),
     _n,_v,hxu_oL]
 have hfx1' : fullCycleType x1=(b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1:=by
   rw [hfx,hxu_oL] at hfx1
   have hsub : d+1 - (b.card+c.card+1)=d - (b.card+c.card):=by omega
   have h2 : fullCycleType x1+{b.card+c.card} =
       ((b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1)+{b.card+c.card}:=by
     rw [hfx1,hsub];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfy1' : fullCycleType y1=(x0 - m+1)::ₘb:=by
   rw [hfy,hu_oL] at hfy1
   have h2 : fullCycleType y1+{x0 - m}=((x0 - m+1)::ₘb)+{x0 - m}:=by
     rw [hfy1];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfz1' : fullCycleType z1=1::ₘc:=by
   rw [hfz1,hfz,add_comm,singleton_add]
 have hy0' : oL y1 0=x0 - m+1:=by rw [hy0,hu_oL]
 have hne_u_ud : ud≠ u:=fun h => hne_sc (h ▸ SameCycle.refl _ _)
 have hy1_ud_eq : y1 ud.succ=(y ud).succ:=by
   have hne1 : ud.succ≠ u.succ:=fun h => hne_u_ud (Fin.succ_injective _ h);simp [y1,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero _),_l]
 have hne_x : ¬ x.SameCycle (y u) (y ud):=fun h => by
   have:=_e h;omega
 have hx1_ud : oL x1 (y1 ud.succ)=1:=by
   rw [hy1_ud_eq]
   have hna : ¬ (_g x).SameCycle (y u).succ (y ud).succ:=fun h =>
     hne_x ((_h x _ _).mp h)
   have hnb : ¬ (_g x).SameCycle (0 : Fin (d+1)) (y ud).succ:=fun h =>
     _b x (y ud) h.symm
   rw [_a1 (_g x) hna hnb,_n,hxud]
 have hy1_ud_oL : oL y1 ud.succ=w:=by rw [(hy_other1 ud hne_sc).1,hyud]
 have hy1_ud_ne : ¬ y1.SameCycle 0 ud.succ:=fun h => (hy_other1 ud hne_sc).2 (hy_sc0.trans h)
 have h0_face : x1.SameCycle g1 (y1 0):=by
   have hy10 : y1 0=(y u).succ:=by
     change _g y (swap u.succ 0 0)=(y u).succ;rw [swap_apply_right,_l]
   rw [hy10];exact hg1_sc_yu
 have hyf1 : ∀ v : Fin (d+1),∃ e : Fin (d+1),y1.SameCycle v e∧x1.SameCycle g1 (y1 e):=by
   intro v
   refine Fin.cases ⟨0,SameCycle.refl _ _,h0_face⟩ (fun i => ?_) v
   rcases hyf i with ⟨e,he_sc,he_face⟩
   by_cases hiu : y.SameCycle u i
   · exact ⟨0,(hy_same1 i hiu).2.symm.trans hy_sc0,h0_face⟩
   · have hene : e≠ u:=fun h => hiu (h ▸ he_sc.symm)
     have hye : y1 e.succ=(y e).succ:=by
       have hne1 : e.succ≠ u.succ:=fun h => hene (Fin.succ_injective _ h);simp [y1,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero _),_l]
     refine ⟨e.succ,(_d y u i e).mpr he_sc,?_⟩;rw [hye];exact (_d x (y u) g (y e)).mpr he_face
 have hzf1 : ∀ v : Fin (d+1),∃ e : Fin (d+1),z1.SameCycle v e∧x1.SameCycle g1 (y1 e):=by
   intro v
   refine Fin.cases ⟨0,SameCycle.refl _ _,h0_face⟩ (fun i => ?_) v
   rcases hzf i with ⟨e,he_sc,he_face⟩
   by_cases heu : e=u
   · subst heu
     have hyu1 : y1 e.succ=0:=by
       change _g y (swap e.succ 0 e.succ)=0;rw [swap_apply_left,_p]
     have h0sc : x1.SameCycle g1 0:=hg1_sc_yu.trans ⟨1,by simp [x1,_p]⟩
     refine ⟨e.succ,(hz_sc1 i).2 e |>.mpr he_sc,?_⟩;rw [hyu1];exact h0sc
   · have hye : y1 e.succ=(y e).succ:=by
       have hne1 : e.succ≠ u.succ:=fun h => heu (Fin.succ_injective _ h);simp [y1,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero _),_l]
     refine ⟨e.succ,(hz_sc1 i).2 e |>.mpr he_sc,?_⟩;rw [hye];exact (_d x (y u) g (y e)).mpr he_face
 rcases _au (m - 1) (by omega : b.card+c.card+1≤ d+1)
   ⟨x1,y1,z1,g1,0,ud.succ,hxyz1,htr1,hg1_oL,hfx1',hfy1',hfz1',hy0',hz0,
     hy1_ud_oL,hx1_ud,hy1_ud_ne,hyf1,hzf1⟩ with
   ⟨xf,yf,zf,gf,_,uf,hxyzf,htrf,hgfoL,hfxf,hfyf,hfzf,_,_,hyuf,hxuf,_,hyff,hzff⟩
 have hdim : d+1+(m - 1)=d+m:=by omega
 have hcard : (x0::ₘb).card+(m::ₘc).card - 1=b.card+c.card+1:=by
   simp only [card_cons];omega
 have hx0_eq : x0 - m+1+(m - 1)=x0:=by omega
 have hm_eq : 1+(m - 1)=m:=by omega
 rw [hx0_eq] at hfyf;rw [hm_eq] at hfzf;rw [← hcard] at hgfoL hfxf;exact _a4 hdim ⟨xf,yf,zf,gf,uf,hxyzf,htrf,hgfoL,hfxf,hfyf,hfzf,hyuf,hxuf,hyff,hzff⟩

private lemma _b8 {d w n : ℕ} {b_rem c : Multiset ℕ}
   (hn : b_rem.card+1+c.card=n) (hbr_ne : b_rem≠ 0) (hc2 : 2≤ c.card)
   (hw2 : 2≤ w) (_hbr_pos : ∀ x ∈ b_rem,0 < x) (_hc_pos : ∀ y ∈ c,0 < y)
   (hbsum : w+b_rem.sum=d) (hcsum : c.sum=d) (hn_le : n≤ d)
   (hg1 : ((w::ₘb_rem)+c).gcd=1)
   {m : ℕ} (hm_b : ∀ x ∈ b_rem,m≤ x) (hm_c : ∀ y ∈ c,m≤ y) :
   n - 1≤ d - m:=by
 have hbr_c : 1≤ b_rem.card:=Multiset.card_pos.mpr hbr_ne;have hsb : b_rem.card * m≤ b_rem.sum:=_a hm_b;have hsc : c.card * m≤ c.sum:=_a hm_c
 by_cases hm1 : m≤ 1
 · omega
 · by_cases hm2 : m=2
   · subst hm2
     by_contra hlt
     have hdeq : d=n:=by omega
     have hall2 : ∀ x ∈ (w::ₘb_rem)+c,2 ∣ x:=by
       intro x hx
       have hsum_all : ((w::ₘb_rem)+c).sum=2 * d:=by
         simp only [sum_add,Multiset.sum_cons,hbsum,hcsum];omega
       have hge2 : ∀ y ∈ (w::ₘb_rem)+c,2≤ y:=by
         intro y hy;simp only [mem_add,Multiset.mem_cons] at hy;rcases hy with (rfl | h1) | h2
         · exact hw2
         · exact hm_b y h1
         · exact hm_c y h2
       obtain ⟨t,ht⟩:=Multiset.exists_cons_of_mem hx;have hx2 : 2≤ x:=hge2 x hx
       have ht_ge : t.card * 2≤ t.sum :=
         _a (fun y hy => hge2 y (ht ▸ Multiset.mem_cons_of_mem hy))
       have htc : t.card+1=d:=by
         have:=congrArg Multiset.card ht;simp only [card_add,card_cons] at this;omega
       have hts : x+t.sum=2 * d:=by
         have:=congrArg Multiset.sum ht;rw [hsum_all,Multiset.sum_cons] at this;exact this.symm
       have hx_eq : x=2:=by omega
       rw [hx_eq]
     have hdvd : 2 ∣ ((w::ₘb_rem)+c).gcd:=dvd_gcd.mpr hall2;rw [hg1] at hdvd;omega
   · by_cases hm3 : m=3
     · subst hm3
       have hsum3 : (b_rem.card+c.card) * 3≤ b_rem.sum+c.sum:=by rw [Nat.add_mul];omega
       omega
     · have hm4 : 4≤ m:=by omega
       have h2m_d : 2 * m≤ d:=by
         have:=Nat.mul_le_mul_right m hc2;omega
       by_cases hn4 : n=4
       · omega
       · have hn5 : 5≤ n:=by omega
         have hsum_m : (n - 1) * m≤ 2 * d - 2:=by
           have hbc : b_rem.card+c.card=n - 1:=by omega
           have h1 : (b_rem.card+c.card) * m≤ b_rem.sum+c.sum:=by rw [Nat.add_mul];omega
           rw [hbc] at h1;omega
         have h4 : 4≤ (n - 3) * (m - 2):=by
           have:=Nat.mul_le_mul (show 2≤ n - 3 by omega) (show 2≤ m - 2 by omega);omega
         have hexp : (n - 1) * m=(n - 3) * (m - 2)+2 * (n - 3)+2 * (m - 2)+4:=by
           have hn1 : n - 1=(n - 3)+2:=by omega
           have hm1' : m=(m - 2)+2:=by omega
           conv_lhs => rw [hn1,hm1']
           ring
         omega

private lemma _bR {d n : ℕ} {b_rem c : Multiset ℕ}
   (hn : b_rem.card+1+c.card=n) (hbr_ne : b_rem≠ 0) (hc2 : 2≤ c.card)
   (hbr_pos : ∀ x ∈ b_rem,0 < x) (hc_pos : ∀ y ∈ c,0 < y)
   (hbsum : 2+b_rem.sum=d) (hcsum : c.sum=d) (hn_le : n≤ d)
   (hg1 : ((2::ₘb_rem)+c).gcd=1) (hc3 : ∃ y ∈ c,3≤ y) :
   (∃ v ∈ c,2 < v∧(b_rem+((v - 2)::ₘc.erase v)).gcd * (n - 2)≤ d - 2) ∨
   (∃ u ∈ b_rem,∃ v ∈ c,u < v∧n - 1≤ d - u ∧
     ((2::ₘb_rem.erase u)+((v - u)::ₘc.erase v)).gcd * (n - 2)≤ d - u ∧
     ∃ y ∈ (v - u)::ₘc.erase v,3≤ y) ∨
   (∃ u ∈ c,∃ v ∈ b_rem,u < v∧n - 1≤ d - u ∧
     ((2::ₘ(v - u)::ₘb_rem.erase v)+c.erase u).gcd * (n - 2)≤ d - u ∧
     ∃ y ∈ c.erase u,3≤ y):=by
 have hc_ne : c≠ 0:=Multiset.card_pos.mp (by omega)
 rcases _E hc_ne with ⟨Mc,hMc_in,hMc_ge⟩
 have hMc3 : 3≤ Mc:=by rcases hc3 with ⟨y,hy,hy3⟩;exact le_trans hy3 (hMc_ge y hy)
 set c_rest:=c.erase Mc;have hcr_card : c_rest.card=c.card - 1:=Multiset.card_erase_of_mem hMc_in
 have hcr_ne : c_rest≠ 0:=Multiset.card_pos.mp (by omega)
 have hcr_sum : Mc+c_rest.sum=d:=by
   have:=congrArg Multiset.sum (cons_erase hMc_in);rw [hcsum,Multiset.sum_cons] at this;exact this
 set g1:=(b_rem+((Mc - 2)::ₘc_rest)).gcd
 by_cases hg1_ok : g1 * (n - 2)≤ d - 2
 · exact Or.inl ⟨Mc,hMc_in,by omega,hg1_ok⟩
 · have hg1_ge2 : 2≤ g1:=by
     by_contra hlt
     have h1 : g1≤ 1:=by omega
     have h2:=Nat.mul_le_mul_right (n - 2) h1;simp only [one_mul] at h2;omega
   have hg1_br : ∀ x ∈ b_rem,g1 ∣ x:=fun x hx =>
     gcd_dvd (mem_add.mpr (Or.inl hx))
   have hg1_cr : ∀ y ∈ c_rest,g1 ∣ y:=fun y hy =>
     gcd_dvd (mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hy)))
   have hg1_Mc2 : g1 ∣ (Mc - 2) :=
     gcd_dvd (mem_add.mpr (Or.inr (mem_cons_self _ _)))
   have hg1_ndvd2 : ¬ g1 ∣ 2:=by
     intro hd2
     have hall : ∀ x ∈ (2::ₘb_rem)+c,g1 ∣ x:=by
       intro x hx;simp only [mem_add,Multiset.mem_cons] at hx;rcases hx with (rfl | h1) | h2
       · exact hd2
       · exact hg1_br x h1
       · by_cases hxM : x=Mc
         · rw [hxM]
           have hadd : Mc=(Mc - 2)+2:=by omega
           rw [hadd];exact Nat.dvd_add hg1_Mc2 hd2
         · exact hg1_cr x ((mem_erase_of_ne hxM).mpr h2)
     have hgd : g1 ∣ ((2::ₘb_rem)+c).gcd:=dvd_gcd.mpr hall;rw [hg1] at hgd;have:=Nat.eq_one_of_dvd_one hgd;omega
   have hg1_ge3 : 3≤ g1:=by
     by_contra hlt
     have h2 : g1=2:=by omega
     rw [h2] at hg1_ndvd2;exact hg1_ndvd2 (dvd_refl 2)
   have hbr_ge : ∀ x ∈ b_rem,g1≤ x:=fun x hx => _q (hbr_pos x hx) (hg1_br x hx)
   have hcr_ge : ∀ y ∈ c_rest,g1≤ y:=fun y hy =>
     _q (hc_pos y (mem_of_mem_erase hy)) (hg1_cr y hy)
   have hMc2_ge : g1≤ Mc - 2:=_q (by omega) hg1_Mc2
   rcases _L hbr_ne with ⟨mb,hmb_in,hmb_le⟩;rcases _E hbr_ne with ⟨Mb,hMb_in,hMb_ge⟩;rcases _L hcr_ne with ⟨mc,hmc_in,hmc_le⟩;have hmc_in_c : mc ∈ c:=mem_of_mem_erase hmc_in;have hcr_sum_ge : c_rest.card * g1≤ c_rest.sum:=_a hcr_ge
   by_cases hbr1 : b_rem.card=1
   · have hMb_eq : Mb=d - 2:=by
       rcases card_eq_one.mp hbr1 with ⟨v,hv⟩;rw [hv] at hMb_in hbsum;simp at hMb_in hbsum;omega
     have hmc_lt : mc < Mb:=by
       have:=Multiset.le_sum_of_mem hmc_in;omega
     have hMc_in_er : Mc ∈ c.erase mc:=by
       by_cases hne : Mc=mc
       · have:=hg1_cr mc hmc_in;rw [← hne] at this
         have hadd : Mc=(Mc - 2)+2:=by omega
         have hd2 : g1 ∣ 2:=(Nat.dvd_add_right hg1_Mc2).mp (hadd ▸ this);exact absurd hd2 hg1_ndvd2
       · exact (mem_erase_of_ne hne).mpr hMc_in
     set g2:=((2::ₘ(Mb - mc)::ₘb_rem.erase Mb)+c.erase mc).gcd;have hg2_dvd2 : g2 ∣ 2:=gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _)))
     have hg2_le2 : g2≤ 2:=Nat.le_of_dvd (by omega) hg2_dvd2
     have hcr_er_sum : mc+(c_rest.erase mc).sum=c_rest.sum:=by
       have:=congrArg Multiset.sum (cons_erase hmc_in);simpa [Multiset.sum_cons] using this
     have hcr_er_ge : (c_rest.card - 1) * g1≤ (c_rest.erase mc).sum:=by
       rw [← Nat.pred_eq_sub_one,← Multiset.card_erase_of_mem hmc_in];exact _a (fun y hy => hcr_ge y (mem_of_mem_erase hy))
     have hcr_er_3 : (c_rest.card - 1) * 3≤ (c_rest.erase mc).sum :=
       le_trans (Nat.mul_le_mul_left _ hg1_ge3) hcr_er_ge
     have hbound : 2 * (n - 2)≤ d - mc:=by omega
     exact Or.inr (Or.inr ⟨mc,hmc_in_c,Mb,hMb_in,hmc_lt,by omega,
       le_trans (Nat.mul_le_mul_right _ hg2_le2) hbound,⟨Mc,hMc_in_er,hMc3⟩⟩)
   · have hbr2 : 2≤ b_rem.card:=by
       have:=Multiset.card_pos.mpr hbr_ne;omega
     by_cases hmb_lt : mb < Mc
     · have hbe : mb+(b_rem.erase mb).sum=d - 2:=by
         have:=congrArg Multiset.sum (cons_erase hmb_in);rw [Multiset.sum_cons] at this;omega
       have hbr_er_3 : (b_rem.card - 1) * 3≤ (b_rem.erase mb).sum:=by
         rw [← Nat.pred_eq_sub_one,← Multiset.card_erase_of_mem hmb_in];exact _a (fun x hx => le_trans hg1_ge3 (hbr_ge x (mem_of_mem_erase hx)))
       have hcr_3 : c_rest.card * 3≤ c_rest.sum :=
         le_trans (Nat.mul_le_mul_left _ hg1_ge3) hcr_sum_ge
       have hgap : n - 1≤ d - mb:=by omega
       set g2:=((2::ₘb_rem.erase mb)+((Mc - mb)::ₘc_rest)).gcd;have hg2_dvd2 : g2 ∣ 2:=gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _)))
       have hg2_le2 : g2≤ 2:=Nat.le_of_dvd (by omega) hg2_dvd2
       have hg2_ok : g2 * (n - 2)≤ d - mb:=by
         by_cases hg2_1 : g2≤ 1
         · have h1:=Nat.mul_le_mul_right (n - 2) hg2_1;simp only [one_mul] at h1;omega
         · have hg2_eq : g2=2:=by omega
           have hcop : Nat.Coprime 2 g1:=by
             rw [Nat.coprime_two_left]
             by_contra hev
             rw [Nat.not_odd_iff_even] at hev;rcases hev with ⟨k,hk⟩
             have hd2 : 2 ∣ g1:=⟨k,by omega⟩
             have hall2 : ∀ x ∈ (2::ₘb_rem)+c,2 ∣ x:=by
               intro x hx;simp only [mem_add,Multiset.mem_cons] at hx;rcases hx with (rfl | h1) | h2
               · exact dvd_refl 2
               · exact dvd_trans hd2 (hg1_br x h1)
               · by_cases hxM : x=Mc
                 · rw [hxM]
                   have hadd : Mc=(Mc - 2)+2:=by omega
                   rw [hadd];exact Nat.dvd_add (dvd_trans hd2 hg1_Mc2) (dvd_refl 2)
                 · exact dvd_trans hd2 (hg1_cr x ((mem_erase_of_ne hxM).mpr h2))
             have h2d : 2 ∣ ((2::ₘb_rem)+c).gcd:=dvd_gcd.mpr hall2;rw [hg1] at h2d;omega
           have h6_br : ∀ x ∈ b_rem.erase mb,2 * g1≤ x:=fun x hx =>
             _q (hbr_pos x (mem_of_mem_erase hx))
               (hcop.mul_dvd_of_dvd_of_dvd
                 (hg2_eq ▸ gcd_dvd (mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hx))))
                 (hg1_br x (mem_of_mem_erase hx)))
           have h6_cr : ∀ y ∈ c_rest,2 * g1≤ y:=fun y hy =>
             _q (hc_pos y (mem_of_mem_erase hy))
               (hcop.mul_dvd_of_dvd_of_dvd
                 (hg2_eq ▸ gcd_dvd (mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hy))))
                 (hg1_cr y hy))
           have hs1 : (b_rem.card - 1) * 6≤ (b_rem.erase mb).sum:=by
             have h1 : (b_rem.card - 1) * (2 * g1)≤ (b_rem.erase mb).sum:=by
               rw [← Nat.pred_eq_sub_one,← Multiset.card_erase_of_mem hmb_in];exact _a h6_br
             exact le_trans (Nat.mul_le_mul_left _ (by omega : 6≤ 2 * g1)) h1
           have hs2 : c_rest.card * 6≤ c_rest.sum:=by
             have h1 : c_rest.card * (2 * g1)≤ c_rest.sum:=_a h6_cr
             exact le_trans (Nat.mul_le_mul_left _ (by omega : 6≤ 2 * g1)) h1
           rw [hg2_eq];omega
       rcases exists_mem_of_ne_zero hcr_ne with ⟨y0,hy0⟩
       exact Or.inr (Or.inl ⟨mb,hmb_in,Mc,hMc_in,hmb_lt,hgap,hg2_ok,
         ⟨y0,Multiset.mem_cons_of_mem hy0,le_trans hg1_ge3 (hcr_ge y0 hy0)⟩⟩)
     · have hMc_le_mb : Mc≤ mb:=by omega
       have hmc_lt_Mc : mc < Mc:=by
         have hle:=hMc_ge mc hmc_in_c
         by_contra hge
         have heq : mc=Mc:=by omega
         have hd:=hg1_cr mc hmc_in;rw [heq] at hd
         have hadd : Mc=(Mc - 2)+2:=by omega
         exact hg1_ndvd2 ((Nat.dvd_add_right hg1_Mc2).mp (hadd ▸ hd))
       have hmc_lt_Mb : mc < Mb:=lt_of_lt_of_le hmc_lt_Mc (le_trans hMc_le_mb (hmb_le Mb hMb_in))
       have hMc_in_er : Mc ∈ c.erase mc:=(mem_erase_of_ne (by omega)).mpr hMc_in
       have hbe : Mb+(b_rem.erase Mb).sum=d - 2:=by
         have:=congrArg Multiset.sum (cons_erase hMb_in);rw [Multiset.sum_cons] at this;omega
       have hce : mc+(c_rest.erase mc).sum=c_rest.sum:=by
         have:=congrArg Multiset.sum (cons_erase hmc_in);rw [Multiset.sum_cons] at this;exact this
       have hbr_er_3 : (b_rem.card - 1) * 3≤ (b_rem.erase Mb).sum:=by
         rw [← Nat.pred_eq_sub_one,← Multiset.card_erase_of_mem hMb_in];exact _a (fun x hx => le_trans hg1_ge3 (hbr_ge x (mem_of_mem_erase hx)))
       have hcr_er_3 : (c_rest.card - 1) * 3≤ (c_rest.erase mc).sum:=by
         rw [← Nat.pred_eq_sub_one,← Multiset.card_erase_of_mem hmc_in];exact _a (fun y hy => le_trans hg1_ge3 (hcr_ge y (mem_of_mem_erase hy)))
       have hgap : n - 1≤ d - mc:=by omega
       set g2:=((2::ₘ(Mb - mc)::ₘb_rem.erase Mb)+c.erase mc).gcd;have hg2_dvd2 : g2 ∣ 2:=gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _)))
       have hg2_ok : g2 * (n - 2)≤ d - mc:=by
         by_cases hg2_1 : g2≤ 1
         · have h1:=Nat.mul_le_mul_right (n - 2) hg2_1;simp only [one_mul] at h1;omega
         · have hg2_eq : g2=2:=by have:=Nat.le_of_dvd (by omega) hg2_dvd2;omega
           have hcop : Nat.Coprime 2 g1:=by
             rw [Nat.coprime_two_left]
             by_contra hev
             rw [Nat.not_odd_iff_even] at hev;rcases hev with ⟨k,hk⟩
             have hd2 : 2 ∣ g1:=⟨k,by omega⟩
             have hall2 : ∀ x ∈ (2::ₘb_rem)+c,2 ∣ x:=by
               intro x hx;simp only [mem_add,Multiset.mem_cons] at hx;rcases hx with (rfl | h1) | h2
               · exact dvd_refl 2
               · exact dvd_trans hd2 (hg1_br x h1)
               · by_cases hxM : x=Mc
                 · rw [hxM]
                   have hadd : Mc=(Mc - 2)+2:=by omega
                   rw [hadd];exact Nat.dvd_add (dvd_trans hd2 hg1_Mc2) (dvd_refl 2)
                 · exact dvd_trans hd2 (hg1_cr x ((mem_erase_of_ne hxM).mpr h2))
             have h2d : 2 ∣ ((2::ₘb_rem)+c).gcd:=dvd_gcd.mpr hall2;rw [hg1] at h2d;omega
           have h6_br : ∀ x ∈ b_rem.erase Mb,2 * g1≤ x:=fun x hx =>
             _q (hbr_pos x (mem_of_mem_erase hx))
               (hcop.mul_dvd_of_dvd_of_dvd
                 (hg2_eq ▸ gcd_dvd (mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx)))))
                 (hg1_br x (mem_of_mem_erase hx)))
           have h6_cr : ∀ y ∈ c_rest.erase mc,2 * g1≤ y:=fun y hy => by
             have hy_ermc : y ∈ c.erase mc:=by
               rw [show c_rest=c.erase Mc from rfl,erase_comm] at hy;exact mem_of_mem_erase hy
             exact _q (hc_pos y (mem_of_mem_erase (mem_of_mem_erase hy)))
               (hcop.mul_dvd_of_dvd_of_dvd
                 (hg2_eq ▸ gcd_dvd (mem_add.mpr (Or.inr hy_ermc)))
                 (hg1_cr y (mem_of_mem_erase hy)))
           have hs1 : (b_rem.card - 1) * 6≤ (b_rem.erase Mb).sum:=by
             have h1 : (b_rem.card - 1) * (2 * g1)≤ (b_rem.erase Mb).sum:=by
               rw [← Nat.pred_eq_sub_one,← Multiset.card_erase_of_mem hMb_in];exact _a h6_br
             exact le_trans (Nat.mul_le_mul_left _ (by omega : 6≤ 2 * g1)) h1
           have hs2 : (c_rest.card - 1) * 6≤ (c_rest.erase mc).sum:=by
             have h1 : (c_rest.card - 1) * (2 * g1)≤ (c_rest.erase mc).sum:=by
               rw [← Nat.pred_eq_sub_one,← Multiset.card_erase_of_mem hmc_in];exact _a h6_cr
             exact le_trans (Nat.mul_le_mul_left _ (by omega : 6≤ 2 * g1)) h1
           rw [hg2_eq];omega
       exact Or.inr (Or.inr ⟨mc,hmc_in_c,Mb,hMb_in,hmc_lt_Mb,hgap,hg2_ok,
         ⟨Mc,hMc_in_er,hMc3⟩⟩)

private lemma _bS {d w n : ℕ} {b_rem c : Multiset ℕ}
   (hn : b_rem.card+1+c.card=n) (hbr_ne : b_rem≠ 0) (hc2 : 2≤ c.card)
   (hw3 : 3≤ w) (hbr_pos : ∀ x ∈ b_rem,0 < x) (hc_pos : ∀ y ∈ c,0 < y)
   (hbsum : w+b_rem.sum=d) (hcsum : c.sum=d) (hn_le : n≤ d)
   (hg1 : ((w::ₘb_rem)+c).gcd=1) :
   (∃ v ∈ c,w < v∧(b_rem+((v - w)::ₘc.erase v)).gcd * (n - 2)≤ d - w) ∨
   (∃ u ∈ b_rem,∃ v ∈ c,u < v∧n - 1≤ d - u ∧
     ((w::ₘb_rem.erase u)+((v - u)::ₘc.erase v)).gcd * (n - 2)≤ d - u) ∨
   (∃ u ∈ c,∃ v ∈ b_rem,u < v∧n - 1≤ d - u ∧
     ((w::ₘ(v - u)::ₘb_rem.erase v)+c.erase u).gcd * (n - 2)≤ d - u):=by
 have hc_ne : c≠ 0:=Multiset.card_pos.mp (by omega)
 rcases _L hbr_ne with ⟨mb,hmb_in,hmb_le⟩;rcases _E hbr_ne with ⟨Mb,hMb_in,hMb_ge⟩;rcases _L hc_ne with ⟨mc,hmc_in,hmc_le⟩;rcases _E hc_ne with ⟨Mc,hMc_in,hMc_ge⟩
 by_cases hcase1 : mb≤ mc∧mb < Mc
 · rcases hcase1 with ⟨hmb_mc,hmb_Mc⟩
   have hgap : n - 1≤ d - mb :=
     _b8 hn hbr_ne hc2 (by omega) hbr_pos hc_pos hbsum hcsum hn_le hg1
       hmb_le (fun y hy => le_trans hmb_mc (hmc_le y hy))
   set g1:=((w::ₘb_rem.erase mb)+((Mc - mb)::ₘc.erase Mc)).gcd
   by_cases hg1_ok : g1 * (n - 2)≤ d - mb
   · exact Or.inr (Or.inl ⟨mb,hmb_in,Mc,hMc_in,hmb_Mc,hgap,hg1_ok⟩)
   · have hg1_ge2 : 2≤ g1:=by
       by_contra hlt;have h1 : g1≤ 1:=by omega
       have h2:=Nat.mul_le_mul_right (n - 2) h1;simp only [one_mul] at h2;omega
     have hg1_w : g1 ∣ w :=
       gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _)))
     have hg1_br : ∀ x ∈ b_rem.erase mb,g1 ∣ x:=fun x hx =>
       gcd_dvd (mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hx)))
     have hg1_cr : ∀ y ∈ c.erase Mc,g1 ∣ y:=fun y hy =>
       gcd_dvd (mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hy)))
     have hg1_diff : g1 ∣ (Mc - mb) :=
       gcd_dvd (mem_add.mpr (Or.inr (mem_cons_self _ _)))
     have hcr_ne : c.erase Mc≠ 0 :=
       Multiset.card_pos.mp (by rw [Multiset.card_erase_of_mem hMc_in,Nat.pred_eq_sub_one];omega)
     rcases exists_mem_of_ne_zero hcr_ne with ⟨y0,hy0_in⟩;have hy0_c : y0 ∈ c:=mem_of_mem_erase hy0_in
     have hg1_ndvd_mb : ¬ g1 ∣ mb:=by
       intro hdm
       have hall : ∀ x ∈ (w::ₘb_rem)+c,g1 ∣ x:=by
         intro x hx;simp only [mem_add,Multiset.mem_cons] at hx;rcases hx with (rfl | h1) | h2
         · exact hg1_w
         · by_cases hxmb : x=mb
           · subst hxmb;exact hdm
           · exact hg1_br x ((mem_erase_of_ne hxmb).mpr h1)
         · by_cases hxMc : x=Mc
           · rw [hxMc]
             have hadd : (Mc - mb)+mb=Mc:=Nat.sub_add_cancel (by omega)
             rw [← hadd];exact Nat.dvd_add hg1_diff hdm
           · exact hg1_cr x ((mem_erase_of_ne hxMc).mpr h2)
       have hd:=dvd_gcd.mpr hall;rw [hg1] at hd;have:=Nat.eq_one_of_dvd_one hd;omega
     have hmb_lt_y0 : mb < y0:=by
       have hle:=le_trans hmb_mc (hmc_le y0 hy0_c);have hne : mb≠ y0:=fun h => hg1_ndvd_mb (h ▸ hg1_cr y0 hy0_in);omega
     set g2:=((w::ₘb_rem.erase mb)+((y0 - mb)::ₘc.erase y0)).gcd
     have hg2_ok : g2 * (n - 2)≤ d - mb:=by
       by_cases hg2_1 : g2≤ 1
       · have h1:=Nat.mul_le_mul_right (n - 2) hg2_1;simp only [one_mul] at h1;omega
       · have hg2_ge2 : 2≤ g2:=by omega
         have hMc_ne_y0 : Mc≠ y0:=by
           intro heq;have hdMc : g1 ∣ Mc:=heq ▸ hg1_cr y0 hy0_in
           have hadd : (Mc - mb)+mb=Mc:=Nat.sub_add_cancel (by omega)
           exact hg1_ndvd_mb ((Nat.dvd_add_right hg1_diff).mp (hadd.symm ▸ hdMc))
         have hMc_in_ery0 : Mc ∈ c.erase y0:=(mem_erase_of_ne hMc_ne_y0).mpr hMc_in
         have hg2_Mc : g2 ∣ Mc :=
           gcd_dvd (mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hMc_in_ery0)))
         have hg2_w : g2 ∣ w :=
           gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _)))
         have hg2_br : ∀ x ∈ b_rem.erase mb,g2 ∣ x:=fun x hx =>
           gcd_dvd (mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hx)))
         have hg2_y0mb : g2 ∣ (y0 - mb) :=
           gcd_dvd (mem_add.mpr (Or.inr (mem_cons_self _ _)))
         have hcop : Nat.Coprime g1 g2:=by
           rw [Nat.coprime_iff_gcd_eq_one];set p:=Nat.gcd g1 g2;have hp1 : p ∣ g1:=Nat.gcd_dvd_left g1 g2;have hp2 : p ∣ g2:=Nat.gcd_dvd_right g1 g2;have hpMc : p ∣ Mc:=dvd_trans hp2 hg2_Mc;have hpdiff : p ∣ (Mc - mb):=dvd_trans hp1 hg1_diff
           have hpmb : p ∣ mb:=by
             have hadd : (Mc - mb)+mb=Mc:=Nat.sub_add_cancel (by omega)
             exact (Nat.dvd_add_right hpdiff).mp (hadd.symm ▸ hpMc)
           have hall : ∀ x ∈ (w::ₘb_rem)+c,p ∣ x:=by
             intro x hx;simp only [mem_add,Multiset.mem_cons] at hx;rcases hx with (rfl | h1) | h2
             · exact dvd_trans hp1 hg1_w
             · by_cases hxmb : x=mb
               · subst hxmb;exact hpmb
               · exact dvd_trans hp1 (hg1_br x ((mem_erase_of_ne hxmb).mpr h1))
             · by_cases hxMc : x=Mc
               · subst hxMc;exact hpMc
               · exact dvd_trans hp1 (hg1_cr x ((mem_erase_of_ne hxMc).mpr h2))
           have hd:=dvd_gcd.mpr hall;rw [hg1] at hd;exact Nat.eq_one_of_dvd_one hd
         have hw_ge : g1 * g2≤ w :=
           _q (by omega) (hcop.mul_dvd_of_dvd_of_dvd hg1_w hg2_w)
         have hbr_ge : ∀ x ∈ b_rem.erase mb,g1 * g2≤ x:=fun x hx =>
           _q (hbr_pos x (mem_of_mem_erase hx))
             (hcop.mul_dvd_of_dvd_of_dvd (hg1_br x hx) (hg2_br x hx))
         have hcr2_ge : ∀ y ∈ (c.erase Mc).erase y0,g1 * g2≤ y:=fun y hy => by
           have hy1 : y ∈ c.erase Mc:=mem_of_mem_erase hy
           have hy2 : y ∈ c.erase y0:=by
             rw [erase_comm] at hy;exact mem_of_mem_erase hy
           exact _q (hc_pos y (mem_of_mem_erase hy1))
             (hcop.mul_dvd_of_dvd_of_dvd (hg1_cr y hy1)
               (gcd_dvd (mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hy2)))))
         have hs_b : (b_rem.card - 1) * (g1 * g2)≤ (b_rem.erase mb).sum:=by
           rw [← Nat.pred_eq_sub_one,← Multiset.card_erase_of_mem hmb_in];exact _a hbr_ge
         have hs_c : (c.card - 2) * (g1 * g2)≤ ((c.erase Mc).erase y0).sum:=by
           have hc2_eq : ((c.erase Mc).erase y0).card=c.card - 2:=by
             rw [Multiset.card_erase_of_mem hy0_in,Multiset.card_erase_of_mem hMc_in,
               Nat.pred_eq_sub_one,Nat.pred_eq_sub_one];omega
           rw [← hc2_eq];exact _a hcr2_ge
         have hb_sum_eq : mb+(b_rem.erase mb).sum=d - w:=by
           have:=congrArg Multiset.sum (cons_erase hmb_in);rw [Multiset.sum_cons] at this;omega
         have hc_sum_eq : Mc+y0+((c.erase Mc).erase y0).sum=d:=by
           have h1:=congrArg Multiset.sum (cons_erase hMc_in);have h2:=congrArg Multiset.sum (cons_erase hy0_in);rw [hcsum,Multiset.sum_cons] at h1;rw [Multiset.sum_cons] at h2;omega
         have hMc_ge_g2 : g2≤ Mc:=_q (hc_pos Mc hMc_in) hg2_Mc
         have hy0mb_ge_g2 : g2≤ y0 - mb:=_q (by omega) hg2_y0mb
         have hbr_c : 1≤ b_rem.card:=Multiset.card_pos.mpr hbr_ne;have h2g2_le : 2 * g2≤ g1 * g2:=Nat.mul_le_mul_right g2 hg1_ge2
         have hsb2 : (b_rem.card - 1) * (2 * g2)≤ (b_rem.erase mb).sum :=
           le_trans (Nat.mul_le_mul_left _ h2g2_le) hs_b
         have hsc2 : (c.card - 2) * (2 * g2)≤ ((c.erase Mc).erase y0).sum :=
           le_trans (Nat.mul_le_mul_left _ h2g2_le) hs_c
         have hside_b : b_rem.card * (2 * g2)≤ d - mb:=by
           have h1 : b_rem.card * (2 * g2)=(b_rem.card - 1) * (2 * g2)+2 * g2:=by
             conv_lhs => rw [show b_rem.card=(b_rem.card - 1)+1 by omega]
             rw [Nat.add_mul,one_mul]
           omega
         have hside_c : (c.card - 1) * (2 * g2)≤ d - mb:=by
           have h1 : (c.card - 1) * (2 * g2)=(c.card - 2) * (2 * g2)+2 * g2:=by
             conv_lhs => rw [show c.card - 1=(c.card - 2)+1 by omega]
             rw [Nat.add_mul,one_mul]
           omega
         have hsum_sides : (n - 2) * (2 * g2)≤ 2 * (d - mb):=by
           have hcard_eq : b_rem.card+(c.card - 1)=n - 2:=by omega
           rw [← hcard_eq,Nat.add_mul];omega
         have hmul_eq : 2 * (g2 * (n - 2))=(n - 2) * (2 * g2):=by ring
         omega
     exact Or.inr (Or.inl ⟨mb,hmb_in,y0,hy0_c,hmb_lt_y0,hgap,hg2_ok⟩)
 · by_cases hmc_Mb : mc < Mb
   · have hmc_mb : mc≤ mb:=by
       have:=hmc_le Mc hMc_in
       by_contra hlt;push Not at hlt
       omega
     have hgap : n - 1≤ d - mc :=
       _b8 hn hbr_ne hc2 (by omega) hbr_pos hc_pos hbsum hcsum hn_le hg1
         (fun x hx => le_trans hmc_mb (hmb_le x hx)) hmc_le
     set g1:=((w::ₘ(Mb - mc)::ₘb_rem.erase Mb)+c.erase mc).gcd
     by_cases hg1_ok : g1 * (n - 2)≤ d - mc
     · exact Or.inr (Or.inr ⟨mc,hmc_in,Mb,hMb_in,hmc_Mb,hgap,hg1_ok⟩)
     · have hg1_ge2 : 2≤ g1:=by
         by_contra hlt;have h1 : g1≤ 1:=by omega
         have h2:=Nat.mul_le_mul_right (n - 2) h1;simp only [one_mul] at h2;omega
       have hg1_w : g1 ∣ w :=
         gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _)))
       have hg1_diff : g1 ∣ (Mb - mc) :=
         gcd_dvd (mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (mem_cons_self _ _))))
       have hg1_br : ∀ x ∈ b_rem.erase Mb,g1 ∣ x:=fun x hx =>
         gcd_dvd (mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx))))
       have hg1_cr : ∀ y ∈ c.erase mc,g1 ∣ y:=fun y hy =>
         gcd_dvd (mem_add.mpr (Or.inr hy))
       have hg1_ndvd_mc : ¬ g1 ∣ mc:=by
         intro hdm
         have hall : ∀ x ∈ (w::ₘb_rem)+c,g1 ∣ x:=by
           intro x hx;simp only [mem_add,Multiset.mem_cons] at hx;rcases hx with (rfl | h1) | h2
           · exact hg1_w
           · by_cases hxMb : x=Mb
             · rw [hxMb]
               have hadd : (Mb - mc)+mc=Mb:=Nat.sub_add_cancel (by omega)
               rw [← hadd];exact Nat.dvd_add hg1_diff hdm
             · exact hg1_br x ((mem_erase_of_ne hxMb).mpr h1)
           · by_cases hxmc : x=mc
             · subst hxmc;exact hdm
             · exact hg1_cr x ((mem_erase_of_ne hxmc).mpr h2)
         have hd:=dvd_gcd.mpr hall;rw [hg1] at hd;have:=Nat.eq_one_of_dvd_one hd;omega
       by_cases hbr1 : b_rem.card=1
       · have hb_single : b_rem={Mb}:=by
           rcases card_eq_one.mp hbr1 with ⟨v,hv⟩;rw [hv] at hMb_in;simp at hMb_in;subst hMb_in;exact hv
         have hMb_sum : w+Mb=d:=by rw [hb_single,Multiset.sum_singleton] at hbsum;exact hbsum
         have hn_eq : n=c.card+2:=by omega
         have hcer_ne : c.erase mc≠ 0 :=
           Multiset.card_pos.mp (by rw [Multiset.card_erase_of_mem hmc_in,Nat.pred_eq_sub_one];omega)
         have hcer_sum : (c.erase mc).sum=d - mc:=by
           have:=congrArg Multiset.sum (cons_erase hmc_in);rw [hcsum,Multiset.sum_cons] at this;omega
         have hcer_ge : ∀ y ∈ c.erase mc,g1≤ y:=fun y hy =>
           _q (hc_pos y (mem_of_mem_erase hy)) (hg1_cr y hy)
         have hcer_sum_ge : (c.card - 1) * g1≤ (c.erase mc).sum:=by
           rw [← Nat.pred_eq_sub_one,← Multiset.card_erase_of_mem hmc_in];exact _a hcer_ge
         have hcer_dvd : g1 ∣ (c.erase mc).sum :=
           Multiset.dvd_sum (fun y hy => hg1_cr y hy)
         have hcer_sum_eq : (c.erase mc).sum=g1 * (c.card - 1):=by
           rcases hcer_dvd with ⟨q,hq⟩
           have hq_ge : c.card - 1≤ q:=Nat.le_of_mul_le_mul_left (by rw [mul_comm,← hq];exact hcer_sum_ge) (by omega)
           have hq_lt : q < c.card:=by
             have : g1 * q < g1 * c.card:=by
               have hnc : n - 2=c.card:=by omega
               rw [← hq,hcer_sum,← hnc];exact Nat.lt_of_not_le hg1_ok
             exact Nat.lt_of_mul_lt_mul_left this
           have hq_eq : q=c.card - 1:=by omega
           rw [hq,hq_eq]
         have hall_g1 : ∀ y ∈ c.erase mc,y=g1:=by
           intro y hy;obtain ⟨t,ht⟩:=Multiset.exists_cons_of_mem hy;have hy_ge : g1≤ y:=hcer_ge y hy
           have ht_ge : t.card * g1≤ t.sum :=
             _a (fun z hz => hcer_ge z (ht ▸ Multiset.mem_cons_of_mem hz))
           have htc : t.card+1=c.card - 1:=by
             have:=congrArg Multiset.card ht;rw [Multiset.card_erase_of_mem hmc_in,card_cons,Nat.pred_eq_sub_one] at this;omega
           have hts : y+t.sum=g1 * (c.card - 1):=by
             have:=congrArg Multiset.sum ht;rw [hcer_sum_eq,Multiset.sum_cons] at this;exact this.symm
           have hmul : g1 * (c.card - 1)=g1+t.card * g1:=by
             rw [← htc,mul_add,mul_one];ring
           omega
         have hw_ge_g1 : g1≤ w:=_q (by omega) hg1_w
         have hdiff_ge_g1 : g1≤ Mb - mc:=_q (by omega) hg1_diff
         have hc3 : 3≤ c.card:=by
           have hsum_w : w+(Mb - mc)=g1 * (c.card - 1):=by omega
           have : g1 * 2≤ g1 * (c.card - 1):=by omega
           have : 2≤ c.card - 1:=Nat.le_of_mul_le_mul_left this (by omega)
           omega
         rcases exists_mem_of_ne_zero hcer_ne with ⟨y0,hy0_in⟩;have hy0_eq : y0=g1:=hall_g1 y0 hy0_in;have hy0_c : y0 ∈ c:=mem_of_mem_erase hy0_in
         have hy0_lt_Mb : y0 < Mb:=by have:=hc_pos mc hmc_in;omega
         have hgap_y0 : n - 1≤ d - y0:=by
           have hmc_pos : 1≤ mc:=hc_pos mc hmc_in
           by_cases hg1_2 : g1=2
           · have hw4 : 4≤ w:=by
               rcases hg1_w with ⟨k,hk⟩;rw [hg1_2] at hk;omega
             have hsum_w : w+(Mb - mc)=2 * (c.card - 1):=by rw [← hg1_2];omega
             have hc4 : 4≤ c.card:=by omega
             omega
           · have hg1_3 : 3≤ g1:=by omega
             have h1 : g1 * (c.card - 1)=g1+g1 * (c.card - 2):=by
               conv_lhs => rw [show c.card - 1=1+(c.card - 2) by omega]
               rw [mul_add,mul_one]
             have h2 : 3 * (c.card - 2)≤ g1 * (c.card - 2):=Nat.mul_le_mul_right _ hg1_3;omega
         set g2:=((w::ₘ(Mb - y0)::ₘb_rem.erase Mb)+c.erase y0).gcd
         have hg2_eq1 : g2=1:=by
           have hcer2_ne : (c.erase mc).erase y0≠ 0 :=
             Multiset.card_pos.mp (by
               rw [Multiset.card_erase_of_mem hy0_in,Multiset.card_erase_of_mem hmc_in,
                 Nat.pred_eq_sub_one,Nat.pred_eq_sub_one];omega)
           rcases exists_mem_of_ne_zero hcer2_ne with ⟨z0,hz0_in⟩;have hz0_cer : z0 ∈ c.erase mc:=mem_of_mem_erase hz0_in;have hz0_eq : z0=g1:=hall_g1 z0 hz0_cer
           have hz0_ery0 : z0 ∈ c.erase y0:=by
             rw [erase_comm] at hz0_in;exact mem_of_mem_erase hz0_in
           have hg2_dvd_g1 : g2 ∣ g1:=by
             rw [← hz0_eq];exact gcd_dvd (mem_add.mpr (Or.inr hz0_ery0))
           have hmc_ne_y0 : mc≠ y0:=fun h => hg1_ndvd_mc (by rw [h,hy0_eq])
           have hmc_ery0 : mc ∈ c.erase y0:=(mem_erase_of_ne hmc_ne_y0).mpr hmc_in;have hg2_mc : g2 ∣ mc:=gcd_dvd (mem_add.mpr (Or.inr hmc_ery0))
           have hg2_Mb : g2 ∣ Mb:=by
             have hadd : (Mb - mc)+mc=Mb:=Nat.sub_add_cancel (by omega)
             rw [← hadd];exact Nat.dvd_add (dvd_trans hg2_dvd_g1 hg1_diff) hg2_mc
           have hall : ∀ x ∈ (w::ₘb_rem)+c,g2 ∣ x:=by
             intro x hx;rw [hb_single] at hx;simp only [mem_add,Multiset.mem_cons,Multiset.mem_singleton] at hx;rcases hx with (rfl | rfl) | h2
             · exact dvd_trans hg2_dvd_g1 hg1_w
             · exact hg2_Mb
             · by_cases hxmc : x=mc
               · subst hxmc;exact hg2_mc
               · exact dvd_trans hg2_dvd_g1 (hg1_cr x ((mem_erase_of_ne hxmc).mpr h2))
           have hd:=dvd_gcd.mpr hall;rw [hg1] at hd;exact Nat.eq_one_of_dvd_one hd
         have hg2_ok : g2 * (n - 2)≤ d - y0:=by rw [hg2_eq1,one_mul];omega
         exact Or.inr (Or.inr ⟨y0,hy0_c,Mb,hMb_in,hy0_lt_Mb,hgap_y0,hg2_ok⟩)
       · have hbr2 : 2≤ b_rem.card:=by have:=Multiset.card_pos.mpr hbr_ne;omega
         have hber_ne : b_rem.erase Mb≠ 0 :=
           Multiset.card_pos.mp (by rw [Multiset.card_erase_of_mem hMb_in,Nat.pred_eq_sub_one];omega)
         rcases exists_mem_of_ne_zero hber_ne with ⟨x0,hx0_in⟩;have hx0_br : x0 ∈ b_rem:=mem_of_mem_erase hx0_in
         have hmc_lt_x0 : mc < x0:=by
           have hle:=le_trans hmc_mb (hmb_le x0 hx0_br);have hne : mc≠ x0:=fun h => hg1_ndvd_mc (h ▸ hg1_br x0 hx0_in);omega
         set g2:=((w::ₘ(x0 - mc)::ₘb_rem.erase x0)+c.erase mc).gcd
         have hg2_ok : g2 * (n - 2)≤ d - mc:=by
           by_cases hg2_1 : g2≤ 1
           · have h1:=Nat.mul_le_mul_right (n - 2) hg2_1;simp only [one_mul] at h1;omega
           · have hg2_ge2 : 2≤ g2:=by omega
             have hMb_ne_x0 : Mb≠ x0:=by
               intro heq;have hdMb : g1 ∣ Mb:=heq ▸ hg1_br x0 hx0_in
               have hadd : (Mb - mc)+mc=Mb:=Nat.sub_add_cancel (by omega)
               exact hg1_ndvd_mc ((Nat.dvd_add_right hg1_diff).mp (hadd.symm ▸ hdMb))
             have hMb_erx0 : Mb ∈ b_rem.erase x0:=(mem_erase_of_ne hMb_ne_x0).mpr hMb_in
             have hg2_w : g2 ∣ w :=
               gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _)))
             have hg2_diff : g2 ∣ (x0 - mc) :=
               gcd_dvd (mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (mem_cons_self _ _))))
             have hg2_Mb : g2 ∣ Mb :=
               gcd_dvd (mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hMb_erx0))))
             have hg2_cr : ∀ y ∈ c.erase mc,g2 ∣ y:=fun y hy =>
               gcd_dvd (mem_add.mpr (Or.inr hy))
             have hcop : Nat.Coprime g1 g2:=by
               rw [Nat.coprime_iff_gcd_eq_one];set p:=Nat.gcd g1 g2;have hp1 : p ∣ g1:=Nat.gcd_dvd_left g1 g2;have hp2 : p ∣ g2:=Nat.gcd_dvd_right g1 g2;have hpMb : p ∣ Mb:=dvd_trans hp2 hg2_Mb;have hpdiff : p ∣ (Mb - mc):=dvd_trans hp1 hg1_diff
               have hpmc : p ∣ mc:=by
                 have hadd : (Mb - mc)+mc=Mb:=Nat.sub_add_cancel (by omega)
                 exact (Nat.dvd_add_right hpdiff).mp (hadd.symm ▸ hpMb)
               have hall : ∀ x ∈ (w::ₘb_rem)+c,p ∣ x:=by
                 intro x hx;simp only [mem_add,Multiset.mem_cons] at hx;rcases hx with (rfl | h1) | h2
                 · exact dvd_trans hp1 hg1_w
                 · by_cases hxMb : x=Mb
                   · subst hxMb;exact hpMb
                   · exact dvd_trans hp1 (hg1_br x ((mem_erase_of_ne hxMb).mpr h1))
                 · by_cases hxmc : x=mc
                   · subst hxmc;exact hpmc
                   · exact dvd_trans hp1 (hg1_cr x ((mem_erase_of_ne hxmc).mpr h2))
               have hd:=dvd_gcd.mpr hall;rw [hg1] at hd;exact Nat.eq_one_of_dvd_one hd
             have hw_ge : g1 * g2≤ w :=
               _q (by omega) (hcop.mul_dvd_of_dvd_of_dvd hg1_w hg2_w)
             have hbr2_ge : ∀ x ∈ (b_rem.erase Mb).erase x0,g1 * g2≤ x:=fun x hx => by
               have hx1 : x ∈ b_rem.erase Mb:=mem_of_mem_erase hx
               have hx2 : x ∈ b_rem.erase x0:=by
                 rw [erase_comm] at hx;exact mem_of_mem_erase hx
               exact _q (hbr_pos x (mem_of_mem_erase hx1))
                 (hcop.mul_dvd_of_dvd_of_dvd (hg1_br x hx1)
                   (gcd_dvd (mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx2))))))
             have hcr_ge : ∀ y ∈ c.erase mc,g1 * g2≤ y:=fun y hy =>
               _q (hc_pos y (mem_of_mem_erase hy))
                 (hcop.mul_dvd_of_dvd_of_dvd (hg1_cr y hy) (hg2_cr y hy))
             have hs_b : (b_rem.card - 2) * (g1 * g2)≤ ((b_rem.erase Mb).erase x0).sum:=by
               have hb2_eq : ((b_rem.erase Mb).erase x0).card=b_rem.card - 2:=by
                 rw [Multiset.card_erase_of_mem hx0_in,Multiset.card_erase_of_mem hMb_in,
                   Nat.pred_eq_sub_one,Nat.pred_eq_sub_one];omega
               rw [← hb2_eq];exact _a hbr2_ge
             have hs_c : (c.card - 1) * (g1 * g2)≤ (c.erase mc).sum:=by
               rw [← Nat.pred_eq_sub_one,← Multiset.card_erase_of_mem hmc_in];exact _a hcr_ge
             have hb_sum_eq : Mb+x0+((b_rem.erase Mb).erase x0).sum=d - w:=by
               have h1:=congrArg Multiset.sum (cons_erase hMb_in);have h2:=congrArg Multiset.sum (cons_erase hx0_in);rw [Multiset.sum_cons] at h1 h2;omega
             have hc_sum_eq : mc+(c.erase mc).sum=d:=by
               have:=congrArg Multiset.sum (cons_erase hmc_in);rw [hcsum,Multiset.sum_cons] at this;exact this
             have hMb_ge_g2 : g2≤ Mb:=_q (hbr_pos Mb hMb_in) hg2_Mb
             have hx0mc_ge_g2 : g2≤ x0 - mc:=_q (by omega) hg2_diff
             have h2g2_le : 2 * g2≤ g1 * g2:=Nat.mul_le_mul_right g2 hg1_ge2
             have hsb2 : (b_rem.card - 2) * (2 * g2)≤ ((b_rem.erase Mb).erase x0).sum :=
               le_trans (Nat.mul_le_mul_left _ h2g2_le) hs_b
             have hsc2 : (c.card - 1) * (2 * g2)≤ (c.erase mc).sum :=
               le_trans (Nat.mul_le_mul_left _ h2g2_le) hs_c
             have hside_b : b_rem.card * (2 * g2)≤ d - mc:=by
               have h1 : b_rem.card * (2 * g2)=(b_rem.card - 2) * (2 * g2)+2 * g2+2 * g2:=by
                 conv_lhs => rw [show b_rem.card=(b_rem.card - 2)+1+1 by omega]
                 rw [Nat.add_mul,Nat.add_mul,one_mul]
               omega
             have hside_c : (c.card - 1) * (2 * g2)≤ d - mc:=by omega
             have hsum_sides : (n - 2) * (2 * g2)≤ 2 * (d - mc):=by
               have hcard_eq : b_rem.card+(c.card - 1)=n - 2:=by omega
               rw [← hcard_eq,Nat.add_mul];omega
             have hmul_eq : 2 * (g2 * (n - 2))=(n - 2) * (2 * g2):=by ring
             omega
         exact Or.inr (Or.inr ⟨mc,hmc_in,x0,hx0_br,hmc_lt_x0,hgap,hg2_ok⟩)
   · exfalso
     have hMb_le_mc : Mb≤ mc:=by omega
     have hmb_le_Mb : mb≤ Mb:=hmb_le Mb hMb_in;have hmc_le_Mc : mc≤ Mc:=hmc_le Mc hMc_in
     have hMc_le_mb : Mc≤ mb:=by omega
     have hall_br : ∀ x ∈ b_rem,x=mb:=fun x hx => by
       have:=hmb_le x hx;have:=hMb_ge x hx;omega
     have hall_c : ∀ y ∈ c,y=mb:=fun y hy => by
       have:=hmc_le y hy;have:=hMc_ge y hy;omega
     have hbr_sum : b_rem.sum=mb * b_rem.card:=by
       have h1 : b_rem=Multiset.replicate b_rem.card mb:=eq_replicate.mpr ⟨rfl,hall_br⟩
       conv_lhs => rw [h1];simp [mul_comm]
     have hc_sum : c.sum=mb * c.card:=by
       have h1 : c=Multiset.replicate c.card mb:=eq_replicate.mpr ⟨rfl,hall_c⟩
       conv_lhs => rw [h1];simp [mul_comm]
     have hmb_dvd_w : mb ∣ w:=by
       have hsub : w=mb * (c.card - b_rem.card):=by
         rw [Nat.mul_sub_left_distrib];omega
       exact ⟨c.card - b_rem.card,hsub⟩
     have hall_dvd : ∀ x ∈ (w::ₘb_rem)+c,mb ∣ x:=by
       intro x hx;simp only [mem_add,Multiset.mem_cons] at hx;rcases hx with (rfl | h1) | h2
       · exact hmb_dvd_w
       · rw [hall_br x h1]
       · rw [hall_c x h2]
     have hmb_dvd1 : mb ∣ 1:=by rw [← hg1];exact dvd_gcd.mpr hall_dvd
     have hmb_eq1 : mb=1:=Nat.eq_one_of_dvd_one hmb_dvd1;have hbr_c : 1≤ b_rem.card:=Multiset.card_pos.mpr hbr_ne;rw [hmb_eq1,one_mul] at hc_sum;omega

private lemma _W :
   ∀ (n : ℕ) {d w : ℕ} {b_rem c : Multiset ℕ},
   b_rem.card+1+c.card=n→ c≠ 0→ 2≤ w →
   (∀ x ∈ b_rem,0 < x)→ (∀ y ∈ c,0 < y) →
   w+b_rem.sum=d→ c.sum=d→ n≤ d →
   ((w::ₘb_rem)+c).gcd * (n - 1)≤ d →
   (3≤ w∨(∃ y ∈ c,3≤ y)∨n=2) →
   _t d (w::ₘb_rem) c w:=by
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
   intro d w b_rem c hn hc0 hw2 hbr_pos hc_pos hbsum hcsum hn_le hgd hcond
   have hbc_ne : (w::ₘb_rem)+c≠ 0:=by
     intro h;have:=congrArg Multiset.card h;simp at this
   have hbc_pos : ∀ x ∈ (w::ₘb_rem)+c,0 < x:=fun x hx => by
     simp only [mem_add,Multiset.mem_cons] at hx;rcases hx with (rfl | h1) | h2
     · omega
     · exact hbr_pos x h1
     · exact hc_pos x h2
   set g:=((w::ₘb_rem)+c).gcd;have hg_pos : 0 < g:=_I hbc_ne hbc_pos
   by_cases hg2 : 2≤ g
   · have hgw : g ∣ w:=gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _)))
     have hgb : ∀ x ∈ w::ₘb_rem,g ∣ x:=fun x hx =>
       gcd_dvd (mem_add.mpr (Or.inl hx))
     have hgc : ∀ y ∈ c,g ∣ y:=fun y hy =>
       gcd_dvd (mem_add.mpr (Or.inr hy))
     have hdb:=_aC hg_pos hgb;have hdc:=_aC hg_pos hgc
     have hdg : g ∣ d:=by
       rw [← hcsum];exact ⟨(c.map (· / g)).sum,by rw [← hdc.2,mul_comm]⟩
     set b':=(w::ₘb_rem).map (· / g);set c':=c.map (· / g);set d':=d / g
     have hb'sum : b'.sum=d':=by
       apply Nat.eq_of_mul_eq_mul_right hg_pos;rw [hdb.2,Multiset.sum_cons,hbsum,Nat.div_mul_cancel hdg]
     have hc'sum : c'.sum=d':=by
       apply Nat.eq_of_mul_eq_mul_right hg_pos;rw [hdc.2,hcsum,Nat.div_mul_cancel hdg]
     have hb'pos : ∀ y ∈ b',0 < y:=fun y hy => by
       rcases Multiset.mem_map.mp hy with ⟨x,hx,rfl⟩
       have hxpos : 0 < x:=by
         rcases Multiset.mem_cons.mp hx with rfl | h1
         · omega
         · exact hbr_pos x h1
       exact Nat.div_pos (Nat.le_of_dvd hxpos (hgb x hx)) hg_pos
     have hc'pos : ∀ y ∈ c',0 < y:=fun y hy => by
       rcases Multiset.mem_map.mp hy with ⟨x,hx,rfl⟩;exact Nat.div_pos (Nat.le_of_dvd (hc_pos x hx) (hgc x hx)) hg_pos
     have hgd' : (b'+c').gcd * (b'.card+c'.card - 1)≤ d':=by
       have hgcd1 : (b'+c').gcd=1:=by
         apply Nat.eq_one_of_dvd_one
         have hall : ∀ x ∈ (w::ₘb_rem)+c,g * (b'+c').gcd ∣ x:=by
           intro x hx;have hgx : g ∣ x:=gcd_dvd hx
           have hx_in : x / g ∈ b'+c':=by
             rcases mem_add.mp hx with h | h
             · exact mem_add.mpr (Or.inl (mem_map_of_mem _ h))
             · exact mem_add.mpr (Or.inr (mem_map_of_mem _ h))
           have h3:=Nat.mul_dvd_mul_left g (gcd_dvd hx_in)
           rwa [Nat.mul_div_cancel' hgx] at h3
         have h5 : g * (b'+c').gcd≤ g:=Nat.le_of_dvd hg_pos (dvd_gcd.mpr hall)
         have hle1 : (b'+c').gcd≤ 1 :=
           Nat.le_of_mul_le_mul_left (by simpa using h5 : g * (b'+c').gcd≤ g * 1) hg_pos
         have hpos' : 0 < (b'+c').gcd:=_I (by simp [b',c']) (fun y hy => by
           rcases mem_add.mp hy with h | h;exact hb'pos y h;exact hc'pos y h)
         have : (b'+c').gcd=1:=by omega
         rw [this]
       rw [hgcd1,one_mul]
       have hcard_eq : b'.card+c'.card=n:=by simp [b',c'];omega
       rw [hcard_eq]
       have : g * (n - 1)≤ g * d':=by rwa [Nat.mul_div_cancel' hdg]
       exact Nat.le_of_mul_le_mul_left this hg_pos
     have hd'_pos : 1≤ d':=Nat.div_pos (Nat.le_of_dvd (by omega) hdg) hg_pos
     have hmt:=_U (b'.card+c'.card) rfl (by simp [b']) (by simp [c',hc0])
       hb'pos hc'pos hb'sum hc'sum hgd'
     have hw'_mem : w / g ∈ b':=mem_map_of_mem _ (mem_cons_self _ _);have hinf:=_be hd'_pos hg2 hw'_mem hmt;rw [hdb.1,hdc.1,Nat.mul_div_cancel' hgw] at hinf;exact _a4 (Nat.div_mul_cancel hdg) hinf
   · have hg1 : ((w::ₘb_rem)+c).gcd=1:=by omega
     by_cases hbr0 : b_rem=0
     · subst hbr0
       have hw_eq : w=d:=by simpa using hbsum
       subst hw_eq
       have hcard_c : 1+c.card=n:=by simpa using hn
       by_cases hc1 : c.card=1
       · exfalso;rcases card_eq_one.mp hc1 with ⟨y,hy⟩;rw [hy,Multiset.sum_singleton] at hcsum;subst y
         have hdvd : w ∣ ((w::ₘ(0 : Multiset ℕ))+{w}).gcd:=by
           apply dvd_gcd.mpr;intro x hx;simp at hx;rw [hx]
         rw [hy] at hg1;rw [hg1] at hdvd;have:=Nat.eq_one_of_dvd_one hdvd;omega
       · have hc2 : 2≤ c.card:=by have:=Multiset.card_pos.mpr hc0;omega
         have hex_y2 : ∃ y0 ∈ c,2≤ y0:=by
           by_contra hall1
           push Not at hall1
           have h1 : ∀ y ∈ c,y=1:=fun y hy => by have:=hc_pos y hy;have:=hall1 y hy;omega
           have hcs : c.sum=c.card:=by
             have hrep : c=Multiset.replicate c.card 1:=eq_replicate.mpr ⟨rfl,h1⟩
             conv_lhs => rw [hrep];simp
           omega
         rcases hex_y2 with ⟨y0,hy0_in,hy0_2⟩;set c_er:=c.erase y0
         have hc1_sum : ((y0 - 1)::ₘc_er).sum=w - 1:=by
           have:=congrArg Multiset.sum (cons_erase hy0_in);rw [hcsum,Multiset.sum_cons] at this;simp only [Multiset.sum_cons,c_er];omega
         have hc1_card : ((y0 - 1)::ₘc_er).card=c.card:=by
           simp only [card_cons,c_er,Multiset.card_erase_of_mem hy0_in,Nat.pred_eq_sub_one];omega
         have hmt:=_U (1+c.card) (by simp [hc1_card])
           (d:=w - 1) (b:={w - 1}) (c:=(y0 - 1)::ₘc_er)
           (by simp) (by simp)
           (fun x hx => by simp at hx;omega)
           (fun y hy => by
             rcases Multiset.mem_cons.mp hy with rfl | h1
             · omega
             · exact hc_pos y (mem_of_mem_erase h1))
           (by simp) hc1_sum
           (by
             have hcard_mt : ({w - 1} : Multiset ℕ).card+((y0 - 1)::ₘc_er).card - 1=c.card:=by
               rw [Multiset.card_singleton,hc1_card];omega
             rw [hcard_mt];set g':=(({w - 1} : Multiset ℕ)+((y0 - 1)::ₘc_er)).gcd
             have hge : ∀ y ∈ (y0 - 1)::ₘc_er,g'≤ y:=fun y hy => by
               have hypos : 0 < y:=by
                 rcases Multiset.mem_cons.mp hy with rfl | h1
                 · omega
                 · exact hc_pos y (mem_of_mem_erase h1)
               exact _q hypos (gcd_dvd (mem_add.mpr (Or.inr hy)))
             have hsm:=_a hge;rw [hc1_card,hc1_sum,mul_comm] at hsm
             exact hsm)
         rcases hmt with ⟨x,y,z,gf,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
         have hy0_mem_z : y0 - 1 ∈ fullCycleType z:=by rw [hfz];simp
         rcases _i hy0_mem_z with ⟨u,hzu⟩
         have hyu : oL y u=w - 1:=by
           have hm : oL y u ∈ fullCycleType y:=_H y u;rw [hfy,Multiset.mem_singleton] at hm;exact hm
         rcases _aK hxyz htr u with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,_,_,_,_⟩;let t:=swap u.succ (0 : Fin (w - 1+1));let x1:=t * _g x * t;let y1:=t * _g y;let z1:=_g z * t
         have hsc_x1 : ∀ a b : Fin (w - 1),x1.SameCycle (t a.succ) (t b.succ)↔x.SameCycle a b:=by
           intro a b
           rw [show x1=t * _g x * t⁻¹ from by simp [x1,t]]
           constructor
           · intro hs
             have h1 : (_g x).SameCycle a.succ b.succ:=by
               rcases hs with ⟨m,hm⟩;refine ⟨m,?_⟩;rw [conj_zpow] at hm;have:=congrArg t hm;simpa [t] using this
             exact (_h x a b).mp h1
           · intro hs;rcases (_h x a b).mpr hs with ⟨m,hm⟩
             exact ⟨m,by rw [conj_zpow];simp [t,hm]⟩
         have hoL_x1 : ∀ a : Fin (w - 1),oL x1 (t a.succ)=oL x a:=by
           intro a
           have hconj : x1=t * _g x * t⁻¹ := by simp [x1,t]
           have horb : _A x1 (t a.succ)=(_A (_g x) a.succ).image t:=by
             ext v;simp only [_k,mem_image]
             constructor
             · intro hv;refine ⟨t v,?_,by simp [t]⟩
               rcases hv with ⟨m,hm⟩;refine ⟨m,?_⟩;rw [hconj,conj_zpow] at hm;have:=congrArg t hm;simpa [t] using this
             · rintro ⟨v0,hv0,rfl⟩;rcases hv0 with ⟨m,hm⟩
               exact ⟨m,by rw [hconj,conj_zpow];simp [t,hm]⟩
           rw [oL,horb,Finset.card_image_of_injective _ t.injective];exact _n x a
         have hy1_0 : y1 0=u.succ:=by simp [y1,t,_p]
         have hx1_fix : x1 (y1 0)=y1 0:=by rw [hy1_0];simp [x1,t,_p]
         have hfx1' : fullCycleType x1 =
             (({w} : Multiset ℕ).card+c.card - 1) ::ₘ
               Multiset.replicate (w - 1+1 - (({w} : Multiset ℕ).card+c.card - 1)) 1:=by
           have hc_eq : ({w - 1} : Multiset ℕ).card+((y0 - 1)::ₘc_er).card - 1=c.card:=by
             rw [Multiset.card_singleton,hc1_card];omega
           have hc_eq2 : ({w} : Multiset ℕ).card+c.card - 1=c.card:=by simp
           rw [hfx1,hfx,hc_eq,hc_eq2]
           have hrep : Multiset.replicate (w - 1 - c.card) 1+{1} =
               Multiset.replicate (w - 1+1 - c.card) 1:=by
             rw [add_comm,singleton_add,← Multiset.replicate_succ];congr 1;omega
           rw [cons_add,hrep]
         have hfy1' : fullCycleType y1={w}:=by
           rw [hfy,hyu] at hfy1
           have h2 : fullCycleType y1+{w - 1}={w}+{w - 1}:=by
             rw [hfy1,(by omega : w - 1+1=w)];exact add_comm _ _
           exact add_right_cancel h2
         have hfz1' : fullCycleType z1=c:=by
           rw [hfz,hzu] at hfz1
           have h2 : fullCycleType z1+{y0 - 1}=(y0::ₘc_er)+{y0 - 1}:=by
             rw [hfz1,(by omega : y0 - 1+1=y0)]
             simp only [← singleton_add];abel
           have h3:=add_right_cancel h2;rw [h3];exact cons_erase hy0_in
         have hy1_oL0 : oL y1 0=w:=by
           have hm : oL y1 0 ∈ fullCycleType y1:=_H y1 0;rw [hfy1',Multiset.mem_singleton] at hm;exact hm
         have hres : _t (w - 1+1) {w} c w:=by
           refine ⟨x1,y1,z1,t gf.succ,0,hxyz1,htr1,?_,hfx1',hfy1',hfz1',hy1_oL0,
             (_S x1 (y1 0)).mpr hx1_fix,?_,?_⟩
           · rw [hoL_x1,hgoL];simp only [Multiset.card_singleton,hc1_card]
           · intro v;rcases hyf u with ⟨e,_,he_face⟩;refine ⟨e.succ,?_,?_⟩
             · have hall_y : ∀ a b : Fin (w - 1+1),y1.SameCycle a b:=by
                 intro a b
                 have hcard_orb : (_A y1 a).card=w - 1+1:=by
                   have:=_H y1 a;rw [hfy1',Multiset.mem_singleton] at this
                   show oL y1 a=w - 1+1;omega
                 have huniv : _A y1 a=Finset.univ :=
                   Finset.eq_univ_of_card _ (by rw [hcard_orb,Fintype.card_fin])
                 have hb_mem : b ∈ _A y1 a:=by rw [huniv];exact mem_univ b
                 exact _k.mp hb_mem
               exact hall_y v e.succ
             · have hye : y1 e.succ=t (y e).succ:=by simp [y1,_l]
               rw [hye];exact (hsc_x1 gf (y e)).mpr he_face
           · intro v
             refine Fin.cases ?_ (fun i => ?_) v
             · rcases hzf u with ⟨e,he_sc,he_face⟩;refine ⟨e.succ,?_,?_⟩
               · have hu0 : z1.SameCycle u.succ 0:=⟨1,by simp [z1,t,_p]⟩
                 exact hu0.symm.trans ((_d z u u e).mpr he_sc)
               · have hye : y1 e.succ=t (y e).succ:=by simp [y1,_l]
                 rw [hye];exact (hsc_x1 gf (y e)).mpr he_face
             · rcases hzf i with ⟨e,he_sc,he_face⟩;refine ⟨e.succ,(_d z u i e).mpr he_sc,?_⟩
               have hye : y1 e.succ=t (y e).succ:=by simp [y1,_l]
               rw [hye];exact (hsc_x1 gf (y e)).mpr he_face
         exact _a4 (by omega) hres
     · by_cases hc1 : c.card=1
       · rcases card_eq_one.mp hc1 with ⟨y0,hy0⟩;rw [hy0,Multiset.sum_singleton] at hcsum;subst y0
         have hw_lt : w < d:=by
           rcases exists_mem_of_ne_zero hbr0 with ⟨x0,hx0⟩;have:=Multiset.le_sum_of_mem hx0;have:=hbr_pos x0 hx0;omega
         have hmt:=_U (b_rem.card+1) (by simp)
           (d:=d - w) (b:=b_rem) (c:={d - w})
           hbr0 (by simp) hbr_pos (fun y hy => by simp at hy;omega) (by omega) (by simp)
           (by
             have hcard_mt : b_rem.card+({d - w} : Multiset ℕ).card - 1=b_rem.card:=by simp
             rw [hcard_mt];set g':=(b_rem+{d - w}).gcd
             have hge : ∀ x ∈ b_rem,g'≤ x:=fun x hx =>
               _q (hbr_pos x hx) (gcd_dvd (mem_add.mpr (Or.inl hx)))
             have hsm:=_a hge
             rw [mul_comm] at hsm;omega)
         have hbr_le_dw : b_rem.card+(0 : Multiset ℕ).card≤ d - w:=by
           have:=_a (m:=1) (s:=b_rem) (fun x hx => hbr_pos x hx);simp at this ⊢;omega
         have hres:=_a0 (d:=d - w) (w:=w) (y0:=d)
           (b:=b_rem) (c:=0) hw2 hw_lt hbr_le_dw hmt
         rw [hy0]
         exact _a4 (by omega) hres
       · have hc2 : 2≤ c.card:=by have:=Multiset.card_pos.mpr hc0;omega
         have hbr_c : 1≤ b_rem.card:=Multiset.card_pos.mpr hbr0
         have hn4 : 4≤ n:=by omega
         by_cases hw3 : 3≤ w
         · rcases _bS hn hbr0 hc2 hw3 hbr_pos hc_pos hbsum hcsum hn_le hg1 with
             ⟨v,hv_in,hw_lt_v,hgd_next⟩ |
             ⟨u,hu_in,v,hv_in,hu_lt_v,hgap,hgd_next⟩ |
             ⟨u,hu_in,v,hv_in,hu_lt_v,hgap,hgd_next⟩
           · set c_er:=c.erase v;have hcer_card : c_er.card=c.card - 1:=Multiset.card_erase_of_mem hv_in
             have hcer_sum : ((v - w)::ₘc_er).sum=d - w:=by
               have:=congrArg Multiset.sum (cons_erase hv_in);rw [hcsum,Multiset.sum_cons] at this;simp only [Multiset.sum_cons,c_er];omega
             have hmt:=_U (n - 1) (by simp [hcer_card];omega)
               (d:=d - w) (b:=b_rem) (c:=(v - w)::ₘc_er)
               hbr0 (by simp) hbr_pos
               (fun y hy => by
                 rcases Multiset.mem_cons.mp hy with rfl | h1
                 · omega
                 · exact hc_pos y (mem_of_mem_erase h1))
               (by omega) hcer_sum
               (by
                 have hcard_eq : b_rem.card+((v - w)::ₘc_er).card - 1=n - 2:=by
                   simp [hcer_card];omega
                 rw [hcard_eq];exact hgd_next)
             have hk_le_dw : b_rem.card+c_er.card≤ d - w:=by
               have hg'_pos : 0 < (b_rem+((v - w)::ₘc_er)).gcd :=
                 _I (by simp) (fun z hz => by
                   rcases mem_add.mp hz with h | h
                   · exact hbr_pos z h
                   · rcases Multiset.mem_cons.mp h with rfl | h1
                     · omega
                     · exact hc_pos z (mem_of_mem_erase h1))
               have h1:=Nat.mul_le_mul_right (n - 2) (show 1≤ _ from hg'_pos);rw [one_mul] at h1;omega
             have hres:=_a0 (d:=d - w) (w:=w) (y0:=v)
               (b:=b_rem) (c:=c_er) hw2 hw_lt_v hk_le_dw hmt
             have hv_le_d : v≤ d:=hcsum ▸ Multiset.le_sum_of_mem hv_in
             have hcast:=_a4 (by omega : d - w+w=d) hres
             rw [cons_erase hv_in] at hcast;exact hcast
           · set b_er:=b_rem.erase u;set c_er:=c.erase v;have hber_card : b_er.card=b_rem.card - 1:=Multiset.card_erase_of_mem hu_in;have hcer_card : c_er.card=c.card - 1:=Multiset.card_erase_of_mem hv_in
             have hber_sum : w+b_er.sum=d - u:=by
               have:=congrArg Multiset.sum (cons_erase hu_in);rw [Multiset.sum_cons] at this;dsimp only [b_er];omega
             have hcer_sum : ((v - u)::ₘc_er).sum=d - u:=by
               have:=congrArg Multiset.sum (cons_erase hv_in);rw [hcsum,Multiset.sum_cons] at this;simp only [Multiset.sum_cons,c_er];omega
             have hsub:=ih (n - 1) (by omega) (d:=d - u) (w:=w) (b_rem:=b_er) (c:=(v - u)::ₘc_er)
               (by simp [hber_card,hcer_card];omega) (by simp) hw2
               (fun x hx => hbr_pos x (mem_of_mem_erase hx))
               (fun y hy => by
                 rcases Multiset.mem_cons.mp hy with rfl | h1
                 · omega
                 · exact hc_pos y (mem_of_mem_erase h1))
               hber_sum hcer_sum hgap
               (by rw [show n - 1 - 1=n - 2 by omega];exact hgd_next) (Or.inl hw3)
             have hatt:=_aw (d:=d - u) (m:=u) (y0:=v) (w:=w)
               (b:=w::ₘb_er) (c:=c_er) (hbr_pos u hu_in) hu_lt_v
               (by simp [hber_card,hcer_card];omega) (by simp [hber_card,hcer_card];omega) hsub
             have hu_le_d : u≤ d:=by
               have:=Multiset.le_sum_of_mem hu_in;omega
             have hcast:=_a4 (by omega : d - u+u=d) hatt
             rw [cons_swap u w b_er,cons_erase hu_in,cons_erase hv_in] at hcast;exact hcast
           · set b_er:=b_rem.erase v;set c_er:=c.erase u;have hber_card : b_er.card=b_rem.card - 1:=Multiset.card_erase_of_mem hv_in;have hcer_card : c_er.card=c.card - 1:=Multiset.card_erase_of_mem hu_in
             have hcer_ne : c_er≠ 0:=Multiset.card_pos.mp (by omega)
             have hber_sum : w+((v - u)::ₘb_er).sum=d - u:=by
               have:=congrArg Multiset.sum (cons_erase hv_in);rw [Multiset.sum_cons] at this;simp only [Multiset.sum_cons,b_er];omega
             have hcer_sum : c_er.sum=d - u:=by
               have:=congrArg Multiset.sum (cons_erase hu_in);rw [hcsum,Multiset.sum_cons] at this;dsimp only [c_er];omega
             have hsub:=ih (n - 1) (by omega) (d:=d - u) (w:=w) (b_rem:=(v - u)::ₘb_er) (c:=c_er)
               (by simp [hber_card,hcer_card];omega) hcer_ne hw2
               (fun x hx => by
                 rcases Multiset.mem_cons.mp hx with rfl | h1
                 · omega
                 · exact hbr_pos x (mem_of_mem_erase h1))
               (fun y hy => hc_pos y (mem_of_mem_erase hy))
               hber_sum hcer_sum hgap
               (by rw [show n - 1 - 1=n - 2 by omega];exact hgd_next) (Or.inl hw3)
             have hsw : w::ₘ(v - u)::ₘb_er=(v - u)::ₘw::ₘb_er:=cons_swap _ _ _;rw [hsw] at hsub
             have hatt:=_al (d:=d - u) (m:=u) (x0:=v) (w:=w)
               (b:=w::ₘb_er) (c:=c_er) (hc_pos u hu_in) hu_lt_v (mem_cons_self _ _)
               (by simp [hber_card,hcer_card];omega) (by simp [hber_card,hcer_card];omega) hsub
             have hu_le_d : u≤ d:=hcsum ▸ Multiset.le_sum_of_mem hu_in
             have hcast:=_a4 (by omega : d - u+u=d) hatt
             rw [cons_swap v w b_er,cons_erase hv_in,cons_erase hu_in] at hcast;exact hcast
         · have hw_eq2 : w=2:=by omega
           subst hw_eq2
           have hc3 : ∃ y ∈ c,3≤ y:=by
             rcases hcond with h | h | h
             · omega
             · exact h
             · omega
           rcases _bR hn hbr0 hc2 hbr_pos hc_pos hbsum hcsum hn_le hg1 hc3 with
             ⟨v,hv_in,hw_lt_v,hgd_next⟩ |
             ⟨u,hu_in,v,hv_in,hu_lt_v,hgap,hgd_next,hc3_next⟩ |
             ⟨u,hu_in,v,hv_in,hu_lt_v,hgap,hgd_next,hc3_next⟩
           · set c_er:=c.erase v;have hcer_card : c_er.card=c.card - 1:=Multiset.card_erase_of_mem hv_in
             have hcer_sum : ((v - 2)::ₘc_er).sum=d - 2:=by
               have:=congrArg Multiset.sum (cons_erase hv_in);rw [hcsum,Multiset.sum_cons] at this;simp only [Multiset.sum_cons,c_er];omega
             have hmt:=_U (n - 1) (by simp [hcer_card];omega)
               (d:=d - 2) (b:=b_rem) (c:=(v - 2)::ₘc_er)
               hbr0 (by simp) hbr_pos
               (fun y hy => by
                 rcases Multiset.mem_cons.mp hy with rfl | h1
                 · omega
                 · exact hc_pos y (mem_of_mem_erase h1))
               (by omega) hcer_sum
               (by
                 have hcard_eq : b_rem.card+((v - 2)::ₘc_er).card - 1=n - 2:=by
                   simp [hcer_card];omega
                 rw [hcard_eq];exact hgd_next)
             have hk_le_dw : b_rem.card+c_er.card≤ d - 2:=by
               have hg'_pos : 0 < (b_rem+((v - 2)::ₘc_er)).gcd :=
                 _I (by simp) (fun z hz => by
                   rcases mem_add.mp hz with h | h
                   · exact hbr_pos z h
                   · rcases Multiset.mem_cons.mp h with rfl | h1
                     · omega
                     · exact hc_pos z (mem_of_mem_erase h1))
               have h1:=Nat.mul_le_mul_right (n - 2) (show 1≤ _ from hg'_pos);rw [one_mul] at h1;omega
             have hres:=_a0 (d:=d - 2) (w:=2) (y0:=v)
               (b:=b_rem) (c:=c_er) (by omega) hw_lt_v hk_le_dw hmt
             have hv_le_d : v≤ d:=hcsum ▸ Multiset.le_sum_of_mem hv_in
             have hcast:=_a4 (by omega : d - 2+2=d) hres
             rw [cons_erase hv_in] at hcast;exact hcast
           · set b_er:=b_rem.erase u;set c_er:=c.erase v;have hber_card : b_er.card=b_rem.card - 1:=Multiset.card_erase_of_mem hu_in;have hcer_card : c_er.card=c.card - 1:=Multiset.card_erase_of_mem hv_in
             have hber_sum : 2+b_er.sum=d - u:=by
               have:=congrArg Multiset.sum (cons_erase hu_in);rw [Multiset.sum_cons] at this;dsimp only [b_er];omega
             have hcer_sum : ((v - u)::ₘc_er).sum=d - u:=by
               have:=congrArg Multiset.sum (cons_erase hv_in);rw [hcsum,Multiset.sum_cons] at this;simp only [Multiset.sum_cons,c_er];omega
             have hsub:=ih (n - 1) (by omega) (d:=d - u) (w:=2) (b_rem:=b_er) (c:=(v - u)::ₘc_er)
               (by simp [hber_card,hcer_card];omega) (by simp) (by omega)
               (fun x hx => hbr_pos x (mem_of_mem_erase hx))
               (fun y hy => by
                 rcases Multiset.mem_cons.mp hy with rfl | h1
                 · omega
                 · exact hc_pos y (mem_of_mem_erase h1))
               hber_sum hcer_sum hgap
               (by rw [show n - 1 - 1=n - 2 by omega];exact hgd_next) (Or.inr (Or.inl hc3_next))
             have hatt:=_aw (d:=d - u) (m:=u) (y0:=v) (w:=2)
               (b:=2::ₘb_er) (c:=c_er) (hbr_pos u hu_in) hu_lt_v
               (by simp [hber_card,hcer_card];omega) (by simp [hber_card,hcer_card];omega) hsub
             have hu_le_d : u≤ d:=by have:=Multiset.le_sum_of_mem hu_in;omega
             have hcast:=_a4 (by omega : d - u+u=d) hatt
             rw [cons_swap u 2 b_er,cons_erase hu_in,cons_erase hv_in] at hcast;exact hcast
           · set b_er:=b_rem.erase v;set c_er:=c.erase u;have hber_card : b_er.card=b_rem.card - 1:=Multiset.card_erase_of_mem hv_in;have hcer_card : c_er.card=c.card - 1:=Multiset.card_erase_of_mem hu_in
             have hcer_ne : c_er≠ 0:=Multiset.card_pos.mp (by omega)
             have hber_sum : 2+((v - u)::ₘb_er).sum=d - u:=by
               have:=congrArg Multiset.sum (cons_erase hv_in);rw [Multiset.sum_cons] at this;simp only [Multiset.sum_cons,b_er];omega
             have hcer_sum : c_er.sum=d - u:=by
               have:=congrArg Multiset.sum (cons_erase hu_in);rw [hcsum,Multiset.sum_cons] at this;dsimp only [c_er];omega
             have hsub:=ih (n - 1) (by omega) (d:=d - u) (w:=2) (b_rem:=(v - u)::ₘb_er) (c:=c_er)
               (by simp [hber_card,hcer_card];omega) hcer_ne (by omega)
               (fun x hx => by
                 rcases Multiset.mem_cons.mp hx with rfl | h1
                 · omega
                 · exact hbr_pos x (mem_of_mem_erase h1))
               (fun y hy => hc_pos y (mem_of_mem_erase hy))
               hber_sum hcer_sum hgap
               (by rw [show n - 1 - 1=n - 2 by omega];exact hgd_next) (Or.inr (Or.inl hc3_next))
             have hsw : 2::ₘ(v - u)::ₘb_er=(v - u)::ₘ2::ₘb_er:=cons_swap _ _ _;rw [hsw] at hsub
             have hatt:=_al (d:=d - u) (m:=u) (x0:=v) (w:=2)
               (b:=2::ₘb_er) (c:=c_er) (hc_pos u hu_in) hu_lt_v (mem_cons_self _ _)
               (by simp [hber_card,hcer_card];omega) (by simp [hber_card,hcer_card];omega) hsub
             have hu_le_d : u≤ d:=hcsum ▸ Multiset.le_sum_of_mem hu_in
             have hcast:=_a4 (by omega : d - u+u=d) hatt
             rw [cons_swap v 2 b_er,cons_erase hv_in,cons_erase hu_in] at hcast;exact hcast

private def _a3 (d p q s : ℕ) (b c : Multiset ℕ) : Prop :=
 ∃ (x y z : Perm (Fin d)) (u : Fin d),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
   fullCycleType y=b∧fullCycleType z=1::ₘc ∧
   oL z u=1∧oL x (y u)=p

private def _ax (d p q s : ℕ) (b c : Multiset ℕ) : Prop :=
 ∃ (x y z : Perm (Fin d)) (u : Fin d),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
   fullCycleType y=1::ₘb∧fullCycleType z=c ∧
   oL y u=1∧oL x (y u)=p

private lemma _a3.cast {d d' p p' q s : ℕ} {b b' c c' : Multiset ℕ}
   (hd : d=d') (hp : p=p') (hb : b=b') (hc : c=c')
   (h : _a3 d p q s b c) : _a3 d' p' q s b' c':=by
 subst hd;subst hp;subst hb;subst hc;exact h

private lemma _ax.cast {d d' p p' q s : ℕ} {b b' c c' : Multiset ℕ}
   (hd : d=d') (hp : p=p') (hb : b=b') (hc : c=c')
   (h : _ax d p q s b c) : _ax d' p' q s b' c':=by
 subst hd;subst hp;subst hb;subst hc;exact h

private lemma _aH {d w : ℕ} {b_rem c : Multiset ℕ}
   (hd_ge : b_rem.card+c.card+1≤ d)
   (ht : _t d (w::ₘb_rem) c w) :
   _a3 (d+1) 2 (b_rem.card+c.card) (d - (b_rem.card+c.card+1))
     ((w+1)::ₘb_rem) c:=by
 rcases ht with ⟨x,y,z,_,u,hxyz,htr,_,hfx,hfy,hfz,hyu,hxu,_,_⟩
 have hL : (w::ₘb_rem).card+c.card - 1=b_rem.card+c.card:=by
   simp only [card_cons];omega
 rw [hL] at hfx;rcases _aL hxyz htr u with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,_,hz0,_,_,_,_⟩;let x1:=_g x * swap (y u).succ (0 : Fin (d+1));let y1:=_g y * swap u.succ (0 : Fin (d+1));let z1:=_g z
 have hfx1' : fullCycleType x1=2::ₘ(b_rem.card+c.card) ::ₘ
     Multiset.replicate (d - (b_rem.card+c.card+1)) 1:=by
   have h1:=hfx1;rw [hxu,hfx] at h1
   have hsub : d - (b_rem.card+c.card)=(d - (b_rem.card+c.card+1))+1:=by omega
   rw [hsub,Multiset.replicate_succ] at h1
   have h2 : fullCycleType x1+{1} =
       (2::ₘ(b_rem.card+c.card)::ₘMultiset.replicate (d - (b_rem.card+c.card+1)) 1)+{1}:=by
     rw [h1];simp only [← singleton_add];set R:=Multiset.replicate (d - (b_rem.card+c.card+1)) 1
     calc ({b_rem.card+c.card}+({1}+R))+{2}
         = {2}+({b_rem.card+c.card}+({1}+R)):=add_comm _ _
       _={2}+({b_rem.card+c.card}+(R+{1})):=by rw [add_comm ({1} : Multiset ℕ) R]
       _={2}+(({b_rem.card+c.card}+R)+{1}):=by rw [← add_assoc {b_rem.card+c.card} R {1}]
       _=({2}+({b_rem.card+c.card}+R))+{1}:=by rw [← add_assoc {2}]
   exact add_right_cancel h2
 have hfy1' : fullCycleType y1=(w+1)::ₘb_rem:=by
   have h1:=hfy1;rw [hyu,hfy] at h1
   have h2 : fullCycleType y1+{w}=((w+1)::ₘb_rem)+{w}:=by
     rw [h1];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfz1' : fullCycleType z1=1::ₘc:=by
   rw [hfz1,hfz];simp only [← singleton_add];abel
 have hx0' : oL x1 (y1 0)=2:=by
   have hy1_0 : y1 0=(y u).succ:=by simp [y1,_l]
   rw [hy1_0,_B (_g x) (_b x (y u)),
     _n,_v,hxu]
 exact ⟨x1,y1,z1,0,hxyz1,htr1,hfx1',hfy1',hfz1',hz0,hx0'⟩

private lemma _aS {d p q s : ℕ} {b c : Multiset ℕ}
   (h : _a3 d p q s b c) :
   _ax (d+1) (p+1) q s b (2::ₘc):=by
 rcases h with ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hzu,hxu⟩;rcases _bC hxyz htr u with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,hy0,_,_,_,_,_⟩;let x1:=_g x * swap (y u).succ (0 : Fin (d+1));let y1:=_g y;let z1:=swap u.succ (0 : Fin (d+1)) * _g z
 have hfx1' : fullCycleType x1=(p+1)::ₘq::ₘMultiset.replicate s 1:=by
   have h1:=hfx1;rw [hxu,hfx] at h1
   have h2 : fullCycleType x1+{p}=((p+1)::ₘq::ₘMultiset.replicate s 1)+{p}:=by
     rw [h1];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfy1' : fullCycleType y1=1::ₘb:=by
   rw [hfy1,hfy];simp only [← singleton_add];abel
 have hfz1' : fullCycleType z1=2::ₘc:=by
   have h1:=hfz1;rw [hzu,hfz] at h1
   have h2 : fullCycleType z1+{1}=(2::ₘc)+{1}:=by
     rw [h1];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hx0' : oL x1 (y1 0)=p+1:=by
   have hy1_0 : y1 0=0:=_p y
   have hsc : x1.SameCycle (y u).succ 0:=⟨1,by simp [x1,_p]⟩
   rw [hy1_0,← _e hsc,
     _B (_g x) (_b x (y u)),
     _n,_v,hxu]
 exact ⟨x1,y1,z1,0,hxyz1,htr1,hfx1',hfy1',hfz1',hy0,hx0'⟩

private lemma _bA {d p q s : ℕ} {b c : Multiset ℕ}
   (h : _ax d p q s b c) :
   _a3 (d+1) (p+1) q s (2::ₘb) c:=by
 rcases h with ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,hxu⟩;rcases _aL hxyz htr u with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,_,hz0,_,_,_,_⟩;let x1:=_g x * swap (y u).succ (0 : Fin (d+1));let y1:=_g y * swap u.succ (0 : Fin (d+1));let z1:=_g z
 have hfx1' : fullCycleType x1=(p+1)::ₘq::ₘMultiset.replicate s 1:=by
   have h1:=hfx1;rw [hxu,hfx] at h1
   have h2 : fullCycleType x1+{p}=((p+1)::ₘq::ₘMultiset.replicate s 1)+{p}:=by
     rw [h1];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfy1' : fullCycleType y1=2::ₘb:=by
   have h1:=hfy1;rw [hyu,hfy] at h1
   have h2 : fullCycleType y1+{1}=(2::ₘb)+{1}:=by
     rw [h1];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfz1' : fullCycleType z1=1::ₘc:=by
   rw [hfz1,hfz];simp only [← singleton_add];abel
 have hx0' : oL x1 (y1 0)=p+1:=by
   have hy1_0 : y1 0=(y u).succ:=by simp [y1,_l]
   rw [hy1_0,_B (_g x) (_b x (y u)),
     _n,_v,hxu]
 exact ⟨x1,y1,z1,0,hxyz1,htr1,hfx1',hfy1',hfz1',hz0,hx0'⟩

private lemma _bf (k : ℕ) :
   ∀ {d p q s : ℕ} {b c : Multiset ℕ},
   _a3 d p q s b c →
   _a3 (d+2 * k) (p+2 * k) q s
     (Multiset.replicate k 2+b) (Multiset.replicate k 2+c):=by
 induction k with
 | zero => intro d p q s b c h;simpa using h
 | succ k ih =>
   intro d p q s b c h;have h1:=_bA (_aS (ih h))
   exact _a3.cast (by omega) (by omega)
     (by rw [Multiset.replicate_succ,cons_add])
     (by rw [Multiset.replicate_succ,cons_add]) h1

private def _r {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) : Perm (Fin (d₁ + d₂)) :=
 finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)

private lemma _aI {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (i : Fin d₁) :
   _r p₁ p₂ (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl (p₁ i)):=by
 simp [_r]

private lemma _aB {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (j : Fin d₂) :
   _r p₁ p₂ (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr (p₂ j)):=by
 simp [_r]

private lemma _bQ {d₁ d₂ : ℕ} :
   _r (1 : Perm (Fin d₁)) (1 : Perm (Fin d₂))=1:=by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_r]

private lemma _bE {d₁ d₂ : ℕ} (p₁ q₁ : Perm (Fin d₁)) (p₂ q₂ : Perm (Fin d₂)) :
   _r (p₁ * q₁) (p₂ * q₂)=_r p₁ p₂ * _r q₁ q₂ := by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_r]

private lemma _bP {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   (_r p₁ p₂)⁻¹ = _r p₁⁻¹ p₂⁻¹ :=
 (eq_inv_of_mul_eq_one_right (by rw [← _bE,mul_inv_cancel,mul_inv_cancel,_bQ])).symm

private lemma _aW {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (i : Fin d₁) :
   (_r p₁ p₂ ^ k) (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl ((p₁ ^ k) i)):=by
 induction k using Int.induction_on generalizing i with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_aI,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _bP,_aI,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _bq {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (j : Fin d₂) :
   (_r p₁ p₂ ^ k) (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr ((p₂ ^ k) j)):=by
 induction k using Int.induction_on generalizing j with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_aB,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _bP,_aB,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _aT {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b : Fin d₁) :
   (_r p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
     p₁.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_aW] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inl.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_aW p₁ p₂ k a⟩

private lemma _aU {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b : Fin d₂) :
   (_r p₁ p₂).SameCycle (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) ↔
     p₂.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_bq] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inr.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_bq p₁ p₂ k a⟩

private lemma _a2 {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a : Fin d₁) (b : Fin d₂) :
   ¬ (_r p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)):=by
 rintro ⟨k,hk⟩
 rw [_aW] at hk;have:=finSumFinEquiv.injective hk;exact Sum.inl_ne_inr this

private lemma _bc {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a : Fin d₁) :
   oL (_r p₁ p₂) (finSumFinEquiv (Sum.inl a))=oL p₁ a:=by
 classical
 have h : _A (_r p₁ p₂) (finSumFinEquiv (Sum.inl a)) =
     (_A p₁ a).image (fun i => finSumFinEquiv (Sum.inl i)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_k,mem_image,_aT];constructor
     · intro hi;exact ⟨i,hi,rfl⟩
     · rintro ⟨j,hj,hjeq⟩
       have:=Sum.inl.inj (finSumFinEquiv.injective hjeq);exact this ▸ hj
   | inr j =>
     simp only [_k,mem_image];constructor
     · intro hsc;exact absurd hsc (_a2 p₁ p₂ a j)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inl_ne_inr
 rw [oL,oL,h,Finset.card_image_of_injective];intro i j hij;exact Sum.inl.inj (finSumFinEquiv.injective hij)

private lemma _bd {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (b : Fin d₂) :
   oL (_r p₁ p₂) (finSumFinEquiv (Sum.inr b))=oL p₂ b:=by
 classical
 have h : _A (_r p₁ p₂) (finSumFinEquiv (Sum.inr b)) =
     (_A p₂ b).image (fun j => finSumFinEquiv (Sum.inr j)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_k,mem_image];constructor
     · intro hsc;exact absurd hsc.symm (_a2 p₁ p₂ i b)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inr_ne_inl
   | inr j =>
     simp only [_k,mem_image,_aU];constructor
     · intro hj;exact ⟨j,hj,rfl⟩
     · rintro ⟨k,hk,hkeq⟩
       have:=Sum.inr.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
 rw [oL,oL,h,Finset.card_image_of_injective];intro i j hij;exact Sum.inr.inj (finSumFinEquiv.injective hij)

private lemma _az {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   fullCycleType (_r p₁ p₂)=fullCycleType p₁ + fullCycleType p₂ := by
 classical
 ext m
 by_cases hm : m=0
 · subst hm
   have h0 : ∀ {d : ℕ} (p : Perm (Fin d)),(fullCycleType p).count 0=0:=fun p =>
     count_eq_zero.mpr (fun hmem => by
       simp only [fullCycleType,mem_add,Multiset.mem_replicate] at hmem;rcases hmem with hct | ⟨_,h1⟩
       · have:=two_le_of_mem_cycleType hct;omega
       · omega)
   rw [count_add,h0,h0,h0]
 · have hm_pos : 0 < m:=Nat.pos_of_ne_zero hm;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [count_add,mul_add,_s,_s,_s]
   have hpart : (Finset.univ.filter (fun x : Fin (d₁ + d₂) => oL (_r p₁ p₂) x=m)) =
       (Finset.univ.filter (fun i : Fin d₁ => oL p₁ i=m)).image (fun i => finSumFinEquiv (Sum.inl i)) ∪
       (Finset.univ.filter (fun j : Fin d₂ => oL p₂ j=m)).image (fun j => finSumFinEquiv (Sum.inr j)):=by
     ext x
     obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
     cases s with
     | inl i =>
       simp only [Finset.mem_filter,mem_univ,true_and,mem_union,
         mem_image,_bc]
       constructor
       · intro hi;left;exact ⟨i,hi,rfl⟩
       · rintro (⟨k,hk,hkeq⟩ | ⟨k,_,hkeq⟩)
         · have:=Sum.inl.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
         · exact absurd (finSumFinEquiv.injective hkeq) Sum.inr_ne_inl
     | inr j =>
       simp only [Finset.mem_filter,mem_univ,true_and,mem_union,
         mem_image,_bd]
       constructor
       · intro hj;right;exact ⟨j,hj,rfl⟩
       · rintro (⟨k,_,hkeq⟩ | ⟨k,hk,hkeq⟩)
         · exact absurd (finSumFinEquiv.injective hkeq) Sum.inl_ne_inr
         · have:=Sum.inr.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
   have hdisj : Disjoint
       ((Finset.univ.filter (fun i : Fin d₁ => oL p₁ i=m)).image (fun i => finSumFinEquiv (Sum.inl i)))
       ((Finset.univ.filter (fun j : Fin d₂ => oL p₂ j=m)).image (fun j => finSumFinEquiv (Sum.inr j))):=by
     rw [Finset.disjoint_left];intro x hx1 hx2;rcases mem_image.mp hx1 with ⟨i,_,rfl⟩;rcases mem_image.mp hx2 with ⟨j,_,heq⟩;exact Sum.inr_ne_inl (finSumFinEquiv.injective heq)
   rw [hpart,Finset.card_union_of_disjoint hdisj,
     Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj (finSumFinEquiv.injective h)),
     Finset.card_image_of_injective _ (fun a b h => Sum.inr.inj (finSumFinEquiv.injective h))]

private lemma _bo {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := finSumFinEquiv (Sum.inl u₁);let i₂ := finSumFinEquiv (Sum.inr u₂);let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
   (_r x₁ x₂ * swap j₁ j₂) * (_r y₁ y₂ * swap i₁ i₂) * _r z₁ z₂ = 1:=by
 intro i₁ i₂ j₁ j₂
 have hcomm : swap j₁ j₂ * _r y₁ y₂ = _r y₁ y₂ * swap i₁ i₂ := by
   apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl a =>
     simp only [Perm.mul_apply,_aI]
     by_cases ha : a=u₁
     · subst ha;have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inl a))=i₂ := swap_apply_left i₁ i₂;have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inl (y₁ a)))=j₂ := swap_apply_left j₁ j₂;rw [h1,h2];exact (_aB y₁ y₂ u₂).symm
     · have hne1 : finSumFinEquiv (Sum.inl a)≠ i₁ := fun h => ha (Sum.inl.inj (finSumFinEquiv.injective h));have hne2 : finSumFinEquiv (Sum.inl a)≠ i₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
       have hne3 : finSumFinEquiv (Sum.inl (y₁ a))≠ j₁ := fun h =>
         ha (y₁.injective (Sum.inl.inj (finSumFinEquiv.injective h)))
       have hne4 : finSumFinEquiv (Sum.inl (y₁ a))≠ j₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h);rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_aI]
   | inr b =>
     simp only [Perm.mul_apply,_aB]
     by_cases hb : b=u₂
     · subst hb;have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inr b))=i₁ := swap_apply_right i₁ i₂;have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inr (y₂ b)))=j₁ := swap_apply_right j₁ j₂;rw [h1,h2];exact (_aI y₁ y₂ u₁).symm
     · have hne1 : finSumFinEquiv (Sum.inr b)≠ i₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h);have hne2 : finSumFinEquiv (Sum.inr b)≠ i₂ := fun h => hb (Sum.inr.inj (finSumFinEquiv.injective h));have hne3 : finSumFinEquiv (Sum.inr (y₂ b))≠ j₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
       have hne4 : finSumFinEquiv (Sum.inr (y₂ b))≠ j₂ := fun h =>
         hb (y₂.injective (Sum.inr.inj (finSumFinEquiv.injective h)))
       rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_aB]
 calc (_r x₁ x₂ * swap j₁ j₂) * (_r y₁ y₂ * swap i₁ i₂) * _r z₁ z₂
     = _r x₁ x₂ * (swap j₁ j₂ * _r y₁ y₂) * swap i₁ i₂ * _r z₁ z₂ := by group
   _=_r x₁ x₂ * (_r y₁ y₂ * swap i₁ i₂) * swap i₁ i₂ * _r z₁ z₂ := by rw [hcomm]
   _=_r x₁ x₂ * _r y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * _r z₁ z₂ := by group
   _=_r x₁ x₂ * _r y₁ y₂ * _r z₁ z₂ := by rw [swap_mul_self,mul_one]
   _=_r (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by rw [_bE,_bE]
   _=1:=by rw [hxyz₁,hxyz₂,_bQ]

private lemma _bp {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := finSumFinEquiv (Sum.inl u₁);let i₂ := finSumFinEquiv (Sum.inr u₂);let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
   Transitive (_r x₁ x₂ * swap j₁ j₂) (_r y₁ y₂ * swap i₁ i₂) (_r z₁ z₂):=by
 intro i₁ i₂ j₁ j₂;have hxyz':=_bo hxyz₁ hxyz₂ u₁ u₂;rw [_x hxyz'];set y':=_r y₁ y₂ * swap i₁ i₂;set z':=_r z₁ z₂;set G:=Subgroup.closure ({y',z'} : Set (Perm (Fin (d₁ + d₂))))
 have hy'_mem : y' ∈ G:=subset_closure (by simp)
 have hz'_mem : z' ∈ G:=subset_closure (by simp)
 have hnot : ¬ (_r y₁ y₂).SameCycle i₁ i₂ := _a2 y₁ y₂ u₁ u₂
 have hstep_y : ∀ a b : Fin (d₁ + d₂),(_r y₁ y₂).SameCycle a b→ ∃ g ∈ G,g a=b:=by
   intro a b hab
   have hsc : y'.SameCycle a b:=by
     by_cases ha1 : (_r y₁ y₂).SameCycle i₁ a
     · have hb1 : (_r y₁ y₂).SameCycle i₁ b:=ha1.trans hab;have h1:=(_z (_r y₁ y₂) hnot a).mpr (Or.inl ha1);have h2:=(_z (_r y₁ y₂) hnot b).mpr (Or.inl hb1);exact h1.symm.trans h2
     · by_cases ha2 : (_r y₁ y₂).SameCycle i₂ a
       · have hb2 : (_r y₁ y₂).SameCycle i₂ b:=ha2.trans hab;have h1:=(_z (_r y₁ y₂) hnot a).mpr (Or.inr ha2);have h2:=(_z (_r y₁ y₂) hnot b).mpr (Or.inr hb2);exact h1.symm.trans h2
       · exact (_ar (_r y₁ y₂) ha1 ha2).mpr hab
   rcases hsc with ⟨k,hk⟩;exact ⟨y' ^ k,Subgroup.zpow_mem G hy'_mem k,hk⟩
 have hreach_inl : ∀ a b : Fin d₁,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inl a))=finSumFinEquiv (Sum.inl b):=by
   intro a b;have h1:=(_x hxyz₁).mp htr₁ a b;rcases h1 with ⟨g₁,hg₁,rfl⟩
   induction hg₁ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_aT y₁ y₂ a (y₁ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_aI z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_w] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hreach_inr : ∀ a b : Fin d₂,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inr a))=finSumFinEquiv (Sum.inr b):=by
   intro a b;have h2:=(_x hxyz₂).mp htr₂ a b;rcases h2 with ⟨g₂,hg₂,rfl⟩
   induction hg₂ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_aU y₁ y₂ a (y₂ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_aB z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_w] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hbridge : ∃ g ∈ G,g i₁ = finSumFinEquiv (Sum.inr (y₂ u₂)):=by
   refine ⟨y',hy'_mem,?_⟩;change _r y₁ y₂ (swap i₁ i₂ i₁)=finSumFinEquiv (Sum.inr (y₂ u₂));rw [swap_apply_left,_aB]
 intro p q;obtain ⟨sp,rfl⟩:=finSumFinEquiv.surjective p;obtain ⟨sq,rfl⟩:=finSumFinEquiv.surjective q
 cases sp with
 | inl a =>
   cases sq with
   | inl b => exact hreach_inl a b
   | inr b =>
     rcases hreach_inl a u₁ with ⟨g1,hg1,heq1⟩;rcases hbridge with ⟨gb,hgb,heqb⟩;rcases hreach_inr (y₂ u₂) b with ⟨g2,hg2,heq2⟩
     exact ⟨g2 * gb * g1,Subgroup.mul_mem G (Subgroup.mul_mem G hg2 hgb) hg1,by
       rw [Perm.mul_apply,Perm.mul_apply,heq1,show finSumFinEquiv (Sum.inl u₁)=i₁ from rfl,
         heqb,heq2]⟩
 | inr a =>
   cases sq with
   | inr b => exact hreach_inr a b
   | inl b =>
     rcases hreach_inr a (y₂ u₂) with ⟨g1,hg1,heq1⟩;rcases hbridge with ⟨gb,hgb,heqb⟩;rcases hreach_inl u₁ b with ⟨g2,hg2,heq2⟩
     have hbinv : gb⁻¹ (finSumFinEquiv (Sum.inr (y₂ u₂)))=i₁ :=
       (Perm.inv_eq_iff_eq).mpr heqb.symm
     exact ⟨g2 * gb⁻¹ * g1,Subgroup.mul_mem G (Subgroup.mul_mem G hg2 (Subgroup.inv_mem G hgb)) hg1,by
       rw [Perm.mul_apply,Perm.mul_apply,heq1,hbinv,
         show i₁ = finSumFinEquiv (Sum.inl u₁) from rfl,heq2]⟩

private lemma _aA {d₁ d₂ p q w₁ w₂ : ℕ}
   {b₁_rem b₂_rem c₁ c₂ : Multiset ℕ}
   (hp_card : b₁_rem.card+1+c₁.card=p+1)
   (hq_card : b₂_rem.card+1+c₂.card=q)
   (hd₁_ge : p+1≤ d₁) (_hd₂_ge : q - 1≤ d₂) (hq2 : 2≤ q)
   (ht₁ : _t d₁ (w₁ ::ₘ b₁_rem) c₁ w₁)
   (ht₂ : _F d₂ (w₂ ::ₘ b₂_rem) c₂) :
   ∃ x y z : Perm (Fin (d₁ + d₂)),
     fullCycleType x=p::ₘq::ₘMultiset.replicate ((d₁ - p - 1)+(d₂ - (q - 1))) 1 ∧
     fullCycleType y=(w₁ + w₂)::ₘ(b₁_rem+b₂_rem) ∧
     fullCycleType z=c₁ + c₂ ∧
     x * y * z=1∧Transitive x y z:=by
 rcases ht₁ with ⟨x₁,y₁,z₁,g₁,u₁,hxyz₁,htr₁,_,hfx₁,hfy₁,hfz₁,hyu₁,hxu₁,_,_⟩;rcases ht₂ with ⟨x₂,y₂,z₂,g₂,hxyz₂,htr₂,hgoL₂,hfx₂,hfy₂,hfz₂,hyf₂,_⟩
 have hw₂_mem : w₂ ∈ fullCycleType y₂ := by rw [hfy₂];exact mem_cons_self _ _
 rcases _i hw₂_mem with ⟨u₂0,hu₂0⟩;rcases hyf₂ u₂0 with ⟨u₂,hysc₂,hxsc₂⟩
 have hyu₂ : oL y₂ u₂ = w₂ := by rw [← _e hysc₂,hu₂0]
 have hc1_eq : (w₁ ::ₘ b₁_rem).card+c₁.card - 1=p:=by simp;omega
 have hc2_eq : (w₂ ::ₘ b₂_rem).card+c₂.card - 1=q - 1:=by simp;omega
 have hxu₂ : oL x₂ (y₂ u₂)=q - 1:=by rw [← _e hxsc₂,hgoL₂,hc2_eq]
 rw [hc1_eq] at hfx₁;rw [hc2_eq] at hfx₂;let i₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl u₁);let i₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr u₂);let j₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr (y₂ u₂));let x':=_r x₁ x₂ * swap j₁ j₂;let y':=_r y₁ y₂ * swap i₁ i₂;let z':=_r z₁ z₂;have hxyz' : x' * y' * z'=1:=_bo hxyz₁ hxyz₂ u₁ u₂;have htr' : Transitive x' y' z':=_bp hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂;have hnot_y : ¬ (_r y₁ y₂).SameCycle i₁ i₂ := _a2 y₁ y₂ u₁ u₂;have hnot_x : ¬ (_r x₁ x₂).SameCycle j₁ j₂ := _a2 x₁ x₂ (y₁ u₁) (y₂ u₂)
 have hfy' : fullCycleType y'=(w₁ + w₂)::ₘ(b₁_rem+b₂_rem):=by
   have h:=_J (_r y₁ y₂) hnot_y;rw [_az,_bc,_bd,hfy₁,hfy₂,hyu₁,hyu₂] at h
   have h2 : fullCycleType y'+({w₁}+{w₂}) =
       ((w₁ + w₂)::ₘ(b₁_rem+b₂_rem))+({w₁}+{w₂}):=by
     calc fullCycleType y'+({w₁}+{w₂})
         = fullCycleType y'+{w₁,w₂}:=by rfl
       _=(w₁ ::ₘ b₁_rem)+(w₂ ::ₘ b₂_rem)+{w₁ + w₂}:=h
       _=((w₁ + w₂)::ₘ(b₁_rem+b₂_rem))+({w₁}+{w₂}):=by
         simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfz' : fullCycleType z'=c₁ + c₂ := by
   rw [show z'=_r z₁ z₂ from rfl,_az,hfz₁,hfz₂]
 have hfx' : fullCycleType x'=p::ₘq::ₘMultiset.replicate ((d₁ - p - 1)+(d₂ - (q - 1))) 1:=by
   have h:=_J (_r x₁ x₂) hnot_x;rw [_az,_bc,_bd,hfx₁,hfx₂,hxu₁,hxu₂] at h
   have hq_add : 1+(q - 1)=q:=by omega
   have hs1_eq : d₁ - p=(d₁ - p - 1)+1:=by omega
   rw [hq_add,hs1_eq,Multiset.replicate_succ] at h
   have h2 : fullCycleType x'+({1}+{q - 1}) =
       (p::ₘq::ₘMultiset.replicate ((d₁ - p - 1)+(d₂ - (q - 1))) 1)+({1}+{q - 1}):=by
     calc fullCycleType x'+({1}+{q - 1})
         = fullCycleType x'+{1,q - 1}:=by rfl
       _=(p::ₘ1::ₘMultiset.replicate (d₁ - p - 1) 1) +
           ((q - 1)::ₘMultiset.replicate (d₂ - (q - 1)) 1)+{q}:=h
       _=(p::ₘq::ₘMultiset.replicate ((d₁ - p - 1)+(d₂ - (q - 1))) 1)+({1}+{q - 1}):=by
         rw [replicate_add];simp only [← singleton_add];abel
   exact add_right_cancel h2
 exact ⟨x',y',z',hfx',hfy',hfz',hxyz',htr'⟩

private def _aN (L : List ℕ) (k : ℕ) : ℕ := (L.take k).sum

private lemma _ad {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
   {i j : ℕ} (hij : i≤ j) (hj : j < L.length) : L[i]≤ L[j]:=by
 rcases eq_or_lt_of_le hij with rfl | hlt
 · exact le_rfl
 · exact List.pairwise_iff_getElem.mp hsort i j (by omega) hj hlt

private lemma _a8 {L : List ℕ} (hpos : ∀ x ∈ L,1≤ x) : L.length≤ L.sum:=by
 induction L with
 | nil => simp
 | cons a t ih =>
   simp only [length_cons,List.sum_cons]
   have ha:=hpos a (by simp)
   have ht:=ih (fun x hx => hpos x (by simp [hx]))
   omega

private lemma _bm {P : ℕ → Prop} [DecidablePred P] {a b : ℕ}
   (hab : a≤ b) (ha : P a) :
   ∃ k,a≤ k∧k≤ b∧P k∧(k < b→ ¬ P (k+1)):=by
 induction b with
 | zero =>
   have ha0 : a=0:=by omega
   subst ha0;exact ⟨0,le_rfl,le_rfl,ha,by omega⟩
 | succ b ih =>
   by_cases hPb : P (b+1)
   · exact ⟨b+1,hab,le_rfl,hPb,by omega⟩
   · by_cases heq : a=b+1
     · subst heq;exact absurd ha hPb
     · rcases ih (by omega) with ⟨k,hak,hkb,hPk,hnext⟩
       refine ⟨k,hak,by omega,hPk,fun hlt => ?_⟩
       by_cases hkb' : k=b
       · subst hkb';exact hPb
       · exact hnext (by omega)

private lemma _an {d : ℕ} {p : Perm (Fin d)} {u : Fin d}
   (h2 : oL p u=2) : p (p u)=u∧p u≠ u:=by
 have hne : p u≠ u:=fun hf => by have:=(_S p u).mpr hf;omega
 have hcy : (p.cycleOf u).IsCycle:=Equiv.Perm.isCycle_cycleOf p hne
 have hord : orderOf (p.cycleOf u)=2:=by
   rw [Equiv.Perm.IsCycle.orderOf hcy,← _am hne];exact h2
 have hpow : (p.cycleOf u) ^ 2=1:=by rw [← hord,pow_orderOf_eq_one]
 have hpp : (p ^ 2) u=u:=by
   have:=congrArg (fun q : Perm (Fin d) => q u) hpow;simpa [Equiv.Perm.cycleOf_pow_apply_self] using this
 exact ⟨by simpa [sq] using hpp,hne⟩

private lemma _aR {d : ℕ} {p : Perm (Fin d)} {u v : Fin d}
   (h2 : oL p u=2) (hsc : p.SameCycle u v) : v=u∨v=p u:=by
 rcases _an h2 with ⟨hpp,_⟩;rcases hsc with ⟨k,rfl⟩
 have hpow : ∀ n : ℕ,(p ^ n) u=u∨(p ^ n) u=p u:=by
   intro n;induction n with
   | zero => exact Or.inl rfl
   | succ n ih =>
     rw [pow_succ',Perm.mul_apply];rcases ih with h | h
     · exact Or.inr (by rw [h])
     · exact Or.inl (by rw [h,hpp])
 have hinv : p⁻¹ u=p u:=by rw [inv_eq_iff_eq];exact hpp.symm
 cases k with
 | ofNat n => simpa using hpow n
 | negSucc n =>
   have hneg : ∀ m : ℕ,(p⁻¹ ^ m) u=u∨(p⁻¹ ^ m) u=p u:=by
     intro m;induction m with
     | zero => exact Or.inl rfl
     | succ m ih =>
       rw [pow_succ',Perm.mul_apply];rcases ih with h | h
       · exact Or.inr (by rw [h,hinv])
       · exact Or.inl (by rw [h,_X])
   simpa [zpow_negSucc,inv_pow] using hneg (n+1)

private def _f (d p q s : ℕ) (bC bP bQ : List ℕ) : Prop :=
 ∃ (x y z : Perm (Fin d)) (fp fq : Fin d) (uC uP uQ : List (Fin d)),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
   fullCycleType y=((bC ++ bP ++ bQ : List ℕ) : Multiset ℕ) ∧
   fullCycleType z=Multiset.replicate (d / 2) 2 ∧
   2 * (d / 2)=d ∧
   oL x fp=p∧oL x fq=q ∧ ¬ x.SameCycle fp fq ∧
   uC.map (oL y)=bC∧uP.map (oL y)=bP∧uQ.map (oL y)=bQ ∧
   (uC ++ uP ++ uQ).Pairwise (fun a b => ¬ y.SameCycle a b) ∧
   (∀ u ∈ uC,(∃ a,y.SameCycle u a∧x.SameCycle (y a) fp) ∧
              (∃ a,y.SameCycle u a∧x.SameCycle (y a) fq)) ∧
   (∀ u ∈ uP,∃ a,y.SameCycle u a∧x.SameCycle (y a) fp) ∧
   (∀ u ∈ uQ,∃ a,y.SameCycle u a∧x.SameCycle (y a) fq)

private lemma _f.swap_pq {d p q s : ℕ} {bC bP bQ : List ℕ}
   (h : _f d p q s bC bP bQ) : _f d q p s bC bQ bP:=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,hxyz,htr,hfx,hfy,hfz,hd2,
   hfp,hfq,hne,hmC,hmP,hmQ,hpw,hiC,hiP,hiQ⟩
 refine ⟨x,y,z,fq,fp,uC,uQ,uP,hxyz,htr,?_,?_,hfz,hd2,hfq,hfp,
   fun h => hne h.symm,hmC,hmQ,hmP,?_,fun u hu => ⟨(hiC u hu).2,(hiC u hu).1⟩,hiQ,hiP⟩
 · rw [hfx,cons_swap]
 · rw [hfy]
   have hperm : (bC ++ bP ++ bQ).Perm (bC ++ bQ ++ bP):=by
     rw [append_assoc,append_assoc];exact List.Perm.append_left bC perm_append_comm
   exact coe_eq_coe.mpr hperm
 · have hperm : (uC ++ uP ++ uQ).Perm (uC ++ uQ ++ uP):=by
     rw [append_assoc,append_assoc];exact List.Perm.append_left uC perm_append_comm
   exact (hperm.pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw

private lemma _f.perm {d p q s : ℕ} {bC bC' bP bP' bQ bQ' : List ℕ}
   (hC : bC.Perm bC') (hP : bP.Perm bP') (hQ : bQ.Perm bQ')
   (h : _f d p q s bC bP bQ) : _f d p q s bC' bP' bQ':=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,hxyz,htr,hfx,hfy,hfz,hd2,
   hfp,hfq,hne,hmC,hmP,hmQ,hpw,hiC,hiP,hiQ⟩
 have liftPerm : ∀ {b b' : List ℕ},b.Perm b' →
     ∀ {u : List (Fin d)},u.map (oL y)=b→ ∃ u' : List (Fin d),u.Perm u'∧u'.map (oL y)=b':=by
   intro b b' hp
   induction hp with
   | nil =>
     intro u hm;have hu : u=[]:=List.map_eq_nil_iff.mp hm;subst hu;exact ⟨[],List.Perm.refl _,rfl⟩
   | cons _ _ ih =>
     intro u hm;rcases u with _ | ⟨a,us⟩
     · simp at hm
     simp only [List.map_cons,List.cons.injEq] at hm;rcases ih hm.2 with ⟨us',hus',hms'⟩
     exact ⟨a :: us',hus'.cons a,by simp [hm.1,hms']⟩
   | swap _ _ _ =>
     intro u hm;rcases u with _ | ⟨a,_ | ⟨b,us⟩⟩
     · simp at hm
     · simp at hm
     simp only [List.map_cons,List.cons.injEq] at hm
     exact ⟨b :: a :: us,List.Perm.swap b a us,by simp [hm.1,hm.2.1,hm.2.2]⟩
   | trans _ _ ih1 ih2 =>
     intro u hm;rcases ih1 hm with ⟨u1,hu1,hm1⟩;rcases ih2 hm1 with ⟨u2,hu2,hm2⟩;exact ⟨u2,hu1.trans hu2,hm2⟩
 rcases liftPerm hC hmC with ⟨uC',huC,hmC'⟩;rcases liftPerm hP hmP with ⟨uP',huP,hmP'⟩;rcases liftPerm hQ hmQ with ⟨uQ',huQ,hmQ'⟩;have hperm_u : (uC ++ uP ++ uQ).Perm (uC' ++ uP' ++ uQ'):=(huC.append huP).append huQ;have hperm_b : (bC ++ bP ++ bQ).Perm (bC' ++ bP' ++ bQ'):=(hC.append hP).append hQ
 refine ⟨x,y,z,fp,fq,uC',uP',uQ',hxyz,htr,hfx,?_,hfz,hd2,
   hfp,hfq,hne,hmC',hmP',hmQ',?_,
   fun u hu => hiC u (huC.mem_iff.mpr hu),
   fun u hu => hiP u (huP.mem_iff.mpr hu),
   fun u hu => hiQ u (huQ.mem_iff.mpr hu)⟩
 · rw [hfy];exact coe_eq_coe.mpr hperm_b
 · exact (hperm_u.pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw

private lemma _f.base_one : _f 2 1 1 0 [2] [] []:=by
 have hct : (swap (0 : Fin 2) 1).cycleType={2}:=by
   have hcy : (swap (0 : Fin 2) 1).IsCycle:=Equiv.Perm.isCycle_swap (by decide)
   rw [hcy.cycleType];decide
 refine ⟨1,swap (0 : Fin 2) 1,swap (0 : Fin 2) 1,1,0,[0],[],[],
   by decide,?_,?_,?_,?_,by decide,?_,?_,?_,?_,rfl,rfl,
   by simp,?_,by simp,by simp⟩
 · rw [_x (by decide)]
   intro i j
   fin_cases i <;> fin_cases j
   · exact ⟨1,Subgroup.one_mem _,rfl⟩
   · exact ⟨swap 0 1,subset_closure (by simp),by decide⟩
   · exact ⟨swap 0 1,subset_closure (by simp),by decide⟩
   · exact ⟨1,Subgroup.one_mem _,rfl⟩
 · simp [fullCycleType]
 · simp [fullCycleType,hct]
 · simp [fullCycleType,hct]
 · exact (_S (1 : Perm (Fin 2)) 1).mpr rfl
 · exact (_S (1 : Perm (Fin 2)) 0).mpr rfl
 · rintro ⟨k,hk⟩;simp at hk
 · have ho : oL (swap (0 : Fin 2) 1) 0=2:=by
     have hcy : (swap (0 : Fin 2) 1).IsCycle:=Equiv.Perm.isCycle_swap (by decide)
     rw [_am (by decide),hcy.cycleOf_eq (by decide)];decide
   simp [ho]
 · intro u hu;simp at hu;subst hu
   exact ⟨⟨0,SameCycle.refl _ 0,by simp [SameCycle.refl]⟩,
          ⟨1,⟨1,by decide⟩,by simp [SameCycle.refl]⟩⟩

private lemma _o {α : Type*} (a : α) (l : List α) :
   ((a :: l : List α) : Multiset α)=a::ₘ(l : Multiset α):=rfl

private lemma _f.subdiv_cycle_core {d r : ℕ} (hr : 1≤ r) (hd : d=2 * r)
   (h : _f d r r 0 (List.replicate r 2) [] []) :
   _f (d+2) (r+1) (r+1) 0 (List.replicate (r+1) 2) [] []:=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,hxyz,htr,hfx,hfy,hfz,hd2,
   hfp,hfq,hne,hmC,hmP,hmQ,hpw,hiC,_,_⟩
 have huP_nil : uP=[]:=List.map_eq_nil_iff.mp hmP;have huQ_nil : uQ=[]:=List.map_eq_nil_iff.mp hmQ;subst huP_nil;subst huQ_nil
 have huC_ne : uC≠ []:=by intro h0;rw [h0] at hmC;simp at hmC;omega
 rcases List.exists_cons_of_ne_nil huC_ne with ⟨u0,uC_rest,huC_eq⟩
 have hu0_in : u0 ∈ uC:=by rw [huC_eq];simp
 have hy_u0_2 : oL y u0=2:=by
   have hmem : oL y u0 ∈ List.replicate r 2:=by
     rw [← hmC];exact List.mem_map.mpr ⟨u0,hu0_in,rfl⟩
   exact (List.mem_replicate.mp hmem).2
 rcases (hiC u0 hu0_in).1 with ⟨a1,hya1,hxa1_fp⟩;rcases (hiC u0 hu0_in).2 with ⟨a2,hya2,hxa2_fq⟩
 have hy_a1_2 : oL y a1=2:=by rw [← _e hya1];exact hy_u0_2
 have ha12_sc : y.SameCycle a1 a2:=hya1.symm.trans hya2
 have ha12_ne : a1≠ a2:=by
   intro heq;subst heq;exact hne (hxa1_fp.symm.trans hxa2_fq)
 rcases _an hy_a1_2 with ⟨hyya1,_⟩
 have ha2_eq : a2=y a1:=by
   rcases _aR hy_a1_2 ha12_sc with h0 | h0
   · exact absurd h0.symm ha12_ne
   · exact h0
 let u : Fin d:=a1
 have hxu_fq : x.SameCycle u fq:=by
   have : y a2=u:=by rw [ha2_eq,hyya1]
   rw [← this];exact hxa2_fq
 have hzu_2 : oL z u=2:=by
   have hm:=_H z u;rw [hfz,Multiset.mem_replicate] at hm;exact hm.2
 rcases _an hzu_2 with ⟨hzzu,huv_ne⟩;let v : Fin d:=z u
 have hxv_fp : x.SameCycle v fp:=by
   have hxyv : x (y u)=v:=by
     calc x (y u)=x (y (z v)):=by rw [hzzu]
       _=(x * y * z) v:=by simp [Perm.mul_apply]
       _=v:=by rw [hxyz];rfl
   have h1 : x.SameCycle (y u) v:=⟨1,by simpa using hxyv⟩
   exact h1.symm.trans hxa1_fp

 have h01 : (0 : Fin (d+2))≠ 1:=by intro h;have:=congrArg Fin.val h;simp at this
 have h10 : (1 : Fin (d+2))≠ 0:=h01.symm
 have h1_eq : (1 : Fin (d+2))=(0 : Fin (d+1)).succ:=by ext;simp
 let s2 : Fin d→ Fin (d+2):=fun i => i.succ.succ;have hs2_ne0 : ∀ i : Fin d,s2 i≠ 0:=fun i => Fin.succ_ne_zero _
 have hs2_ne1 : ∀ i : Fin d,s2 i≠ 1:=fun i h => by
   rw [h1_eq] at h;exact Fin.succ_ne_zero i (Fin.succ_injective _ h)
 have hs2_inj : Function.Injective s2:=fun _ _ h => Fin.succ_injective _ (Fin.succ_injective _ h);let t : Perm (Fin (d+2)):=swap (0 : Fin (d+2)) (s2 u);let x0 : Perm (Fin (d+2)):=_g (_g x);let y0 : Perm (Fin (d+2)):=_g (_g y);let z0 : Perm (Fin (d+2)):=_g (_g z);let x' : Perm (Fin (d+2)):=swap (s2 v) 1 * swap (s2 u) 0 * x0;let y' : Perm (Fin (d+2)):=y0 * swap (0 : Fin (d+2)) 1;let z' : Perm (Fin (d+2)):=t * z0 * t * swap (1 : Fin (d+2)) (s2 u);have hx0_0 : x0 0=0:=_p _
 have hx0_1 : x0 1=1:=by rw [h1_eq];simp only [x0,_l,_p]
 have hx0_s : ∀ i : Fin d,x0 (s2 i)=s2 (x i):=fun i => by simp only [x0,s2,_l]
 have hy0_0 : y0 0=0:=_p _
 have hy0_1 : y0 1=1:=by rw [h1_eq];simp only [y0,_l,_p]
 have hy0_s : ∀ i : Fin d,y0 (s2 i)=s2 (y i):=fun i => by simp only [y0,s2,_l]
 have hz0_0 : z0 0=0:=_p _
 have hz0_1 : z0 1=1:=by rw [h1_eq];simp only [z0,_l,_p]
 have hz0_s : ∀ i : Fin d,z0 (s2 i)=s2 (z i):=fun i => by simp only [z0,s2,_l]
 have huv_s : s2 v≠ s2 u:=fun h => huv_ne (hs2_inj h)
 have hyz_inv : ∀ i : Fin d,x (y (z i))=i:=fun i => by
   have:=congrArg (fun p : Perm (Fin d) => p i) hxyz;simpa [Perm.mul_apply] using this
 have hmul : x' * y' * z'=1:=by
   refine Equiv.ext fun w => ?_
   refine Fin.cases ?_ (fun w1 => Fin.cases ?_ (fun i => ?_) w1) w
   · simp only [Perm.mul_apply,Perm.one_apply,x',y',z',t]
     rw [swap_apply_of_ne_of_ne h01 (hs2_ne0 u).symm,
       swap_apply_left,hz0_s,swap_apply_of_ne_of_ne (hs2_ne0 v) huv_s,
       swap_apply_of_ne_of_ne (hs2_ne0 v) (hs2_ne1 v),hy0_s,hx0_s,hyz_inv,
       swap_apply_left,swap_apply_of_ne_of_ne (hs2_ne0 v).symm h01]
   · rw [← h1_eq];simp only [Perm.mul_apply,Perm.one_apply,x',y',z',t]
     rw [swap_apply_left,swap_apply_right,hz0_0,swap_apply_left,
       swap_apply_of_ne_of_ne (hs2_ne0 u) (hs2_ne1 u),hy0_s,hx0_s,
       show x (y u)=v from by rw [← hzzu];exact hyz_inv v,
       swap_apply_of_ne_of_ne huv_s (hs2_ne0 v),swap_apply_left]
   · change (x' * y' * z') (s2 i)=s2 i
     by_cases hiu : i=u
     · subst hiu;simp only [Perm.mul_apply,x',y',z',t]
       rw [swap_apply_right,swap_apply_of_ne_of_ne h10 (hs2_ne1 u).symm,
         hz0_1,swap_apply_of_ne_of_ne h10 (hs2_ne1 u).symm,
         swap_apply_right,hy0_0,hx0_0,swap_apply_right,
         swap_apply_of_ne_of_ne huv_s.symm (hs2_ne1 u)]
     · by_cases hiv : i=v
       · subst hiv;simp only [Perm.mul_apply,x',y',z',t]
         rw [swap_apply_of_ne_of_ne (hs2_ne1 v) huv_s,
           swap_apply_of_ne_of_ne (hs2_ne0 v) huv_s,hz0_s,hzzu,
           swap_apply_right,swap_apply_left,hy0_1,hx0_1,
           swap_apply_of_ne_of_ne (hs2_ne1 u).symm h10,swap_apply_right]
       · have hzi_ne_u : z i≠ u:=fun h => hiv (z.injective (by rw [h];exact hzzu.symm))
         have hzi_ne_v : z i≠ v:=fun h => hiu (z.injective h);simp only [Perm.mul_apply,x',y',z',t]
         rw [swap_apply_of_ne_of_ne (hs2_ne1 i) (fun h => hiu (hs2_inj h)),
           swap_apply_of_ne_of_ne (hs2_ne0 i) (fun h => hiu (hs2_inj h)),
           hz0_s,
           swap_apply_of_ne_of_ne (hs2_ne0 (z i)) (fun h => hzi_ne_u (hs2_inj h)),
           swap_apply_of_ne_of_ne (hs2_ne0 (z i)) (hs2_ne1 (z i)),
           hy0_s,hx0_s,hyz_inv,
           swap_apply_of_ne_of_ne (fun h => hiu (hs2_inj h)) (hs2_ne0 i),
           swap_apply_of_ne_of_ne (fun h => hiv (hs2_inj h)) (hs2_ne1 i)]
 have htr' : Transitive x' y' z':=by
   rw [_x hmul];have htr_yz:=(_x hxyz).mp htr;let G:=Subgroup.closure ({y',z'} : Set (Perm (Fin (d+2))))
   have hy' : y' ∈ G:=subset_closure (by simp)
   have hz' : z' ∈ G:=subset_closure (by simp)
   have hy01 : y' 0=1:=by simp only [y',Perm.mul_apply,swap_apply_left,hy0_1]
   have hz1u : z' 1=s2 u:=by
     simp only [z',t,Perm.mul_apply,swap_apply_left,swap_apply_right,hz0_0]
   have hz0v : z' 0=s2 v:=by
     simp only [z',t,Perm.mul_apply]
     rw [swap_apply_of_ne_of_ne h01 (hs2_ne0 u).symm,swap_apply_left,hz0_s,
       swap_apply_of_ne_of_ne (hs2_ne0 v) huv_s]
   have hstep : ∀ i : Fin d,
       (∃ g ∈ G,g (s2 i)=s2 (y i))∧(∃ g ∈ G,g (s2 i)=s2 (z i)):=by
     intro i
     refine ⟨⟨y',hy',by
       simp only [y',Perm.mul_apply,swap_apply_of_ne_of_ne (hs2_ne0 i) (hs2_ne1 i),hy0_s]⟩,?_⟩
     by_cases hiu : i=u
     · refine ⟨z' * y'⁻¹ * z',G.mul_mem (G.mul_mem hz' (G.inv_mem hy')) hz',?_⟩
       have hzu' : z' (s2 u)=1:=by
         simp only [z',t,Perm.mul_apply]
         rw [swap_apply_right,swap_apply_of_ne_of_ne h10 (hs2_ne1 u).symm,hz0_1,
           swap_apply_of_ne_of_ne h10 (hs2_ne1 u).symm]
       have hy10 : y'⁻¹ 1=0:=by rw [inv_eq_iff_eq];exact hy01.symm
       rw [hiu];simp only [Perm.mul_apply,hzu',hy10,hz0v];rfl
     · by_cases hiv : i=v
       · refine ⟨z' * y' * z',G.mul_mem (G.mul_mem hz' hy') hz',?_⟩
         have hzv' : z' (s2 v)=0:=by
           simp only [z',t,Perm.mul_apply]
           rw [swap_apply_of_ne_of_ne (hs2_ne1 v) huv_s,
             swap_apply_of_ne_of_ne (hs2_ne0 v) huv_s,hz0_s,hzzu,swap_apply_right]
         rw [hiv];simp only [Perm.mul_apply,hzv',hy01,hz1u];exact congrArg s2 hzzu.symm
       · have hzi_ne_u : z i≠ u:=fun h => hiv (z.injective (by rw [h];exact hzzu.symm))
         refine ⟨z',hz',?_⟩;simp only [z',t,Perm.mul_apply]
         rw [swap_apply_of_ne_of_ne (hs2_ne1 i) (fun h => hiu (hs2_inj h)),
           swap_apply_of_ne_of_ne (hs2_ne0 i) (fun h => hiu (hs2_inj h)),
           hz0_s,
           swap_apply_of_ne_of_ne (hs2_ne0 (z i)) (fun h => hzi_ne_u (hs2_inj h))]
   have hlift : ∀ g0 ∈ Subgroup.closure ({y,z} : Set (Perm (Fin d))),
       ∀ i : Fin d,∃ g ∈ G,g (s2 i)=s2 (g0 i):=by
     intro g0 hg0
     induction hg0 using closure_induction with
     | mem s hs => intro i;rcases hs with rfl | rfl;exact (hstep i).1;exact (hstep i).2
     | one => intro i;exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro i;rcases ih2 i with ⟨g2,hg2,h2⟩;rcases ih1 (f2 i) with ⟨g1,hg1,h1⟩
       exact ⟨g1 * g2,G.mul_mem hg1 hg2,by simp [h2,h1]⟩
     | inv f _ ih =>
       intro i;rcases ih (f⁻¹ i) with ⟨g,hg,h⟩;refine ⟨g⁻¹,G.inv_mem hg,?_⟩
       have h' : g (s2 (f⁻¹ i))=s2 i:=by simpa using h
       rw [← h',_X g]
   have hreach0 : ∀ w : Fin (d+2),∃ g ∈ G,g 0=w:=by
     intro w
     refine Fin.cases ⟨1,G.one_mem,rfl⟩ (fun w1 => Fin.cases ?_ (fun i => ?_) w1) w
     · rw [← h1_eq];exact ⟨y',hy',hy01⟩
     · rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
       exact ⟨g * z' * y',G.mul_mem (G.mul_mem hg hz') hy',
         by simp only [Perm.mul_apply,hy01,hz1u,hgg,hgi];rfl⟩
   intro a b;rcases hreach0 a with ⟨ga,hga,ha⟩;rcases hreach0 b with ⟨gb,hgb,hb⟩
   exact ⟨gb * ga⁻¹,G.mul_mem hgb (G.inv_mem hga),by simp [← ha,hb]⟩

 have hx0_sc : ∀ i j : Fin d,x0.SameCycle (s2 i) (s2 j)↔x.SameCycle i j:=fun i j => by
   simp only [x0,s2,_h]
 have hx0_n0 : ∀ i : Fin d,¬ x0.SameCycle (s2 i) 0:=fun i => _b (_g x) i.succ
 have hx0_n1 : ∀ i : Fin d,¬ x0.SameCycle (s2 i) 1:=fun i h => by
   rw [h1_eq] at h;exact _b x i ((_h (_g x) i.succ 0).mp h)
 have hx0_n01 : ¬ x0.SameCycle 0 1:=fun h => by
   rw [h1_eq] at h;exact _b (_g x) 0 h.symm
 have hx0_oL : ∀ i : Fin d,oL x0 (s2 i)=oL x i:=fun i => by simp only [x0,s2,_n]
 have hx0_oL0 : oL x0 0=1:=_v _
 have hx0_oL1 : oL x0 1=1:=by rw [h1_eq];simp only [x0,_n,_v]
 have hnuv : ¬ x0.SameCycle (s2 u) (s2 v):=fun hc =>
   hne (hxv_fp.symm.trans (((hx0_sc u v).mp hc).symm.trans hxu_fq))
 have hn0v : ¬ x0.SameCycle 0 (s2 v):=fun hc => hx0_n0 v hc.symm;let x1 : Perm (Fin (d+2)):=swap (s2 u) 0 * x0
 have hx1_n1 : ¬ x1.SameCycle (s2 v) 1:=by
   intro hsc;have h:=(_T x0 hnuv hn0v (y:=1)).mp hsc;exact hx0_n1 v h
 have hfx1 : fullCycleType x1+{r}=(r::ₘr::ₘ{1})+{r+1}:=by
   have h:=_a7 x0 (hx0_n0 u)
   have hct0 : fullCycleType x0=fullCycleType x+{1}+{1}:=by
     simp only [x0,_C]
   rw [hct0,hfx,hx0_oL,hx0_oL0,_e hxu_fq,hfq] at h;have hpair : ({r,1} : Multiset ℕ)={r}+{1}:=rfl;rw [hpair] at h
   have h2 : fullCycleType x1+{r}+{1}=((r::ₘr::ₘ{1})+{r+1})+{1}:=by
     simpa [x1,Multiset.replicate_zero,← singleton_add,add_assoc,add_comm,add_left_comm] using h
   exact add_right_cancel h2
 have hfx' : fullCycleType x'=(r+1)::ₘ(r+1)::ₘMultiset.replicate 0 1:=by
   have hfx1_eq : fullCycleType x1=(r+1)::ₘr::ₘ{1}:=by
     have h1 : fullCycleType x1+{r}=((r+1)::ₘr::ₘ{1})+{r}:=by
       rw [hfx1];simp only [← singleton_add];abel
     exact add_right_cancel h1
   have h:=_a7 x1 hx1_n1
   have hoLv : oL x1 (s2 v)=r:=by
     rw [_aa x0 hnuv hn0v,hx0_oL,_e hxv_fp,hfp]
   have hoL1 : oL x1 1=1:=by
     rw [_aa x0 (hx0_n1 u) hx0_n01,hx0_oL1]
   rw [hoLv,hoL1,hfx1_eq] at h;have hpair : ({r,1} : Multiset ℕ)={r}+{1}:=rfl;rw [hpair] at h
   have h2 : fullCycleType (swap (s2 v) 1 * x1)+({r}+{1}) =
       ((r+1)::ₘ(r+1)::ₘMultiset.replicate 0 1)+({r}+{1}):=by
     rw [h];simp only [Multiset.replicate_zero,← singleton_add,add_zero];abel
   have h3:=add_right_cancel h2;have hx'_eq0 : x'=swap (s2 v) 1 * x1:=mul_assoc _ _ _;rw [hx'_eq0];exact h3
 have hny01 : ¬ y0.SameCycle 0 1:=fun h => by
   rw [h1_eq] at h;exact _b (_g y) 0 h.symm
 have hy0_oL1 : oL y0 1=1:=by rw [h1_eq];simp only [y0,_n,_v]
 have hfy' : fullCycleType y'=((List.replicate (r+1) 2 ++ [] ++ [] : List ℕ) : Multiset ℕ):=by
   have h:=_J y0 hny01
   have hct0 : fullCycleType y0=fullCycleType y+{1}+{1}:=by simp only [y0,_C]
   rw [hct0,hfy,_v,hy0_oL1] at h;have hpair : ({1,1} : Multiset ℕ)={1}+{1}:=rfl;rw [hpair] at h
   have h2 : fullCycleType y'+({1}+{1})=(2::ₘ((List.replicate r 2 : List ℕ) : Multiset ℕ))+({1}+{1}):=by
     simpa [y',append_nil,← singleton_add,add_assoc,add_comm,add_left_comm] using h
   have h3:=add_right_cancel h2;simpa [List.replicate_succ,append_nil] using h3
 have hfz' : fullCycleType z'=Multiset.replicate ((d+2) / 2) 2:=by
   let z1 : Perm (Fin (d+2)):=t * z0 * t
   have hct_z1 : fullCycleType z1=fullCycleType z0:=by
     have : z1=t * z0 * t⁻¹ := by simp [z1,t]
     rw [this,_aF]
   have hz1_1 : z1 1=1:=by
     simp only [z1,t,Perm.mul_apply]
     rw [swap_apply_of_ne_of_ne h10 (hs2_ne1 u).symm,hz0_1,
       swap_apply_of_ne_of_ne h10 (hs2_ne1 u).symm]
   have hz1_su : z1 (s2 u)=s2 u:=by
     simp only [z1,t,Perm.mul_apply,swap_apply_right,hz0_0,swap_apply_left]
   have hnz1 : ¬ z1.SameCycle 1 (s2 u):=by
     rintro ⟨k,hk⟩
     have hfix : (z1 ^ k) 1=1:=by
       have : ∀ n : ℕ,(z1 ^ n) 1=1:=fun n => by
         induction n with | zero => rfl | succ n ih => rw [pow_succ',Perm.mul_apply,ih,hz1_1]
       have hinv1 : z1⁻¹ 1=1:=by rw [inv_eq_iff_eq];exact hz1_1.symm
       have hneg : ∀ n : ℕ,(z1⁻¹ ^ n) 1=1:=fun n => by
         induction n with | zero => rfl | succ n ih => rw [pow_succ',Perm.mul_apply,ih,hinv1]
       cases k with
       | ofNat n => simpa using this n
       | negSucc n => simpa [zpow_negSucc,inv_pow] using hneg (n+1)
     exact hs2_ne1 u (hfix ▸ hk).symm
   have h:=_J z1 hnz1
   rw [hct_z1,show fullCycleType z0=fullCycleType z+{1}+{1} from by simp only [z0,_C],
     hfz,(_S z1 1).mpr hz1_1,(_S z1 (s2 u)).mpr hz1_su] at h
   have hpair : ({1,1} : Multiset ℕ)={1}+{1}:=rfl;rw [hpair] at h
   have h2 : fullCycleType z'+({1}+{1}) =
       (2::ₘMultiset.replicate (d / 2) 2)+({1}+{1}):=by
     simpa [z',← singleton_add,add_assoc,add_comm,add_left_comm] using h
   have h3:=add_right_cancel h2
   have hdiv : (d+2) / 2=d / 2+1:=by omega
   rw [hdiv,Multiset.replicate_succ];exact h3

 have hy'_sc_s : ∀ i j : Fin d,y'.SameCycle (s2 i) (s2 j)↔y.SameCycle i j:=by
   intro i j;have hni0 : ¬ y0.SameCycle 0 (s2 i):=fun h => _b (_g y) i.succ h.symm
   have hni1 : ¬ y0.SameCycle 1 (s2 i):=fun h => by
     rw [h1_eq] at h;exact _b y i ((_h (_g y) 0 i.succ).mp h).symm
   rw [_ar y0 hni0 hni1];simp only [y0,s2,_h]
 have hy'_n0_s : ∀ i : Fin d,¬ y'.SameCycle 0 (s2 i):=by
   intro i hsc;rcases (_z y0 hny01 (s2 i)).mp hsc with h0 | h1
   · exact _b (_g y) i.succ h0.symm
   · rw [h1_eq] at h1;exact _b y i ((_h (_g y) 0 i.succ).mp h1).symm
 have hy'_oL_0 : oL y' 0=2:=by
   rw [_B y0 hny01,_v,hy0_oL1]
 have hy'_oL_s : ∀ i : Fin d,oL y' (s2 i)=oL y i:=by
   intro i;have hni0 : ¬ y0.SameCycle 0 (s2 i):=fun h => _b (_g y) i.succ h.symm
   have hni1 : ¬ y0.SameCycle 1 (s2 i):=fun h => by
     rw [h1_eq] at h;exact _b y i ((_h (_g y) 0 i.succ).mp h).symm
   rw [_a1 y0 hni0 hni1];simp only [y0,s2,_n]
 have hx1_ni1 : ∀ i : Fin d,¬ x1.SameCycle 1 (s2 i):=by
   intro i hc;exact hx0_n1 i ((_T x0 (hx0_n1 u) hx0_n01 (y:=s2 i)).mp hc).symm
 have hx'_eq : x'=swap (s2 v) 1 * x1:=mul_assoc _ _ _
 have hx'_sc_s : ∀ i j : Fin d,x'.SameCycle (s2 i) (s2 j)↔x.SameCycle i j:=by
   intro i j
   have h1 : x1.SameCycle (s2 i) (s2 j)↔x.SameCycle i j:=by
     simp only [x1,x0,s2,_j,_h]
   have h2 : x'.SameCycle (s2 i) (s2 j)↔x1.SameCycle (s2 i) (s2 j):=by
     rw [hx'_eq]
     by_cases hsc : x1.SameCycle (s2 v) (s2 i)
     · rw [show (swap (s2 v) 1 * x1).SameCycle (s2 i) (s2 j) ↔
           (swap (s2 v) 1 * x1).SameCycle (s2 v) (s2 j) from
         ⟨fun h => ((_u x1 hx1_n1 (s2 i)).mpr (Or.inl hsc)).trans h,
          fun h => ((_u x1 hx1_n1 (s2 i)).mpr (Or.inl hsc)).symm.trans h⟩,
         _u x1 hx1_n1 (s2 j)]
       constructor
       · rintro (hj | hj)
         · exact hsc.symm.trans hj
         · exact absurd hj (hx1_ni1 j)
       · intro hij;exact Or.inl (hsc.trans hij)
     · exact _T x1 hsc (hx1_ni1 i) (y:=s2 j)
   exact h2.trans h1
 have hx'_fp : oL x' (s2 fp)=r+1:=by
   have hsc : x'.SameCycle (s2 v) (s2 fp):=(hx'_sc_s v fp).mpr hxv_fp;rw [← _e hsc,hx'_eq,_av x1 hx1_n1]
   have hoLv : oL x1 (s2 v)=r:=by
     rw [_aa x0 hnuv hn0v,hx0_oL,_e hxv_fp,hfp]
   have hoL1 : oL x1 1=1:=by
     rw [_aa x0 (hx0_n1 u) hx0_n01,hx0_oL1]
   omega
 have hx'_fq : oL x' (s2 fq)=r+1:=by
   have hsc1 : x1.SameCycle (s2 u) (s2 fq):=by
     simp only [x1,x0,s2,_j,_h];exact hxu_fq
   have hne_vq : ¬ x1.SameCycle (s2 v) (s2 fq):=by
     intro hc
     have : x.SameCycle v fq:=by
       simpa [x1,x0,s2,_j,_h] using hc
     exact hne (hxv_fp.symm.trans this)
   rw [hx'_eq,_aa x1 hne_vq (hx1_ni1 fq),← _e hsc1,
     _av x0 (hx0_n0 u),hx0_oL,hx0_oL0,_e hxu_fq,hfq]
 have hx'_1_fp : x'.SameCycle 1 (s2 fp):=by
   have h1 : x'.SameCycle (s2 v) 1:=(_u x1 hx1_n1 1).mpr (Or.inr (SameCycle.refl _ 1));exact h1.symm.trans ((hx'_sc_s v fp).mpr hxv_fp)
 have hx'_0_fq : x'.SameCycle 0 (s2 fq):=by
   have h0u : x1.SameCycle (s2 u) 0:=(_u x0 (hx0_n0 u) 0).mpr (Or.inr (SameCycle.refl _ 0))
   have h0q : x1.SameCycle 0 (s2 fq):=h0u.symm.trans (by
     simp only [x1,x0,s2,_j,_h];exact hxu_fq)
   have hne_v0 : ¬ x1.SameCycle (s2 v) 0:=fun hc => by
     have : x1.SameCycle (s2 v) (s2 u):=hc.trans h0u.symm
     have : x.SameCycle v u:=by simpa [x1,x0,s2,_j,_h] using this
     exact hne (hxv_fp.symm.trans (this.trans hxu_fq))
   have hne_10 : ¬ x1.SameCycle 1 0:=fun hc =>
     hx1_ni1 u (hc.trans h0u.symm)
   exact (_T x1 hne_v0 hne_10 (y:=s2 fq)).mpr h0q
 refine ⟨x',y',z',s2 fp,s2 fq,0 :: uC.map s2,[],[],
   hmul,htr',hfx',hfy',hfz',by omega,hx'_fp,hx'_fq,
   fun hc => hne ((hx'_sc_s fp fq).mp hc),?_,rfl,rfl,?_,?_,by simp,by simp⟩
 · simp only [List.map_cons,List.map_map,hy'_oL_0,List.replicate_succ]
   congr 1
   simpa [Function.comp_def,hy'_oL_s] using hmC
 · simp only [append_nil,pairwise_cons,List.mem_map,forall_exists_index,and_imp,
     forall_apply_eq_imp_iff₂]
   refine ⟨fun i _ => hy'_n0_s i,?_⟩;rw [List.pairwise_map];simp only [append_nil] at hpw;exact hpw.imp (fun {a b} hab hsc => hab ((hy'_sc_s a b).mp hsc))
 · intro w hw;rcases List.mem_cons.mp hw with rfl | hw'
   · refine ⟨⟨0,SameCycle.refl _ 0,by simpa [y',hy0_1] using hx'_1_fp⟩,
             ⟨1,⟨1,by simp only [zpow_one,y',Perm.mul_apply,swap_apply_left,hy0_1]⟩,
              by simpa [y',hy0_0] using hx'_0_fq⟩⟩
   · rcases List.mem_map.mp hw' with ⟨i,hi,rfl⟩;rcases (hiC i hi).1 with ⟨a,hya,hxa⟩;rcases (hiC i hi).2 with ⟨b,hyb,hxb⟩
     have hy'_s : ∀ k : Fin d,y' (s2 k)=s2 (y k):=fun k => by
       simp only [y',Perm.mul_apply,swap_apply_of_ne_of_ne (hs2_ne0 k) (hs2_ne1 k),hy0_s]
     exact ⟨⟨s2 a,(hy'_sc_s i a).mpr hya,by rw [hy'_s];exact (hx'_sc_s (y a) fp).mpr hxa⟩,
            ⟨s2 b,(hy'_sc_s i b).mpr hyb,by rw [hy'_s];exact (hx'_sc_s (y b) fq).mpr hxb⟩⟩

private lemma _f.subdiv_cycle {r : ℕ} (hr : 1≤ r)
   (h : _f (2 * r) r r 0 (List.replicate r 2) [] []) :
   _f (2 * (r+1)) (r+1) (r+1) 0 (List.replicate (r+1) 2) [] [] :=
 _f.subdiv_cycle_core hr rfl h

private lemma _c0 (r : ℕ) (hr : 1≤ r) :
   _f (2 * r) r r 0 (List.replicate r 2) [] []:=by
 induction r with
 | zero => omega
 | succ r ih =>
   cases r with
   | zero => exact _f.base_one
   | succ r' => exact _f.subdiv_cycle (by omega) (ih (by omega))

private lemma _bh {d p q s : ℕ} {x y z : Perm (Fin d)} {fp fq a : Fin d}
   (hxyz : x * y * z=1) (htr : Transitive x y z)
   (hfx : fullCycleType x=p::ₘq::ₘMultiset.replicate s 1)
   (hfz : fullCycleType z=Multiset.replicate (d / 2) 2)
   (hfp : oL x fp=p) (hfq : oL x fq=q) (hne : ¬ x.SameCycle fp fq)
   (hxa : x.SameCycle (y a) fp) :
   ∃ (x2 y2 z2 : Perm (Fin (d+2))),
     x2 * y2 * z2=1∧Transitive x2 y2 z2 ∧
     fullCycleType x2=(p+1)::ₘq::ₘMultiset.replicate (s+1) 1 ∧
     fullCycleType y2+{oL y a}=fullCycleType y+{oL y a+2} ∧
     fullCycleType z2=Multiset.replicate ((d+2) / 2) 2 ∧
     oL x2 fp.succ.succ=p+1∧oL x2 fq.succ.succ=q ∧
     ¬ x2.SameCycle fp.succ.succ fq.succ.succ ∧
     (∀ e : Fin d,oL y2 e.succ.succ=if y.SameCycle a e then oL y e+2 else oL y e) ∧
     (∀ e1 e2 : Fin d,y2.SameCycle e1.succ.succ e2.succ.succ↔y.SameCycle e1 e2) ∧
     (∀ e : Fin d,x.SameCycle (y e) fp→ x2.SameCycle (y2 e.succ.succ) fp.succ.succ) ∧
     (∀ e : Fin d,x.SameCycle (y e) fq→ x2.SameCycle (y2 e.succ.succ) fq.succ.succ):=by
 rcases _aL hxyz htr a with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,hy1_0,hz1_0,hy1_a0,
   hy1_other,hy1_same,_⟩
 let x1:=_g x * swap (y a).succ (0 : Fin (d+1));let y1:=_g y * swap a.succ (0 : Fin (d+1));let z1:=_g z
 have hx1_sc : ∀ i j : Fin d,x1.SameCycle i.succ j.succ↔x.SameCycle i j :=
   fun i j => _d x (y a) i j
 have hx1_0_fp : x1.SameCycle 0 fp.succ:=by
   have h1 : x1.SameCycle (y a).succ 0 :=
     (_z (_g x) (_b x (y a)) 0).mpr (Or.inr (SameCycle.refl _ 0))
   exact h1.symm.trans ((hx1_sc (y a) fp).mpr hxa)
 have hx1_fp : oL x1 fp.succ=p+1:=by
   have hsc : x1.SameCycle (y a).succ fp.succ:=(hx1_sc (y a) fp).mpr hxa
   rw [← _e hsc,_B (_g x) (_b x (y a)),
     _n,_v,_e hxa,hfp]
 have hx1_fq : oL x1 fq.succ=q:=by
   have hnq : ¬ (_g x).SameCycle (y a).succ fq.succ:=fun hc =>
     hne (hxa.symm.trans ((_h x (y a) fq).mp hc))
   rw [_a1 (_g x) hnq (fun hc => _b x fq hc.symm),
     _n,hfq]
 have hfx1' : fullCycleType x1=(p+1)::ₘq::ₘMultiset.replicate s 1:=by
   have h1:=hfx1;rw [_e hxa,hfp,hfx] at h1
   have h2 : fullCycleType x1+{p}=((p+1)::ₘq::ₘMultiset.replicate s 1)+{p}:=by
     rw [h1];simp only [← singleton_add];abel
   exact add_right_cancel h2

 rcases _aK hxyz1 htr1 (0 : Fin (d+1)) with ⟨hxyz2,htr2,hfx2,hfy2,hfz2,
   hy2_nsc,hy2_sc,_,_⟩
 let t2 : Perm (Fin (d+2)):=swap (0 : Fin (d+1)).succ (0 : Fin (d+2));let x2:=t2 * _g x1 * t2;let y2:=t2 * _g y1;let z2:=_g z1 * t2
 have ht2_s : ∀ i : Fin d,t2 i.succ.succ=i.succ.succ:=fun i =>
   swap_apply_of_ne_of_ne (fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h)) (Fin.succ_ne_zero _)
 have hx2_conj : ∀ u v : Fin (d+2),x2.SameCycle (t2 u) (t2 v)↔(_g x1).SameCycle u v:=by
   intro u v
   have : x2=t2 * _g x1 * t2⁻¹ := by simp [x2,t2]
   rw [this];constructor
   · rintro ⟨k,hk⟩;refine ⟨k,?_⟩
     rw [conj_zpow] at hk;have:=congrArg (fun w => t2⁻¹ w) hk;simpa [Perm.mul_apply] using this
   · rintro ⟨k,hk⟩;refine ⟨k,?_⟩
     rw [conj_zpow];simp [Perm.mul_apply,hk]
 have hx2_sc_s : ∀ i j : Fin d,x2.SameCycle i.succ.succ j.succ.succ↔x.SameCycle i j:=by
   intro i j;rw [← ht2_s i,← ht2_s j,hx2_conj,_h,hx1_sc]
 have hx2_oL_s : ∀ i : Fin d,oL x2 i.succ.succ=oL x1 i.succ:=by
   intro i
   have hcard : (_A x2 i.succ.succ).card=(_A (_g x1) i.succ.succ).card:=by
     refine card_bij (fun w _ => t2 w) (fun w hw => ?_) (fun _ _ _ _ h => t2.injective h)
       (fun w hw => ⟨t2 w,?_,by simp [t2]⟩)
     · rw [_k] at hw ⊢;rw [← ht2_s i] at hw;exact (hx2_conj _ _).mp (by simpa [t2] using hw)
     · rw [_k] at hw ⊢;rw [← ht2_s i];exact (hx2_conj _ _).mpr hw
   change (_A x2 i.succ.succ).card=oL x1 i.succ;rw [hcard];exact _n x1 i.succ
 have hfx2' : fullCycleType x2=(p+1)::ₘq::ₘMultiset.replicate (s+1) 1:=by
   rw [hfx2,hfx1',Multiset.replicate_succ];simp only [← singleton_add];abel
 have hfy2' : fullCycleType y2+{oL y a}=fullCycleType y+{oL y a+2}:=by
   have h2:=hfy2;rw [hy1_0] at h2
   have h3 : (fullCycleType y2+{oL y a})+{oL y a+1} =
       (fullCycleType y+{oL y a+2})+{oL y a+1}:=by
     calc (fullCycleType y2+{oL y a})+{oL y a+1}
         = (fullCycleType y2+{oL y a+1})+{oL y a}:=by abel
       _=(fullCycleType y1+{oL y a+2})+{oL y a}:=by rw [h2]
       _=(fullCycleType y1+{oL y a})+{oL y a+2}:=by abel
       _=(fullCycleType y+{oL y a+1})+{oL y a+2}:=by rw [hfy1]
       _=(fullCycleType y+{oL y a+2})+{oL y a+1}:=by abel
   exact add_right_cancel h3
 have hfz2' : fullCycleType z2=Multiset.replicate ((d+2) / 2) 2:=by
   have h2:=hfz2;rw [hz1_0,hfz1,hfz] at h2
   have h3 : fullCycleType z2+{1}=(2::ₘMultiset.replicate (d / 2) 2)+{1}:=by
     rw [h2];simp only [← singleton_add];abel
   have h4:=add_right_cancel h3
   have hdiv : (d+2) / 2=d / 2+1:=by omega
   rw [hdiv,Multiset.replicate_succ];exact h4
 refine ⟨x2,y2,z2,hxyz2,htr2,hfx2',hfy2',hfz2',
   by rw [hx2_oL_s,hx1_fp],by rw [hx2_oL_s,hx1_fq],
   fun hc => hne ((hx2_sc_s fp fq).mp hc),?_,?_,?_,?_⟩
 · intro e
   by_cases hsc : y.SameCycle a e
   · simp only [hsc,↓reduceIte];have h1 : oL y1 e.succ=oL y e+1:=(hy1_same e hsc).1;have hsc1 : y1.SameCycle 0 e.succ:=hy1_a0.symm.trans (hy1_same e hsc).2;have h2 : oL y2 e.succ.succ=oL y1 e.succ+1:=(hy2_sc e.succ hsc1).1;omega
   · simp only [hsc,↓reduceIte];have h1 : oL y1 e.succ=oL y e:=(hy1_other e hsc).1;have hnsc1 : ¬ y1.SameCycle 0 e.succ:=fun hc => (hy1_other e hsc).2 (hy1_a0.trans hc);have h2 : oL y2 e.succ.succ=oL y1 e.succ:=(hy2_nsc e.succ hnsc1).1;omega
 · intro e1 e2;simp only [y2,t2,_j,y1,_d]
 · intro e hxe
   by_cases hea : e=a
   · subst hea
     have hy2e : y2 e.succ.succ=0:=by
       simp only [y2,t2,y1,Perm.mul_apply,swap_apply_left,_p,_l]
     rw [hy2e,← show t2 (0 : Fin (d+1)).succ=0 from swap_apply_left _ _,← ht2_s fp,
       hx2_conj,_h]
     exact hx1_0_fp
   · have hy1e : y1 e.succ=(y e).succ:=by
       simp [y1,_l,swap_apply_of_ne_of_ne (fun h => hea (Fin.succ_injective _ h)) (Fin.succ_ne_zero e)]
     have hy2e : y2 e.succ.succ=(y e).succ.succ:=by
       simp [y2,_l,hy1e,ht2_s]
     rw [hy2e];exact (hx2_sc_s (y e) fp).mpr hxe
 · intro e hxe;have hea : e≠ a:=fun h => hne (hxa.symm.trans (h ▸ hxe))
   have hy1e : y1 e.succ=(y e).succ:=by
     simp [y1,_l,swap_apply_of_ne_of_ne (fun h => hea (Fin.succ_injective _ h)) (Fin.succ_ne_zero e)]
   have hy2e : y2 e.succ.succ=(y e).succ.succ:=by
     simp [y2,_l,hy1e,ht2_s]
   rw [hy2e];exact (hx2_sc_s (y e) fq).mpr hxe

private lemma _aZ {d p q s : ℕ} {x y z : Perm (Fin d)} {fp fq a : Fin d}
   (hxyz : x * y * z=1) (htr : Transitive x y z)
   (hfx : fullCycleType x=p::ₘq::ₘMultiset.replicate s 1)
   (hfz : fullCycleType z=Multiset.replicate (d / 2) 2)
   (hfp : oL x fp=p) (hfq : oL x fq=q) (hne : ¬ x.SameCycle fp fq)
   (hxa : x.SameCycle (y a) fp) :
   ∃ (x2 y2 z2 : Perm (Fin (d+2))),
     x2 * y2 * z2=1∧Transitive x2 y2 z2 ∧
     fullCycleType x2=(p+2)::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y2+{oL y a}=fullCycleType y+{oL y a+1}+{1} ∧
     fullCycleType z2=Multiset.replicate ((d+2) / 2) 2 ∧
     oL x2 fp.succ.succ=p+2∧oL x2 fq.succ.succ=q ∧
     ¬ x2.SameCycle fp.succ.succ fq.succ.succ ∧
     oL y2 0=1∧x2.SameCycle (y2 0) fp.succ.succ ∧
     (∀ e : Fin d,¬ y2.SameCycle 0 e.succ.succ) ∧
     (∀ e : Fin d,oL y2 e.succ.succ=if y.SameCycle a e then oL y e+1 else oL y e) ∧
     (∀ e1 e2 : Fin d,y2.SameCycle e1.succ.succ e2.succ.succ↔y.SameCycle e1 e2) ∧
     (∀ e : Fin d,x.SameCycle (y e) fp→ x2.SameCycle (y2 e.succ.succ) fp.succ.succ) ∧
     (∀ e : Fin d,x.SameCycle (y e) fq→ x2.SameCycle (y2 e.succ.succ) fq.succ.succ):=by
 rcases _aL hxyz htr a with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,_,hz1_0,_,
   hy1_other,hy1_same,_⟩
 let x1:=_g x * swap (y a).succ (0 : Fin (d+1));let y1:=_g y * swap a.succ (0 : Fin (d+1));let z1:=_g z
 have hx1_sc : ∀ i j : Fin d,x1.SameCycle i.succ j.succ↔x.SameCycle i j :=
   fun i j => _d x (y a) i j
 have hx1_0_fp : x1.SameCycle 0 fp.succ:=by
   have h1 : x1.SameCycle (y a).succ 0 :=
     (_z (_g x) (_b x (y a)) 0).mpr (Or.inr (SameCycle.refl _ 0))
   exact h1.symm.trans ((hx1_sc (y a) fp).mpr hxa)
 have hx1_fp : oL x1 fp.succ=p+1:=by
   have hsc : x1.SameCycle (y a).succ fp.succ:=(hx1_sc (y a) fp).mpr hxa
   rw [← _e hsc,_B (_g x) (_b x (y a)),
     _n,_v,_e hxa,hfp]
 have hx1_fq : oL x1 fq.succ=q:=by
   have hnq : ¬ (_g x).SameCycle (y a).succ fq.succ:=fun hc =>
     hne (hxa.symm.trans ((_h x (y a) fq).mp hc))
   rw [_a1 (_g x) hnq (fun hc => _b x fq hc.symm),
     _n,hfq]
 have hfx1' : fullCycleType x1=(p+1)::ₘq::ₘMultiset.replicate s 1:=by
   have h1:=hfx1;rw [_e hxa,hfp,hfx] at h1
   have h2 : fullCycleType x1+{p}=((p+1)::ₘq::ₘMultiset.replicate s 1)+{p}:=by
     rw [h1];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hy1_0_val : y1 0=(y a).succ:=by simp [y1,_l]
 have hx1_y10 : x1.SameCycle (y1 0) fp.succ:=by rw [hy1_0_val];exact (hx1_sc (y a) fp).mpr hxa

 rcases _bC hxyz1 htr1 (0 : Fin (d+1)) with ⟨hxyz2,htr2,hfx2,hfy2,hfz2,hy2_0,_,_,_,_,hy2_pres⟩;let x2:=_g x1 * swap (y1 0).succ (0 : Fin (d+2));let y2:=_g y1;let z2:=swap (0 : Fin (d+1)).succ (0 : Fin (d+2)) * _g z1
 have hx2_sc : ∀ i j : Fin (d+1),x2.SameCycle i.succ j.succ↔x1.SameCycle i j :=
   fun i j => _d x1 (y1 0) i j
 have hx2_0_fp : x2.SameCycle 0 fp.succ.succ:=by
   have h1 : x2.SameCycle (y1 0).succ 0 :=
     (_z (_g x1) (_b x1 (y1 0)) 0).mpr (Or.inr (SameCycle.refl _ 0))
   exact h1.symm.trans ((hx2_sc (y1 0) fp.succ).mpr hx1_y10)
 have hx2_fp : oL x2 fp.succ.succ=p+2:=by
   have hsc : x2.SameCycle (y1 0).succ fp.succ.succ:=(hx2_sc (y1 0) fp.succ).mpr hx1_y10
   rw [← _e hsc,_B (_g x1) (_b x1 (y1 0)),
     _n,_v,_e hx1_y10,hx1_fp]
 have hx2_fq : oL x2 fq.succ.succ=q:=by
   have hnq : ¬ (_g x1).SameCycle (y1 0).succ fq.succ.succ:=fun hc =>
     hne ((hx1_sc fp fq).mp (hx1_y10.symm.trans ((_h x1 (y1 0) fq.succ).mp hc)))
   rw [_a1 (_g x1) hnq (fun hc => _b x1 fq.succ hc.symm),
     _n,hx1_fq]
 have hfx2' : fullCycleType x2=(p+2)::ₘq::ₘMultiset.replicate s 1:=by
   have h1:=hfx2;rw [_e hx1_y10,hx1_fp,hfx1'] at h1
   have h2 : fullCycleType x2+{p+1}=((p+2)::ₘq::ₘMultiset.replicate s 1)+{p+1}:=by
     rw [h1];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfy2' : fullCycleType y2+{oL y a}=fullCycleType y+{oL y a+1}+{1}:=by
   rw [hfy2,add_right_comm,hfy1]
 have hfz2' : fullCycleType z2=Multiset.replicate ((d+2) / 2) 2:=by
   have h1:=hfz2;rw [hz1_0,hfz1,hfz] at h1
   have h2 : fullCycleType z2+{1}=(2::ₘMultiset.replicate (d / 2) 2)+{1}:=by
     rw [h1];simp only [← singleton_add];abel
   have h3:=add_right_cancel h2
   have hdiv : (d+2) / 2=d / 2+1:=by omega
   rw [hdiv,Multiset.replicate_succ];exact h3
 refine ⟨x2,y2,z2,hxyz2,htr2,hfx2',hfy2',hfz2',hx2_fp,hx2_fq,
   fun hc => hne ((hx1_sc fp fq).mp ((hx2_sc fp.succ fq.succ).mp hc)),
   hy2_0,by simpa [y2,_p] using hx2_0_fp,
   fun e hc => _b y1 e.succ hc.symm,?_,?_,?_,?_⟩
 · intro e;rw [(hy2_pres e.succ).1]
   by_cases hsc : y.SameCycle a e
   · simp only [hsc,↓reduceIte];exact (hy1_same e hsc).1
   · simp only [hsc,↓reduceIte];exact (hy1_other e hsc).1
 · intro e1 e2;rw [(hy2_pres e1.succ).2 e2.succ];exact _d y a e1 e2
 · intro e hxe
   by_cases hea : e=a
   · subst hea
     have hy2e : y2 e.succ.succ=(0 : Fin (d+1)).succ:=by
       simp only [y2,y1,Perm.mul_apply,_l,swap_apply_left,_p]
     rw [hy2e];exact (hx2_sc 0 fp.succ).mpr hx1_0_fp
   · have hy1e : y1 e.succ=(y e).succ:=by
       simp [y1,_l,swap_apply_of_ne_of_ne (fun h => hea (Fin.succ_injective _ h)) (Fin.succ_ne_zero e)]
     have hy2e : y2 e.succ.succ=(y e).succ.succ:=by simp [y2,_l,hy1e]
     rw [hy2e];exact (hx2_sc (y e).succ fp.succ).mpr ((hx1_sc (y e) fp).mpr hxe)
 · intro e hxe;have hea : e≠ a:=fun h => hne (hxa.symm.trans (h ▸ hxe))
   have hy1e : y1 e.succ=(y e).succ:=by
     simp [y1,_l,swap_apply_of_ne_of_ne (fun h => hea (Fin.succ_injective _ h)) (Fin.succ_ne_zero e)]
   have hy2e : y2 e.succ.succ=(y e).succ.succ:=by simp [y2,_l,hy1e]
   rw [hy2e];exact (hx2_sc (y e).succ fq.succ).mpr ((hx1_sc (y e) fq).mpr hxe)

private lemma _f.add_loop_C {d p q s w : ℕ} {bC bP bQ : List ℕ}
   (h : _f d p q s (w :: bC) bP bQ) :
   _f (d+2) (p+1) q (s+1) ((w+2) :: bC) bP bQ:=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,hxyz,htr,hfx,hfy,hfz,hd2,
   hfp,hfq,hne,hmC,hmP,hmQ,hpw,hiC,hiP,hiQ⟩
 rcases uC with _ | ⟨u0,uC'⟩
 · simp at hmC
 simp only [List.map_cons,List.cons.injEq] at hmC;rcases hmC with ⟨hw0,hmC'⟩
 rcases (hiC u0 (by simp)).1 with ⟨a,hya,hxa⟩
 have hoLa : oL y a=w:=by rw [← _e hya];exact hw0
 rcases _bh hxyz htr hfx hfz hfp hfq hne hxa with
   ⟨x2,y2,z2,hxyz2,htr2,hfx2,hfy2,hfz2,hfp2,hfq2,hne2,hy2_oL,hy2_sc,hi2p,hi2q⟩
 let s2 : Fin d→ Fin (d+2):=fun i => i.succ.succ
 have hpw_u0 : ∀ e ∈ uC' ++ uP ++ uQ,¬ y.SameCycle a e:=by
   simp only [cons_append,pairwise_cons] at hpw;intro e he hc;exact hpw.1 e he (hya.trans hc)
 have hfy2' : fullCycleType y2=((((w+2) :: bC) ++ bP ++ bQ : List ℕ) : Multiset ℕ):=by
   rw [hoLa,hfy] at hfy2
   have h2 : fullCycleType y2+{w}=((((w+2) :: bC) ++ bP ++ bQ : List ℕ) : Multiset ℕ)+{w}:=by
     rw [hfy2];simp only [cons_append,_o,← singleton_add];abel
   exact add_right_cancel h2
 have hmap_other : ∀ {u : List (Fin d)} {b : List ℕ},
     (∀ e ∈ u,¬ y.SameCycle a e)→ u.map (oL y)=b→ (u.map s2).map (oL y2)=b:=by
   intro u b hno hm;rw [List.map_map,← hm];refine List.map_congr_left fun e he => ?_;simp only [Function.comp_def,s2,hy2_oL e,hno e he,↓reduceIte]
 refine ⟨x2,y2,z2,fp.succ.succ,fq.succ.succ,(u0 :: uC').map s2,uP.map s2,uQ.map s2,
   hxyz2,htr2,hfx2,hfy2',hfz2,by omega,hfp2,hfq2,hne2,?_,?_,?_,?_,?_,?_,?_⟩
 · simp only [List.map_cons,s2,hy2_oL u0,hya.symm,↓reduceIte,hw0,List.cons.injEq,true_and]
   exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmC'
 · exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmP
 · exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmQ
 · rw [← map_append,← map_append,List.pairwise_map];exact hpw.imp (fun {e1 e2} hno hsc => hno ((hy2_sc e1 e2).mp hsc))
 · intro u hu;rcases List.mem_map.mp hu with ⟨i,hi,rfl⟩;rcases (hiC i hi).1 with ⟨e1,hye1,hxe1⟩;rcases (hiC i hi).2 with ⟨e2,hye2,hxe2⟩
   exact ⟨⟨s2 e1,(hy2_sc i e1).mpr hye1,hi2p e1 hxe1⟩,
          ⟨s2 e2,(hy2_sc i e2).mpr hye2,hi2q e2 hxe2⟩⟩
 · intro u hu;rcases List.mem_map.mp hu with ⟨i,hi,rfl⟩;rcases hiP i hi with ⟨e1,hye1,hxe1⟩;exact ⟨s2 e1,(hy2_sc i e1).mpr hye1,hi2p e1 hxe1⟩
 · intro u hu;rcases List.mem_map.mp hu with ⟨i,hi,rfl⟩;rcases hiQ i hi with ⟨e1,hye1,hxe1⟩;exact ⟨s2 e1,(hy2_sc i e1).mpr hye1,hi2q e1 hxe1⟩

private lemma _f.add_loop_P {d p q s w : ℕ} {bC bP bQ : List ℕ}
   (h : _f d p q s bC (w :: bP) bQ) :
   _f (d+2) (p+1) q (s+1) bC ((w+2) :: bP) bQ:=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,hxyz,htr,hfx,hfy,hfz,hd2,
   hfp,hfq,hne,hmC,hmP,hmQ,hpw,hiC,hiP,hiQ⟩
 rcases uP with _ | ⟨u0,uP'⟩
 · simp at hmP
 simp only [List.map_cons,List.cons.injEq] at hmP;rcases hmP with ⟨hw0,hmP'⟩
 rcases hiP u0 (by simp) with ⟨a,hya,hxa⟩
 have hoLa : oL y a=w:=by rw [← _e hya];exact hw0
 rcases _bh hxyz htr hfx hfz hfp hfq hne hxa with
   ⟨x2,y2,z2,hxyz2,htr2,hfx2,hfy2,hfz2,hfp2,hfq2,hne2,hy2_oL,hy2_sc,hi2p,hi2q⟩
 let s2 : Fin d→ Fin (d+2):=fun i => i.succ.succ
 have hpw_rot : (u0 :: (uC ++ uP' ++ uQ)).Pairwise (fun e1 e2 => ¬ y.SameCycle e1 e2):=by
   have hperm : (uC ++ (u0 :: uP') ++ uQ).Perm (u0 :: (uC ++ uP' ++ uQ)):=by
     have h1 : (uC ++ (u0 :: uP')).Perm (u0 :: (uC ++ uP')):=perm_middle;exact h1.append_right uQ
   exact (hperm.pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw
 have hpw_u0 : ∀ e ∈ uC ++ uP' ++ uQ,¬ y.SameCycle a e:=by
   rw [pairwise_cons] at hpw_rot;intro e he hc;exact hpw_rot.1 e he (hya.trans hc)
 have hfy2' : fullCycleType y2=((bC ++ ((w+2) :: bP) ++ bQ : List ℕ) : Multiset ℕ):=by
   rw [hoLa,hfy] at hfy2
   have h2 : fullCycleType y2+{w}=((bC ++ ((w+2) :: bP) ++ bQ : List ℕ) : Multiset ℕ)+{w}:=by
     rw [hfy2];simp only [← coe_add,_o,← singleton_add];abel
   exact add_right_cancel h2
 have hmap_other : ∀ {u : List (Fin d)} {b : List ℕ},
     (∀ e ∈ u,¬ y.SameCycle a e)→ u.map (oL y)=b→ (u.map s2).map (oL y2)=b:=by
   intro u b hno hm;rw [List.map_map,← hm];refine List.map_congr_left fun e he => ?_;simp only [Function.comp_def,s2,hy2_oL e,hno e he,↓reduceIte]
 refine ⟨x2,y2,z2,fp.succ.succ,fq.succ.succ,uC.map s2,(u0 :: uP').map s2,uQ.map s2,
   hxyz2,htr2,hfx2,hfy2',hfz2,by omega,hfp2,hfq2,hne2,?_,?_,?_,?_,?_,?_,?_⟩
 · exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmC
 · simp only [List.map_cons,s2,hy2_oL u0,hya.symm,↓reduceIte,hw0,List.cons.injEq,true_and]
   exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmP'
 · exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmQ
 · rw [← map_append,← map_append,List.pairwise_map];exact hpw.imp (fun {e1 e2} hno hsc => hno ((hy2_sc e1 e2).mp hsc))
 · intro u hu;rcases List.mem_map.mp hu with ⟨i,hi,rfl⟩;rcases (hiC i hi).1 with ⟨e1,hye1,hxe1⟩;rcases (hiC i hi).2 with ⟨e2,hye2,hxe2⟩
   exact ⟨⟨s2 e1,(hy2_sc i e1).mpr hye1,hi2p e1 hxe1⟩,
          ⟨s2 e2,(hy2_sc i e2).mpr hye2,hi2q e2 hxe2⟩⟩
 · intro u hu;rcases List.mem_map.mp hu with ⟨i,hi,rfl⟩;rcases hiP i hi with ⟨e1,hye1,hxe1⟩;exact ⟨s2 e1,(hy2_sc i e1).mpr hye1,hi2p e1 hxe1⟩
 · intro u hu;rcases List.mem_map.mp hu with ⟨i,hi,rfl⟩;rcases hiQ i hi with ⟨e1,hye1,hxe1⟩;exact ⟨s2 e1,(hy2_sc i e1).mpr hye1,hi2q e1 hxe1⟩

private lemma _f.add_pendant_C {d p q s w : ℕ} {bC bP bQ : List ℕ}
   (h : _f d p q s (w :: bC) bP bQ) :
   _f (d+2) (p+2) q s ((w+1) :: bC) (1 :: bP) bQ:=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,hxyz,htr,hfx,hfy,hfz,hd2,
   hfp,hfq,hne,hmC,hmP,hmQ,hpw,hiC,hiP,hiQ⟩
 rcases uC with _ | ⟨u0,uC'⟩
 · simp at hmC
 simp only [List.map_cons,List.cons.injEq] at hmC;rcases hmC with ⟨hw0,hmC'⟩
 rcases (hiC u0 (by simp)).1 with ⟨a,hya,hxa⟩
 have hoLa : oL y a=w:=by rw [← _e hya];exact hw0
 rcases _aZ hxyz htr hfx hfz hfp hfq hne hxa with
   ⟨x2,y2,z2,hxyz2,htr2,hfx2,hfy2,hfz2,hfp2,hfq2,hne2,hy2_0,hx2_0,hy2_n0,
    hy2_oL,hy2_sc,hi2p,hi2q⟩
 let s2 : Fin d→ Fin (d+2):=fun i => i.succ.succ
 have hpw_u0 : ∀ e ∈ uC' ++ uP ++ uQ,¬ y.SameCycle a e:=by
   simp only [cons_append,pairwise_cons] at hpw;intro e he hc;exact hpw.1 e he (hya.trans hc)
 have hfy2' : fullCycleType y2=((((w+1) :: bC) ++ (1 :: bP) ++ bQ : List ℕ) : Multiset ℕ):=by
   rw [hoLa,hfy] at hfy2
   have h2 : fullCycleType y2+{w}=((((w+1) :: bC) ++ (1 :: bP) ++ bQ : List ℕ) : Multiset ℕ)+{w}:=by
     rw [hfy2];simp only [← coe_add,_o,← singleton_add];abel
   exact add_right_cancel h2
 have hmap_other : ∀ {u : List (Fin d)} {b : List ℕ},
     (∀ e ∈ u,¬ y.SameCycle a e)→ u.map (oL y)=b→ (u.map s2).map (oL y2)=b:=by
   intro u b hno hm;rw [List.map_map,← hm];refine List.map_congr_left fun e he => ?_;simp only [Function.comp_def,s2,hy2_oL e,hno e he,↓reduceIte]
 refine ⟨x2,y2,z2,fp.succ.succ,fq.succ.succ,(u0 :: uC').map s2,0 :: uP.map s2,uQ.map s2,
   hxyz2,htr2,hfx2,hfy2',hfz2,by omega,hfp2,hfq2,hne2,?_,?_,?_,?_,?_,?_,?_⟩
 · simp only [List.map_cons,s2,hy2_oL u0,hya.symm,↓reduceIte,hw0,List.cons.injEq,true_and]
   exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmC'
 · simp only [List.map_cons,hy2_0,List.cons.injEq,true_and]
   exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmP
 · exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmQ
 · have hperm : (((u0 :: uC').map s2) ++ (0 :: uP.map s2) ++ uQ.map s2).Perm
       (0 :: (((u0 :: uC') ++ uP ++ uQ).map s2)):=by
     have h1 : (((u0 :: uC').map s2) ++ (0 :: uP.map s2)).Perm (0 :: (((u0 :: uC').map s2) ++ uP.map s2)) :=
       perm_middle
     simpa [map_append] using h1.append_right (uQ.map s2)
   rw [hperm.pairwise_iff (fun {_ _} h h' => h h'.symm),pairwise_cons]
   refine ⟨by intro w hw;rcases List.mem_map.mp hw with ⟨i,_,rfl⟩;exact hy2_n0 i,?_⟩
   rw [List.pairwise_map];exact hpw.imp (fun {e1 e2} hno hsc => hno ((hy2_sc e1 e2).mp hsc))
 · intro u hu;rcases List.mem_map.mp hu with ⟨i,hi,rfl⟩;rcases (hiC i hi).1 with ⟨e1,hye1,hxe1⟩;rcases (hiC i hi).2 with ⟨e2,hye2,hxe2⟩
   exact ⟨⟨s2 e1,(hy2_sc i e1).mpr hye1,hi2p e1 hxe1⟩,
          ⟨s2 e2,(hy2_sc i e2).mpr hye2,hi2q e2 hxe2⟩⟩
 · intro u hu;rcases List.mem_cons.mp hu with rfl | hu'
   · exact ⟨0,SameCycle.refl _ 0,hx2_0⟩
   · rcases List.mem_map.mp hu' with ⟨i,hi,rfl⟩;rcases hiP i hi with ⟨e1,hye1,hxe1⟩;exact ⟨s2 e1,(hy2_sc i e1).mpr hye1,hi2p e1 hxe1⟩
 · intro u hu;rcases List.mem_map.mp hu with ⟨i,hi,rfl⟩;rcases hiQ i hi with ⟨e1,hye1,hxe1⟩;exact ⟨s2 e1,(hy2_sc i e1).mpr hye1,hi2q e1 hxe1⟩

private lemma _f.add_pendant_P {d p q s w : ℕ} {bC bP bQ : List ℕ}
   (h : _f d p q s bC (w :: bP) bQ) :
   _f (d+2) (p+2) q s bC (1 :: (w+1) :: bP) bQ:=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,hxyz,htr,hfx,hfy,hfz,hd2,
   hfp,hfq,hne,hmC,hmP,hmQ,hpw,hiC,hiP,hiQ⟩
 rcases uP with _ | ⟨u0,uP'⟩
 · simp at hmP
 simp only [List.map_cons,List.cons.injEq] at hmP;rcases hmP with ⟨hw0,hmP'⟩
 rcases hiP u0 (by simp) with ⟨a,hya,hxa⟩
 have hoLa : oL y a=w:=by rw [← _e hya];exact hw0
 rcases _aZ hxyz htr hfx hfz hfp hfq hne hxa with
   ⟨x2,y2,z2,hxyz2,htr2,hfx2,hfy2,hfz2,hfp2,hfq2,hne2,hy2_0,hx2_0,hy2_n0,
    hy2_oL,hy2_sc,hi2p,hi2q⟩
 let s2 : Fin d→ Fin (d+2):=fun i => i.succ.succ
 have hpw_rot : (u0 :: (uC ++ uP' ++ uQ)).Pairwise (fun e1 e2 => ¬ y.SameCycle e1 e2):=by
   have hperm : (uC ++ (u0 :: uP') ++ uQ).Perm (u0 :: (uC ++ uP' ++ uQ)) :=
     (perm_middle : (uC ++ (u0 :: uP')).Perm (u0 :: (uC ++ uP'))).append_right uQ
   exact (hperm.pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw
 have hpw_u0 : ∀ e ∈ uC ++ uP' ++ uQ,¬ y.SameCycle a e:=by
   rw [pairwise_cons] at hpw_rot;intro e he hc;exact hpw_rot.1 e he (hya.trans hc)
 have hfy2' : fullCycleType y2=((bC ++ (1 :: (w+1) :: bP) ++ bQ : List ℕ) : Multiset ℕ):=by
   rw [hoLa,hfy] at hfy2
   have h2 : fullCycleType y2+{w}=((bC ++ (1 :: (w+1) :: bP) ++ bQ : List ℕ) : Multiset ℕ)+{w}:=by
     rw [hfy2];simp only [← coe_add,_o,← singleton_add];abel
   exact add_right_cancel h2
 have hmap_other : ∀ {u : List (Fin d)} {b : List ℕ},
     (∀ e ∈ u,¬ y.SameCycle a e)→ u.map (oL y)=b→ (u.map s2).map (oL y2)=b:=by
   intro u b hno hm;rw [List.map_map,← hm];refine List.map_congr_left fun e he => ?_;simp only [Function.comp_def,s2,hy2_oL e,hno e he,↓reduceIte]
 refine ⟨x2,y2,z2,fp.succ.succ,fq.succ.succ,uC.map s2,0 :: (u0 :: uP').map s2,uQ.map s2,
   hxyz2,htr2,hfx2,hfy2',hfz2,by omega,hfp2,hfq2,hne2,?_,?_,?_,?_,?_,?_,?_⟩
 · exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmC
 · simp only [List.map_cons,hy2_0,s2,hy2_oL u0,hya.symm,↓reduceIte,hw0,List.cons.injEq,true_and]
   exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmP'
 · exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmQ
 · have hperm : (uC.map s2 ++ (0 :: (u0 :: uP').map s2) ++ uQ.map s2).Perm
       (0 :: ((uC ++ (u0 :: uP') ++ uQ).map s2)):=by
     have h1 : (uC.map s2 ++ (0 :: (u0 :: uP').map s2)).Perm (0 :: (uC.map s2 ++ (u0 :: uP').map s2)) :=
       perm_middle
     rw [map_append,map_append];exact h1.append_right (uQ.map s2)
   rw [hperm.pairwise_iff (fun {_ _} h h' => h h'.symm),pairwise_cons]
   refine ⟨by intro w hw;rcases List.mem_map.mp hw with ⟨i,_,rfl⟩;exact hy2_n0 i,?_⟩
   rw [List.pairwise_map];exact hpw.imp (fun {e1 e2} hno hsc => hno ((hy2_sc e1 e2).mp hsc))
 · intro u hu;rcases List.mem_map.mp hu with ⟨i,hi,rfl⟩;rcases (hiC i hi).1 with ⟨e1,hye1,hxe1⟩;rcases (hiC i hi).2 with ⟨e2,hye2,hxe2⟩
   exact ⟨⟨s2 e1,(hy2_sc i e1).mpr hye1,hi2p e1 hxe1⟩,
          ⟨s2 e2,(hy2_sc i e2).mpr hye2,hi2q e2 hxe2⟩⟩
 · intro u hu;rcases List.mem_cons.mp hu with rfl | hu'
   · exact ⟨0,SameCycle.refl _ 0,hx2_0⟩
   · rcases List.mem_map.mp hu' with ⟨i,hi,rfl⟩;rcases hiP i hi with ⟨e1,hye1,hxe1⟩;exact ⟨s2 e1,(hy2_sc i e1).mpr hye1,hi2p e1 hxe1⟩
 · intro u hu;rcases List.mem_map.mp hu with ⟨i,hi,rfl⟩;rcases hiQ i hi with ⟨e1,hye1,hxe1⟩;exact ⟨s2 e1,(hy2_sc i e1).mpr hye1,hi2q e1 hxe1⟩

private lemma _f.finish_black_leaf_P {d p q s w : ℕ} {bC bP bQ : List ℕ}
   (h : _f d p q s (w :: bC) bP bQ) :
   ∃ x y z : Perm (Fin (d+1)),
     fullCycleType x=(p+1)::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=((((w+1) :: bC) ++ bP ++ bQ : List ℕ) : Multiset ℕ) ∧
     fullCycleType z=1::ₘMultiset.replicate (d / 2) 2 ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,hxyz,htr,hfx,hfy,hfz,_,
   hfp,_,_,hmC,_,_,_,hiC,_,_⟩
 rcases uC with _ | ⟨u0,uC'⟩
 · simp at hmC
 simp only [List.map_cons,List.cons.injEq] at hmC
 rcases (hiC u0 (by simp)).1 with ⟨a,hya,hxa⟩
 have hoLa : oL y a=w:=by rw [← _e hya];exact hmC.1
 rcases _aL hxyz htr a with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,_,_,_,_,_,_⟩;refine ⟨_g x * swap (y a).succ 0,_g y * swap a.succ 0,_g z,?_,?_,?_,hxyz1,htr1⟩
 · have h1:=hfx1;rw [_e hxa,hfp,hfx] at h1
   have h2 : fullCycleType (_g x * swap (y a).succ 0)+{p} =
       ((p+1)::ₘq::ₘMultiset.replicate s 1)+{p}:=by
     rw [h1];simp only [← singleton_add];abel
   exact add_right_cancel h2
 · have h1:=hfy1;rw [hoLa,hfy] at h1
   have h2 : fullCycleType (_g y * swap a.succ 0)+{w} =
       ((((w+1) :: bC) ++ bP ++ bQ : List ℕ) : Multiset ℕ)+{w}:=by
     rw [h1];simp only [cons_append,_o,← singleton_add];abel
   exact add_right_cancel h2
 · rw [hfz1,hfz];simp only [← singleton_add];abel

private lemma _f.finish_black_leaf_inP {d p q s w : ℕ} {bC bP bQ : List ℕ}
   (h : _f d p q s bC (w :: bP) bQ) :
   ∃ x y z : Perm (Fin (d+1)),
     fullCycleType x=(p+1)::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=((bC ++ ((w+1) :: bP) ++ bQ : List ℕ) : Multiset ℕ) ∧
     fullCycleType z=1::ₘMultiset.replicate (d / 2) 2 ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,hxyz,htr,hfx,hfy,hfz,_,
   hfp,_,_,_,hmP,_,_,_,hiP,_⟩
 rcases uP with _ | ⟨u0,uP'⟩
 · simp at hmP
 simp only [List.map_cons,List.cons.injEq] at hmP
 rcases hiP u0 (by simp) with ⟨a,hya,hxa⟩
 have hoLa : oL y a=w:=by rw [← _e hya];exact hmP.1
 rcases _aL hxyz htr a with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,_,_,_,_,_,_⟩;refine ⟨_g x * swap (y a).succ 0,_g y * swap a.succ 0,_g z,?_,?_,?_,hxyz1,htr1⟩
 · have h1:=hfx1;rw [_e hxa,hfp,hfx] at h1
   have h2 : fullCycleType (_g x * swap (y a).succ 0)+{p} =
       ((p+1)::ₘq::ₘMultiset.replicate s 1)+{p}:=by
     rw [h1];simp only [← singleton_add];abel
   exact add_right_cancel h2
 · have h1:=hfy1;rw [hoLa,hfy] at h1
   have h2 : fullCycleType (_g y * swap a.succ 0)+{w} =
       ((bC ++ ((w+1) :: bP) ++ bQ : List ℕ) : Multiset ℕ)+{w}:=by
     rw [h1];simp only [← coe_add,_o,← singleton_add];abel
   exact add_right_cancel h2
 · rw [hfz1,hfz];simp only [← singleton_add];abel

private lemma _f.finish_opA_head {d p q s w : ℕ} {bC bP bQ : List ℕ}
   (delta : ℕ) (h : _f d p q s (w :: bC) bP bQ) :
   ∃ x y z : Perm (Fin (d+delta)),
     fullCycleType x=p::ₘq::ₘMultiset.replicate (s+delta) 1 ∧
     fullCycleType y=((((w+delta) :: bC) ++ bP ++ bQ : List ℕ) : Multiset ℕ) ∧
     fullCycleType z=(2+delta)::ₘMultiset.replicate (d / 2 - 1) 2 ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,_,_,uC,_,_,hxyz,htr,hfx,hfy,hfz,hd2,_,_,_,hmC,_,_,_,_,_,_⟩;rcases uC with _ | ⟨u0,uC'⟩
 · simp at hmC
 simp only [List.map_cons,List.cons.injEq] at hmC
 have hz0 : oL z u0=2:=by
   have hm:=_H z u0;rw [hfz,Multiset.mem_replicate] at hm;exact hm.2
 have hd_pos : 1≤ d / 2:=by
   have hm:=_H z u0;rw [hfz,Multiset.mem_replicate] at hm;omega
 have hfz0 : fullCycleType z=2::ₘMultiset.replicate (d / 2 - 1) 2:=by
   have hdiv : d / 2=(d / 2 - 1)+1:=by omega
   rw [hfz]
   conv_lhs => rw [hdiv]
   rw [Multiset.replicate_succ]

 suffices hstep : ∀ k : ℕ,∃ (xk yk zk : Perm (Fin (d+k))) (uk : Fin (d+k)),
     xk * yk * zk=1∧Transitive xk yk zk ∧
     fullCycleType xk=p::ₘq::ₘMultiset.replicate (s+k) 1 ∧
     fullCycleType yk=((((w+k) :: bC) ++ bP ++ bQ : List ℕ) : Multiset ℕ) ∧
     fullCycleType zk=(2+k)::ₘMultiset.replicate (d / 2 - 1) 2 ∧
     oL yk uk=w+k∧oL zk uk=2+k by
   rcases hstep delta with ⟨xk,yk,zk,_,h1,h2,h3,h4,h5,_,_⟩;exact ⟨xk,yk,zk,h3,h4,h5,h1,h2⟩
 intro k;induction k with
 | zero =>
   exact ⟨x,y,z,u0,hxyz,htr,by simpa using hfx,by simpa using hfy,by simpa using hfz0,hmC.1,hz0⟩
 | succ k ih =>
   rcases ih with ⟨xk,yk,zk,uk,hxyz_k,htr_k,hfx_k,hfy_k,hfz_k,hy_uk,hz_uk⟩;rcases _aK hxyz_k htr_k uk with ⟨h1,h2,h3,h4,h5,_,hy_sc,_,hz_sc⟩;let t:=swap uk.succ (0 : Fin (d+k+1));refine ⟨t * _g xk * t,t * _g yk,_g zk * t,uk.succ,h1,h2,?_,?_,?_,?_,?_⟩
   · rw [h3,hfx_k,← add_assoc,Multiset.replicate_succ];simp only [← singleton_add];abel
   · rw [hy_uk,hfy_k] at h4
     have heq : fullCycleType (t * _g yk)+{w+k} =
         ((((w+(k+1)) :: bC) ++ bP ++ bQ : List ℕ) : Multiset ℕ)+{w+k}:=by
       rw [h4];simp only [cons_append,_o,← singleton_add,add_assoc];abel
     exact add_right_cancel heq
   · rw [hz_uk,hfz_k] at h5
     have heq : fullCycleType (_g zk * t)+{2+k} =
         ((2+(k+1))::ₘMultiset.replicate (d / 2 - 1) 2)+{2+k}:=by
       rw [h5];simp only [← singleton_add,add_assoc];abel
     exact add_right_cancel heq
   · have:=(hy_sc uk (SameCycle.refl yk uk)).1;rw [hy_uk] at this;omega
   · have:=(hz_sc uk (SameCycle.refl zk uk)).1;rw [hz_uk] at this;omega

private lemma _f.add_loops_C_head (m : ℕ) {d p q s w : ℕ} {bC bP bQ : List ℕ}
   (h : _f d p q s (w :: bC) bP bQ) :
   _f (d+2 * m) (p+m) q (s+m) ((w+2 * m) :: bC) bP bQ:=by
 induction m generalizing d p s w with
 | zero => simpa using h
 | succ m ih =>
   have h2:=ih h.add_loop_C
   have hd : d+2+2 * m=d+2 * (m+1):=by omega
   have hp : p+1+m=p+(m+1):=by omega
   have hs : s+1+m=s+(m+1):=by omega
   have hw : w+2+2 * m=w+2 * (m+1):=by omega
   rw [hd,hp,hs,hw] at h2;exact h2

private lemma _f.add_loops_C_aux {bC0 bC : List ℕ}
   (hrel : List.Forall₂ (fun a b => ∃ m,b=a+2 * m) bC0 bC) :
   ∀ {d p q s : ℕ} {pre bP bQ : List ℕ},
   _f d p q s (bC0 ++ pre) bP bQ →
   ∃ lp,bC.sum=bC0.sum+2 * lp ∧
     _f (d+2 * lp) (p+lp) q (s+lp) (bC ++ pre) bP bQ:=by
 induction hrel with
 | nil =>
   intro d p q s pre bP bQ h
   exact ⟨0,by simp,by simpa using h⟩
 | @cons a b l1 l2 hhead _ ih =>
   intro d p q s pre bP bQ h;rcases hhead with ⟨m,rfl⟩
   have h1 : _f (d+2 * m) (p+m) q (s+m) ((a+2 * m) :: (l1 ++ pre)) bP bQ :=
     h.add_loops_C_head m
   have h2 : _f (d+2 * m) (p+m) q (s+m) (l1 ++ ((a+2 * m) :: pre)) bP bQ :=
     h1.perm perm_middle.symm (List.Perm.refl _) (List.Perm.refl _)
   rcases ih h2 with ⟨lp',hsum',h3⟩
   have h4 : _f (d+2 * m+2 * lp') (p+m+lp') q (s+m+lp')
       (((a+2 * m) :: l2) ++ pre) bP bQ :=
     h3.perm perm_middle (List.Perm.refl _) (List.Perm.refl _)
   refine ⟨m+lp',by simp only [List.sum_cons];omega,?_⟩
   have hd : d+2 * m+2 * lp'=d+2 * (m+lp'):=by omega
   have hp : p+m+lp'=p+(m+lp'):=by omega
   have hs : s+m+lp'=s+(m+lp'):=by omega
   rw [hd,hp,hs] at h4;exact h4

private lemma _f.add_loops_C {d p q s : ℕ} {bC0 bC bP bQ : List ℕ}
   (hrel : List.Forall₂ (fun a b => ∃ m,b=a+2 * m) bC0 bC)
   (h : _f d p q s bC0 bP bQ) :
   _f (d+2 * ((bC.sum - bC0.sum) / 2)) (p+(bC.sum - bC0.sum) / 2) q
     (s+(bC.sum - bC0.sum) / 2) bC bP bQ:=by
 rcases _f.add_loops_C_aux hrel (pre:=[]) (by simpa using h) with ⟨lp,hsum,h1⟩
 have hlp : (bC.sum - bC0.sum) / 2=lp:=by omega
 rw [hlp];simpa using h1

private lemma _f.add_loops_P_head (m : ℕ) {d p q s w : ℕ} {bC bP bQ : List ℕ}
   (h : _f d p q s bC (w :: bP) bQ) :
   _f (d+2 * m) (p+m) q (s+m) bC ((w+2 * m) :: bP) bQ:=by
 induction m generalizing d p s w with
 | zero => simpa using h
 | succ m ih =>
   have h2:=ih h.add_loop_P
   have hd : d+2+2 * m=d+2 * (m+1):=by omega
   have hp : p+1+m=p+(m+1):=by omega
   have hs : s+1+m=s+(m+1):=by omega
   have hw : w+2+2 * m=w+2 * (m+1):=by omega
   rw [hd,hp,hs,hw] at h2;exact h2

private lemma _f.add_loops_P_aux {bP0 bP : List ℕ}
   (hrel : List.Forall₂ (fun a b => ∃ m,b=a+2 * m) bP0 bP) :
   ∀ {d p q s : ℕ} {pre bC bQ : List ℕ},
   _f d p q s bC (bP0 ++ pre) bQ →
   ∃ lp,bP.sum=bP0.sum+2 * lp ∧
     _f (d+2 * lp) (p+lp) q (s+lp) bC (bP ++ pre) bQ:=by
 induction hrel with
 | nil =>
   intro d p q s pre bC bQ h
   exact ⟨0,by simp,by simpa using h⟩
 | @cons a b l1 l2 hhead _ ih =>
   intro d p q s pre bC bQ h;rcases hhead with ⟨m,rfl⟩
   have h1 : _f (d+2 * m) (p+m) q (s+m) bC ((a+2 * m) :: (l1 ++ pre)) bQ :=
     h.add_loops_P_head m
   have h2 : _f (d+2 * m) (p+m) q (s+m) bC (l1 ++ ((a+2 * m) :: pre)) bQ :=
     h1.perm (List.Perm.refl _) perm_middle.symm (List.Perm.refl _)
   rcases ih h2 with ⟨lp',hsum',h3⟩
   have h4 : _f (d+2 * m+2 * lp') (p+m+lp') q (s+m+lp')
       bC (((a+2 * m) :: l2) ++ pre) bQ :=
     h3.perm (List.Perm.refl _) perm_middle (List.Perm.refl _)
   refine ⟨m+lp',by simp only [List.sum_cons];omega,?_⟩
   have hd : d+2 * m+2 * lp'=d+2 * (m+lp'):=by omega
   have hp : p+m+lp'=p+(m+lp'):=by omega
   have hs : s+m+lp'=s+(m+lp'):=by omega
   rw [hd,hp,hs] at h4;exact h4

private lemma _f.add_loops_P {d p q s : ℕ} {bC bP0 bP bQ : List ℕ}
   (hrel : List.Forall₂ (fun a b => ∃ m,b=a+2 * m) bP0 bP)
   (h : _f d p q s bC bP0 bQ) :
   _f (d+2 * ((bP.sum - bP0.sum) / 2)) (p+(bP.sum - bP0.sum) / 2) q
     (s+(bP.sum - bP0.sum) / 2) bC bP bQ:=by
 rcases _f.add_loops_P_aux hrel (pre:=[]) (by simpa using h) with ⟨lp,hsum,h1⟩
 have hlp : (bP.sum - bP0.sum) / 2=lp:=by omega
 rw [hlp];simpa using h1

private lemma forall₂_le_sum_le {L0 L1 : List ℕ} (h : List.Forall₂ (· ≤ ·) L0 L1) :
   L0.sum≤ L1.sum:=by
 induction h with
 | nil => exact le_refl 0
 | cons hab _ ih => simp only [List.sum_cons];omega

private lemma forall₂_le_eq_of_sum_le {L0 L1 : List ℕ} (h : List.Forall₂ (· ≤ ·) L0 L1)
   (hsum : L1.sum≤ L0.sum) : L0=L1:=by
 induction h with
 | nil => rfl
 | cons hab htail ih =>
   have hts:=forall₂_le_sum_le htail;simp only [List.sum_cons] at hsum
   congr 1
   · omega
   · exact ih (by omega)

private lemma forall₂_le_dec_one {L0 L1 : List ℕ}
   (hle : List.Forall₂ (· ≤ ·) L0 L1) (hlt : L0.sum < L1.sum) :
   ∃ (L1' rest : List ℕ) (w : ℕ),
     List.Forall₂ (· ≤ ·) L0 L1'∧L1'.sum+1=L1.sum ∧
     L1'.Perm (w :: rest)∧L1.Perm ((w+1) :: rest):=by
 induction hle with
 | nil => simp at hlt
 | @cons a b t0 t1 hab htail ih =>
   by_cases hlt_ab : a < b
   · refine ⟨(b - 1) :: t1,t1,b - 1,List.Forall₂.cons (by omega) htail,
       by simp only [List.sum_cons];omega,List.Perm.refl _,?_⟩
     rw [show b - 1+1=b by omega]
   · simp only [List.sum_cons] at hlt
     rcases ih (by omega) with ⟨t1',rest',w,hle',hsum',hp1,hp2⟩
     refine ⟨b :: t1',b :: rest',w,List.Forall₂.cons hab hle',
       by simp only [List.sum_cons];omega,
       (hp1.cons b).trans (List.Perm.swap w b rest'),
       (hp2.cons b).trans (List.Perm.swap (w+1) b rest')⟩

private lemma _ai {L : List ℕ} (h2 : ∀ x ∈ L,2≤ x) :
   2 * L.length≤ L.sum:=by
 induction L with
 | nil => simp
 | cons x xs ih =>
   have hx:=h2 x (by simp)
   have hxs:=ih (fun y hy => h2 y (by simp [hy]))
   simp only [length_cons,List.sum_cons];omega

private lemma _b0 {L : List ℕ}
   (hpos : ∀ x ∈ L,1≤ x) (hlt : L.sum < 2 * L.length) : 1 ∈ L:=by
 by_contra h1
 have h2 : ∀ x ∈ L,2≤ x:=fun x hx => by
   have hge:=hpos x hx;have hne : x≠ 1:=fun h => h1 (h ▸ hx);omega
 have:=_ai h2;omega

private lemma _aM {L : List ℕ}
   (hlt : L.length < L.sum) : ∃ y ∈ L,2≤ y:=by
 by_contra hno
 have hle1 : ∀ x ∈ L,x≤ 1:=fun x hx => by
   by_contra hx2
   exact hno ⟨x,hx,by omega⟩
 have hle : ∀ M : List ℕ,(∀ x ∈ M,x≤ 1)→ M.sum≤ M.length:=by
   intro M
   induction M with
   | nil => intro _;simp
   | cons x xs ih =>
     intro hM
     have hx:=hM x (by simp)
     have hxs:=ih (fun y hy => hM y (by simp [hy]))
     simp only [List.sum_cons,length_cons];omega
 have:=hle L hle1;omega

private lemma _f.grow_tree_P {d p q s : ℕ} {bC0 bC1 bP0 bQ : List ℕ}
   (h : _f d p q s bC0 [] bQ)
   (hle : List.Forall₂ (· ≤ ·) bC0 bC1)
   (hPpos : ∀ x ∈ bP0,1≤ x)
   (hdeg : (bC1.sum - bC0.sum)+(bP0.sum - bP0.length)=bP0.length)
   (hCgt : bP0≠ []→ bC0.sum < bC1.sum) :
   _f (d+2 * bP0.length) (p+2 * bP0.length) q s bC1 bP0 bQ:=by
 suffices key : ∀ n : ℕ,∀ {bC1 bP0 : List ℕ},
     bP0.length=n →
     List.Forall₂ (· ≤ ·) bC0 bC1 →
     (∀ x ∈ bP0,1≤ x) →
     (bC1.sum - bC0.sum)+(bP0.sum - bP0.length)=bP0.length →
     (bP0≠ []→ bC0.sum < bC1.sum) →
     _f (d+2 * n) (p+2 * n) q s bC1 bP0 bQ by
   exact key bP0.length rfl hle hPpos hdeg hCgt
 intro n
 induction n with
 | zero =>
   intro bC1 bP0 hlen hle' _ hdeg' _;have hP0 : bP0=[]:=List.eq_nil_of_length_eq_zero hlen;subst hP0
   have hsum_le : bC1.sum≤ bC0.sum:=by simp at hdeg';omega
   have hCeq : bC0=bC1:=forall₂_le_eq_of_sum_le hle' hsum_le;subst hCeq;simpa using h
 | succ k ih =>
   intro bC1 bP0 hlen hle' hPpos' hdeg' hCgt'
   have hne : bP0≠ []:=fun h0 => by simp [h0] at hlen
   have hClt : bC0.sum < bC1.sum:=hCgt' hne;have hPsum_ge : bP0.length≤ bP0.sum:=_a8 hPpos'
   have hPsum_lt : bP0.sum < 2 * bP0.length:=by omega
   have h1_mem : 1 ∈ bP0:=_b0 hPpos' hPsum_lt;rcases List.perm_cons_erase h1_mem with hp1;set bP_rem:=bP0.erase 1
   have hp1_len : bP_rem.length=k:=by
     have:=hp1.length_eq;simp only [length_cons] at this;omega
   have hp1_sum : bP0.sum=1+bP_rem.sum:=by
     have:=hp1.sum_eq;simp only [List.sum_cons] at this;exact this
   have hrem_pos : ∀ x ∈ bP_rem,1≤ x:=fun x hx =>
     hPpos' x (hp1.mem_iff.mpr (List.mem_cons_of_mem 1 hx))
   by_cases hall1 : bP0.sum=bP0.length
   · rcases forall₂_le_dec_one hle' hClt with ⟨bC1',rest,w,hle1,hsum1,hpc1,hpc2⟩;have hC0_le : bC0.sum≤ bC1'.sum:=forall₂_le_sum_le hle1
     have hih:=ih (bC1:=bC1') (bP0:=bP_rem) hp1_len hle1 hrem_pos (by omega)
       (fun hne' => by
         have hk_pos : 0 < k:=by
           cases hbr : bP_rem with
           | nil => exact absurd hbr hne'
           | cons _ _ => rw [hbr] at hp1_len;simp at hp1_len;omega
         omega)
     have hih_p:=hih.perm hpc1 (List.Perm.refl _) (List.Perm.refl _);have hstep:=hih_p.add_pendant_C;have hstep_p:=hstep.perm hpc2.symm hp1.symm (List.Perm.refl _)
     have hd : d+2 * k+2=d+2 * (k+1):=by omega
     have hp : p+2 * k+2=p+2 * (k+1):=by omega
     rw [hd,hp] at hstep_p;exact hstep_p
   · have hrem_gt : bP_rem.length < bP_rem.sum:=by omega
     rcases _aM hrem_gt with ⟨y,hy_mem,hy2⟩;have hpy : bP_rem.Perm (y :: bP_rem.erase y):=List.perm_cons_erase hy_mem;set bP_rest:=bP_rem.erase y;set bP':=(y - 1) :: bP_rest
     have hP'_len : bP'.length=k:=by
       have:=hpy.length_eq;simp only [bP',length_cons] at this ⊢;omega
     have hP'_pos : ∀ x ∈ bP',1≤ x:=by
       intro x hx;rcases List.mem_cons.mp hx with rfl | hx'
       · omega
       · exact hrem_pos x (hpy.mem_iff.mpr (List.mem_cons_of_mem y hx'))
     have hP'_sum : bP'.sum+1=bP_rem.sum:=by
       have:=hpy.sum_eq;simp only [bP',List.sum_cons] at this ⊢;omega
     have hih:=ih (bC1:=bC1) (bP0:=bP') hP'_len hle' hP'_pos (by omega) (fun _ => hClt)
     have hstep:=hih.add_pendant_P
     have hy_eq : y - 1+1=y:=by omega
     rw [hy_eq] at hstep
     have hperm_P : (1 :: y :: bP_rest).Perm bP0 :=
       (hpy.symm.cons 1).trans hp1.symm
     have hstep_p:=hstep.perm (List.Perm.refl _) hperm_P (List.Perm.refl _)
     have hd : d+2 * k+2=d+2 * (k+1):=by omega
     have hp : p+2 * k+2=p+2 * (k+1):=by omega
     rw [hd,hp] at hstep_p;exact hstep_p

private lemma _b5 {L : List ℕ} (hpos : ∀ x ∈ L,1≤ x) :
   (L.filter (fun x => decide (Even x))).length≤ L.sum - L.length:=by
 induction L with
 | nil => simp
 | cons x xs ih =>
   have hx:=hpos x (by simp)
   have hxs_pos : ∀ y ∈ xs,1≤ y:=fun y hy => hpos y (by simp [hy])
   have hxs_sum:=_a8 hxs_pos;have hih:=ih hxs_pos
   by_cases he : Even x
   · have hmod : x % 2=0:=Nat.even_iff.mp he;simp only [filter_cons,he,decide_true,↓reduceIte,length_cons,List.sum_cons];omega
   · simp only [filter_cons,he,decide_false,Bool.false_eq_true,↓reduceIte,
       length_cons,List.sum_cons];omega

private lemma _bi {L : List ℕ} (hpos : ∀ x ∈ L,1≤ x) {m : ℕ}
   (hm : 2 * m+(L.filter (fun x => decide (Even x))).length≤ L.sum - L.length) :
   ∃ L0 : List ℕ,(∀ x ∈ L0,1≤ x) ∧
     List.Forall₂ (fun a b => ∃ k,b=a+2 * k) L0 L ∧
     L.sum=L0.sum+2 * m:=by
 induction L generalizing m with
 | nil =>
   simp at hm
   exact ⟨[],by simp,List.Forall₂.nil,by simp [hm]⟩
 | cons x xs ih =>
   have hx:=hpos x (by simp)
   have hxs_pos : ∀ y ∈ xs,1≤ y:=fun y hy => hpos y (by simp [hy])
   have hxs_sum:=_a8 hxs_pos;have hxs_fe:=_b5 hxs_pos;let kmax:=(x - 1) / 2;let k:=min m kmax
   have hk_eq : 2 * kmax+(if Even x then 1 else 0)=x - 1:=by
     by_cases he : Even x
     · have hmod : x % 2=0:=Nat.even_iff.mp he;simp [he,kmax];omega
     · have hmod : x % 2≠ 0:=fun h => he (Nat.even_iff.mpr h);simp [he,kmax];omega
   have hm' : 2 * (m - k)+(xs.filter (fun y => decide (Even y))).length≤ xs.sum - xs.length:=by
     by_cases hmk : m≤ kmax
     · have : m - k=0:=by simp [k];omega
       rw [this];simpa using hxs_fe
     · have hk_val : k=kmax:=by simp [k];omega
       rw [hk_val]
       by_cases he : Even x
       · simp only [filter_cons,he,decide_true,↓reduceIte,length_cons,List.sum_cons] at hm;simp only [he,↓reduceIte] at hk_eq;omega
       · simp only [filter_cons,he,decide_false,Bool.false_eq_true,↓reduceIte,
           length_cons,List.sum_cons] at hm
         simp only [he,↓reduceIte] at hk_eq;omega
   rcases ih hxs_pos hm' with ⟨xs0,hxs0_pos,hrel,hsum⟩
   refine ⟨(x - 2 * k) :: xs0,?_,List.Forall₂.cons ⟨k,by omega⟩ hrel,?_⟩
   · intro y hy;rcases List.mem_cons.mp hy with rfl | hy'
     · omega
     · exact hxs0_pos y hy'
   · simp only [List.sum_cons];omega

private lemma _aV {L : List ℕ} (h2 : ∀ x ∈ L,2≤ x) :
   (L.filter (fun x => decide (Odd x))).length≤ L.sum - 2 * L.length:=by
 induction L with
 | nil => simp
 | cons x xs ih =>
   have hx:=h2 x (by simp)
   have hxs_2 : ∀ y ∈ xs,2≤ y:=fun y hy => h2 y (by simp [hy])
   have hxs_sum:=_ai hxs_2;have hih:=ih hxs_2
   by_cases ho : Odd x
   · have hmod : x % 2=1:=Nat.odd_iff.mp ho;simp only [filter_cons,ho,decide_true,↓reduceIte,length_cons,List.sum_cons];omega
   · simp only [filter_cons,ho,decide_false,Bool.false_eq_true,↓reduceIte,
       length_cons,List.sum_cons];omega

private lemma _bK {L : List ℕ} (h2 : ∀ x ∈ L,2≤ x) {m : ℕ}
   (hm : 2 * m+(L.filter (fun x => decide (Odd x))).length≤ L.sum - 2 * L.length) :
   ∃ L0 : List ℕ,(∀ x ∈ L0,2≤ x) ∧
     List.Forall₂ (fun a b => ∃ k,b=a+2 * k) L0 L ∧
     L.sum=L0.sum+2 * m:=by
 induction L generalizing m with
 | nil =>
   simp at hm
   exact ⟨[],by simp,List.Forall₂.nil,by simp [hm]⟩
 | cons x xs ih =>
   have hx:=h2 x (by simp)
   have hxs_2 : ∀ y ∈ xs,2≤ y:=fun y hy => h2 y (by simp [hy])
   have hxs_sum:=_ai hxs_2;have hxs_fo:=_aV hxs_2;let kmax:=(x - 2) / 2;let k:=min m kmax
   have hk_eq : 2 * kmax+(if Odd x then 1 else 0)=x - 2:=by
     by_cases ho : Odd x
     · have hmod : x % 2=1:=Nat.odd_iff.mp ho;simp [ho,kmax];omega
     · have hmod : x % 2≠ 1:=fun h => ho (Nat.odd_iff.mpr h);simp [ho,kmax];omega
   have hm' : 2 * (m - k)+(xs.filter (fun y => decide (Odd y))).length≤ xs.sum - 2 * xs.length:=by
     by_cases hmk : m≤ kmax
     · have : m - k=0:=by simp [k];omega
       rw [this];simpa using hxs_fo
     · have hk_val : k=kmax:=by simp [k];omega
       rw [hk_val]
       by_cases ho : Odd x
       · simp only [filter_cons,ho,decide_true,↓reduceIte,length_cons,List.sum_cons] at hm;simp only [ho,↓reduceIte] at hk_eq;omega
       · simp only [filter_cons,ho,decide_false,Bool.false_eq_true,↓reduceIte,
           length_cons,List.sum_cons] at hm
         simp only [ho,↓reduceIte] at hk_eq;omega
   rcases ih hxs_2 hm' with ⟨xs0,hxs0_2,hrel,hsum⟩
   refine ⟨(x - 2 * k) :: xs0,?_,List.Forall₂.cons ⟨k,by omega⟩ hrel,?_⟩
   · intro y hy;rcases List.mem_cons.mp hy with rfl | hy'
     · omega
     · exact hxs0_2 y hy'
   · simp only [List.sum_cons];omega

private lemma forall₂_replicate_le {L : List ℕ} {m : ℕ} (h : ∀ x ∈ L,m≤ x) :
   List.Forall₂ (· ≤ ·) (List.replicate L.length m) L:=by
 induction L with
 | nil => exact List.Forall₂.nil
 | cons x xs ih =>
   rw [length_cons,List.replicate_succ]
   exact List.Forall₂.cons (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

private lemma forall₂_le_split {A B : List ℕ} (hle : List.Forall₂ (· ≤ ·) A B) :
   ∀ {d1 d2 : ℕ},B.sum - A.sum=d1+d2 →
   ∃ M : List ℕ,List.Forall₂ (· ≤ ·) A M∧List.Forall₂ (· ≤ ·) M B ∧
     M.sum - A.sum=d1∧B.sum - M.sum=d2:=by
 induction hle with
 | nil =>
   intro d1 d2 hsum;simp at hsum
   exact ⟨[],.nil,.nil,by simp;omega,by simp;omega⟩
 | @cons a b ta tb hab htail ih =>
   intro d1 d2 hsum;have hts:=forall₂_le_sum_le htail;simp only [List.sum_cons] at hsum;let t:=min d1 (b - a)
   rcases ih (d1:=d1 - t) (d2:=d2 - ((b - a) - t)) (by omega) with
     ⟨tm,hAM,hMB,h1,h2⟩
   have hts1:=forall₂_le_sum_le hAM;have hts2:=forall₂_le_sum_le hMB
   refine ⟨(a+t) :: tm,List.Forall₂.cons (by omega) hAM,
     List.Forall₂.cons (by omega) hMB,
     by simp only [List.sum_cons];omega,
     by simp only [List.sum_cons];omega⟩

private lemma forall₂_even_sum_le {A B : List ℕ}
   (h : List.Forall₂ (fun a b => ∃ k,b=a+2 * k) A B) : A.sum≤ B.sum:=by
 induction h with
 | nil => exact le_refl 0
 | cons hk _ ih => rcases hk with ⟨k,rfl⟩;simp only [List.sum_cons];omega

private lemma forall₂_even_split {A B : List ℕ}
   (hrel : List.Forall₂ (fun a b => ∃ k,b=a+2 * k) A B) :
   ∀ {m1 m2 : ℕ},B.sum=A.sum+2 * (m1+m2) →
   ∃ M : List ℕ,
     List.Forall₂ (fun a b => ∃ k,b=a+2 * k) A M ∧
     List.Forall₂ (fun a b => ∃ k,b=a+2 * k) M B ∧
     M.sum=A.sum+2 * m1∧B.sum=M.sum+2 * m2:=by
 induction hrel with
 | nil =>
   intro m1 m2 hsum;simp at hsum
   exact ⟨[],.nil,.nil,by simp;omega,by simp;omega⟩
 | @cons a b ta tb hk htail ih =>
   intro m1 m2 hsum;rcases hk with ⟨k,rfl⟩;have hts:=forall₂_even_sum_le htail;simp only [List.sum_cons] at hsum;let t:=min m1 k
   rcases ih (m1:=m1 - t) (m2:=m2 - (k - t)) (by omega) with ⟨tm,hAM,hMB,h1,h2⟩
   refine ⟨(a+2 * t) :: tm,
     List.Forall₂.cons ⟨t,rfl⟩ hAM,
     List.Forall₂.cons ⟨k - t,by omega⟩ hMB,
     by simp only [List.sum_cons];omega,
     by simp only [List.sum_cons];omega⟩

private lemma _bJ {p q s lp lq dpP dpQ : ℕ} {C P Q : List ℕ}
   (hCne : C≠ []) (hC2 : ∀ x ∈ C,2≤ x)
   (hP1 : ∀ x ∈ P,1≤ x) (hQ1 : ∀ x ∈ Q,1≤ x)
   (hs_eq : lp+lq=s)
   (hp_eq : p=C.length+2 * P.length+lp)
   (hq_eq : q=C.length+2 * Q.length+lq)
   (hdpP_nil : P=[]→ dpP=0) (hdpP_lt : P≠ []→ dpP < P.length)
   (hdpQ_nil : Q=[]→ dpQ=0) (hdpQ_lt : Q≠ []→ dpQ < Q.length)
   (hP_fe : (P.filter (fun x => decide (Even x))).length≤ dpP)
   (hP_ub : dpP≤ P.sum - P.length)
   (hP_ev : Even (P.sum - P.length - dpP))
   (hP_lp : (P.sum - P.length - dpP) / 2≤ lp)
   (hQ_fe : (Q.filter (fun x => decide (Even x))).length≤ dpQ)
   (hQ_ub : dpQ≤ Q.sum - Q.length)
   (hQ_ev : Even (Q.sum - Q.length - dpQ))
   (hQ_lq : (Q.sum - Q.length - dpQ) / 2≤ lq)
   (hC_odd : (C.filter (fun x => decide (Odd x))).length≤ (P.length - dpP)+(Q.length - dpQ))
   (hsum_eq : C.sum+P.sum+Q.sum=p+q+s) :
   _f (p+q+s) p q s C P Q:=by
 have hr_pos : 1≤ C.length:=by
   cases C with
   | nil => exact absurd rfl hCne
   | cons _ _ => simp
 have hdpP_le : dpP≤ P.length:=by
   by_cases h0 : P=[]
   · simp [h0,hdpP_nil h0]
   · have:=hdpP_lt h0;omega
 have hdpQ_le : dpQ≤ Q.length:=by
   by_cases h0 : Q=[]
   · simp [h0,hdpQ_nil h0]
   · have:=hdpQ_lt h0;omega
 have hP_sum_ge : P.length≤ P.sum:=_a8 hP1;have hQ_sum_ge : Q.length≤ Q.sum:=_a8 hQ1;have hC_sum_ge : 2 * C.length≤ C.sum:=_ai hC2;set lpP:=(P.sum - P.length - dpP) / 2;set lqQ:=(Q.sum - Q.length - dpQ) / 2
 have hlpP_eq : 2 * lpP=P.sum - P.length - dpP:=by
   rcases hP_ev with ⟨k,hk⟩;simp only [lpP];omega
 have hlqQ_eq : 2 * lqQ=Q.sum - Q.length - dpQ:=by
   rcases hQ_ev with ⟨k,hk⟩;simp only [lqQ];omega
 set lpC:=lp - lpP;set lqC:=lq - lqQ
 rcases _bi hP1 (m:=lpP) (by omega) with ⟨P0,hP0_1,hP0_rel,hP0_sum⟩
 rcases _bi hQ1 (m:=lqQ) (by omega) with ⟨Q0,hQ0_1,hQ0_rel,hQ0_sum⟩
 have hP0_len : P0.length=P.length:=hP0_rel.length_eq;have hQ0_len : Q0.length=Q.length:=hQ0_rel.length_eq
 rcases _bK hC2 (m:=lpC+lqC) (by omega) with ⟨C2,hC2_2,hC2_rel,hC2_sum⟩
 have hC2_len : C2.length=C.length:=hC2_rel.length_eq
 rcases forall₂_even_split hC2_rel (m1:=lpC) (m2:=lqC) hC2_sum with
   ⟨C3,hC23_rel,hC3C_rel,hC3_sum,hC_sum3⟩
 set C0:=List.replicate C.length 2
 have hC0_sum : C0.sum=2 * C.length:=by simp [C0,Nat.mul_comm]
 have hC02_le : List.Forall₂ (· ≤ ·) C0 C2:=by
   have:=forall₂_replicate_le hC2_2
   rwa [hC2_len] at this
 rcases forall₂_le_split hC02_le (d1:=P.length - dpP) (d2:=Q.length - dpQ) (by omega) with
   ⟨C1,hC01_le,hC12_le,hC1_sub,hC2_sub⟩
 have h0 : _f (2 * C.length) C.length C.length 0 C0 [] [] :=
   _c0 C.length hr_pos
 have h1 : _f (2 * C.length+2 * P0.length) (C.length+2 * P0.length) C.length 0 C1 P0 [] :=
   h0.grow_tree_P hC01_le hP0_1 (by omega) (fun hne0 => by
     have hneP : P≠ []:=fun h => hne0 (List.eq_nil_of_length_eq_zero (by simp [hP0_len,h]))
     have:=hdpP_lt hneP
     omega)
 have h2a:=h1.swap_pq
 have h2b:=h2a.grow_tree_P hC12_le hQ0_1 (by omega) (fun hne0 => by
   have hneQ : Q≠ []:=fun h => hne0 (List.eq_nil_of_length_eq_zero (by simp [hQ0_len,h]))
   have:=hdpQ_lt hneQ
   omega)
 have h2:=h2b.swap_pq;have h3:=h2.add_loops_P hP0_rel;have h4:=h3.add_loops_C hC23_rel;have h5a:=h4.swap_pq;have h5b:=h5a.add_loops_P hQ0_rel;have h5c:=h5b.add_loops_C hC3C_rel;have h5:=h5c.swap_pq
 have hlpP_div : (P.sum - P0.sum) / 2=lpP:=by omega
 have hlpC_div : (C3.sum - C2.sum) / 2=lpC:=by omega
 have hlqQ_div : (Q.sum - Q0.sum) / 2=lqQ:=by omega
 have hlqC_div : (C.sum - C3.sum) / 2=lqC:=by omega
 have hd_eq : 2 * C.length+2 * P0.length+2 * Q0.length +
     2 * ((P.sum - P0.sum) / 2)+2 * ((C3.sum - C2.sum) / 2) +
     2 * ((Q.sum - Q0.sum) / 2)+2 * ((C.sum - C3.sum) / 2)=p+q+s:=by omega
 have hp_fin : C.length+2 * P0.length+(P.sum - P0.sum) / 2+(C3.sum - C2.sum) / 2=p:=by omega
 have hq_fin : C.length+2 * Q0.length+(Q.sum - Q0.sum) / 2+(C.sum - C3.sum) / 2=q:=by omega
 have hs_fin : 0+(P.sum - P0.sum) / 2+(C3.sum - C2.sum) / 2 +
     (Q.sum - Q0.sum) / 2+(C.sum - C3.sum) / 2=s:=by omega
 rw [hd_eq,hp_fin,hq_fin,hs_fin] at h5;exact h5

private lemma _f.finish_black_leaf_inQ_and_opA_C {d p q s w vQ : ℕ}
   {bC bP bQ : List ℕ} (delta : ℕ)
   (h : _f d p q s (w :: bC) bP (vQ :: bQ)) :
   ∃ x y z : Perm (Fin (d+1+delta)),
     fullCycleType x=p::ₘ(q+1)::ₘMultiset.replicate (s+delta) 1 ∧
     fullCycleType y=((((w+delta) :: bC) ++ bP ++ ((vQ+1) :: bQ) : List ℕ) : Multiset ℕ) ∧
     fullCycleType z=1::ₘ(2+delta)::ₘMultiset.replicate (d / 2 - 1) 2 ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,hxyz,htr,hfx,hfy,hfz,_,
   _,hfq,_,hmC,_,hmQ,hnd,_,_,hiQ⟩
 rcases uC with _ | ⟨u0,uC'⟩
 · simp at hmC
 rcases uQ with _ | ⟨q0,uQ'⟩
 · simp at hmQ
 simp only [List.map_cons,List.cons.injEq] at hmC hmQ
 rcases hiQ q0 (by simp) with ⟨a,hya,hxa⟩
 have hoLa : oL y a=vQ:=by rw [← _e hya];exact hmQ.1
 have hnot_sc : ¬ y.SameCycle a u0:=by
   intro hsc;have hq0_u0 : y.SameCycle u0 q0:=(hya.trans hsc).symm;have hpw:=pairwise_cons.mp hnd
   have hq0_mem : q0 ∈ uC' ++ uP ++ (q0 :: uQ'):=by simp
   exact hpw.1 q0 hq0_mem hq0_u0
 have hz0 : oL z u0=2:=by
   have hm:=_H z u0;rw [hfz,Multiset.mem_replicate] at hm;exact hm.2
 have hd_pos : 1≤ d / 2:=by
   have hm:=_H z u0;rw [hfz,Multiset.mem_replicate] at hm;omega
 rcases _aL hxyz htr a with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,_,_,_,hother_y,_,hall_z⟩;let x1:=_g x * swap (y a).succ 0;let y1:=_g y * swap a.succ 0;let z1:=_g z
 have hfx1' : fullCycleType x1=p::ₘ(q+1)::ₘMultiset.replicate s 1:=by
   have h1:=hfx1;rw [_e hxa,hfq,hfx] at h1
   have h2 : fullCycleType x1+{q}=(p::ₘ(q+1)::ₘMultiset.replicate s 1)+{q}:=by
     rw [h1];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfy1' : fullCycleType y1=(((w :: bC) ++ bP ++ ((vQ+1) :: bQ) : List ℕ) : Multiset ℕ):=by
   have h1:=hfy1;rw [hoLa,hfy] at h1
   have h2 : fullCycleType y1+{vQ} =
       (((w :: bC) ++ bP ++ ((vQ+1) :: bQ) : List ℕ) : Multiset ℕ)+{vQ}:=by
     rw [h1];simp only [← coe_add,_o,← singleton_add];abel
   exact add_right_cancel h2
 have hfz1' : fullCycleType z1=1::ₘ2::ₘMultiset.replicate (d / 2 - 1) 2:=by
   have hdiv : d / 2=(d / 2 - 1)+1:=by omega
   rw [hfz1,hfz]
   conv_lhs => rw [hdiv,Multiset.replicate_succ]
   simp only [← singleton_add];abel
 have hy1_u0 : oL y1 u0.succ=w:=by
   rw [(hother_y u0 hnot_sc).1];exact hmC.1
 have hz1_u0 : oL z1 u0.succ=2:=by
   rw [(hall_z u0).1];exact hz0
 suffices hstep : ∀ k : ℕ,∃ (xk yk zk : Perm (Fin (d+1+k))) (uk : Fin (d+1+k)),
     xk * yk * zk=1∧Transitive xk yk zk ∧
     fullCycleType xk=p::ₘ(q+1)::ₘMultiset.replicate (s+k) 1 ∧
     fullCycleType yk=((((w+k) :: bC) ++ bP ++ ((vQ+1) :: bQ) : List ℕ) : Multiset ℕ) ∧
     fullCycleType zk=1::ₘ(2+k)::ₘMultiset.replicate (d / 2 - 1) 2 ∧
     oL yk uk=w+k∧oL zk uk=2+k by
   rcases hstep delta with ⟨xk,yk,zk,_,h1,h2,h3,h4,h5,_,_⟩;exact ⟨xk,yk,zk,h3,h4,h5,h1,h2⟩
 intro k;induction k with
 | zero => exact ⟨x1,y1,z1,u0.succ,hxyz1,htr1,hfx1',hfy1',hfz1',hy1_u0,hz1_u0⟩
 | succ k ih =>
   rcases ih with ⟨xk,yk,zk,uk,hxyz_k,htr_k,hfx_k,hfy_k,hfz_k,hy_uk,hz_uk⟩;rcases _aK hxyz_k htr_k uk with ⟨h1,h2,h3,h4,h5,_,hy_sc,_,hz_sc⟩;let t:=swap uk.succ (0 : Fin (d+1+k+1));refine ⟨t * _g xk * t,t * _g yk,_g zk * t,uk.succ,h1,h2,?_,?_,?_,?_,?_⟩
   · rw [h3,hfx_k,← add_assoc,Multiset.replicate_succ];simp only [← singleton_add];abel
   · rw [hy_uk,hfy_k] at h4
     have heq : fullCycleType (t * _g yk)+{w+k} =
         ((((w+(k+1)) :: bC) ++ bP ++ ((vQ+1) :: bQ) : List ℕ) : Multiset ℕ)+{w+k}:=by
       rw [h4];simp only [cons_append,_o,← singleton_add,add_assoc];abel
     exact add_right_cancel heq
   · rw [hz_uk,hfz_k] at h5
     have heq : fullCycleType (_g zk * t)+{2+k} =
         (1::ₘ(2+(k+1))::ₘMultiset.replicate (d / 2 - 1) 2)+{2+k}:=by
       rw [h5];simp only [← singleton_add,add_assoc];abel
     exact add_right_cancel heq
   · have:=(hy_sc uk (SameCycle.refl yk uk)).1;rw [hy_uk] at this;omega
   · have:=(hz_sc uk (SameCycle.refl zk uk)).1;rw [hz_uk] at this;omega

private lemma _Z {L : List ℕ} (hpos : ∀ x ∈ L,1≤ x) :
   2 * (L.map (fun x => (x - 1) / 2)).sum+L.length +
     (L.filter (fun x => decide (Even x))).length=L.sum:=by
 induction L with
 | nil => simp
 | cons a t ih =>
   have ha : 1≤ a:=hpos a (by simp)
   have iht:=ih (fun x hx => hpos x (by simp [hx]))
   simp only [List.map_cons,List.sum_cons,length_cons,filter_cons]
   by_cases he : Even a
   · simp only [decide_eq_true he,↓reduceIte,length_cons];rcases he with ⟨k,rfl⟩;omega
   · simp only [decide_eq_false he,Bool.false_eq_true,↓reduceIte];have ho : Odd a:=Nat.not_even_iff_odd.mp he;rcases ho with ⟨k,rfl⟩;omega

private lemma _aE (L : List ℕ) :
   (L.filter (fun x => decide (Odd x))).length +
     (L.filter (fun x => decide (Even x))).length=L.length:=by
 induction L with
 | nil => simp
 | cons a t ih =>
   simp only [filter_cons,length_cons]
   by_cases he : Even a
   · have hno : ¬ Odd a:=Nat.not_odd_iff_even.mpr he;simp only [decide_eq_true he,decide_eq_false hno,↓reduceIte,Bool.false_eq_true,length_cons];omega
   · have ho : Odd a:=Nat.not_even_iff_odd.mp he;simp only [decide_eq_false he,decide_eq_true ho,↓reduceIte,Bool.false_eq_true,length_cons];omega

private lemma _a5 {p q s : ℕ} {C P Q : List ℕ}
   (hCne : C≠ []) (hC2 : ∀ x ∈ C,2≤ x)
   (hP1 : ∀ x ∈ P,1≤ x) (hQ1 : ∀ x ∈ Q,1≤ x)
   (hP_odd : P≠ []→ ∃ x ∈ P,Odd x) (hQ_odd : Q≠ []→ ∃ x ∈ Q,Odd x)
   (hP_wt : (P.map (fun x => (x - 1) / 2)).sum+C.length+2 * P.length≤ p)
   (hQ_wt : (Q.map (fun x => (x - 1) / 2)).sum+C.length+2 * Q.length≤ q)
   (hC_odd : (C.filter (fun x => decide (Odd x))).length ≤
     (P.filter (fun x => decide (Odd x))).length+(Q.filter (fun x => decide (Odd x))).length)
   (hcard_eq : 2 * (C.length+P.length+Q.length)+s=p+q)
   (hsum_eq : C.sum+P.sum+Q.sum=p+q+s) :
   _f (p+q+s) p q s C P Q:=by
 set lp:=p - C.length - 2 * P.length;set lq:=q - C.length - 2 * Q.length;set dpP:=(P.filter (fun x => decide (Even x))).length;set dpQ:=(Q.filter (fun x => decide (Even x))).length;have hP_id:=_Z hP1;have hQ_id:=_Z hQ1;have hP_oe:=_aE P;have hQ_oe:=_aE Q
 have hP_lt : P≠ []→ dpP < P.length:=by
   intro hne;rcases hP_odd hne with ⟨x,hx,hxo⟩
   have hpos : 0 < (P.filter (fun a => decide (Odd a))).length :=
     List.length_pos_of_mem (List.mem_filter.mpr ⟨hx,decide_eq_true hxo⟩)
   omega
 have hQ_lt : Q≠ []→ dpQ < Q.length:=by
   intro hne;rcases hQ_odd hne with ⟨x,hx,hxo⟩
   have hpos : 0 < (Q.filter (fun a => decide (Odd a))).length :=
     List.length_pos_of_mem (List.mem_filter.mpr ⟨hx,decide_eq_true hxo⟩)
   omega
 exact _bJ (lp:=lp) (lq:=lq) (dpP:=dpP) (dpQ:=dpQ)
   hCne hC2 hP1 hQ1 (by omega) (by omega) (by omega)
   (fun h => by simp [dpP,h]) hP_lt (fun h => by simp [dpQ,h]) hQ_lt
   le_rfl (by omega) ⟨(P.map (fun x => (x - 1) / 2)).sum,by omega⟩ (by omega)
   le_rfl (by omega) ⟨(Q.map (fun x => (x - 1) / 2)).sum,by omega⟩ (by omega)
   (by omega) hsum_eq

private lemma _ab {L : List ℕ} {m : ℕ} (h : ∀ x ∈ L,m≤ (x - 1) / 2) :
   L.length * m≤ (L.map (fun x => (x - 1) / 2)).sum:=by
 induction L with
 | nil => simp
 | cons a t ih =>
   have ha:=h a (by simp)
   have iht:=ih (fun x hx => h x (by simp [hx]))
   simp only [List.map_cons,List.sum_cons,length_cons,Nat.succ_mul];omega

private lemma _b1 (L : List ℕ) :
   L.Perm (L.filter (fun x => decide (Odd x)) ++ L.filter (fun x => decide (Even x))):=by
 induction L with
 | nil => simp
 | cons a t ih =>
   simp only [filter_cons]
   by_cases he : Even a
   · have hno : ¬ Odd a:=Nat.not_odd_iff_even.mpr he;simp only [decide_eq_true he,decide_eq_false hno,↓reduceIte,Bool.false_eq_true];exact (ih.cons a).trans perm_middle.symm
   · have ho : Odd a:=Nat.not_even_iff_odd.mp he;simp only [decide_eq_false he,decide_eq_true ho,↓reduceIte,Bool.false_eq_true,cons_append];exact ih.cons a

private lemma _aY {p₂ q₂ s : ℕ} {O E : List ℕ}
   (hO_odd : ∀ x ∈ O,Odd x) (hO_even : Even O.length)
   (hO_pos : 2≤ O.length)
   (hObig3 : ∀ x ∈ O.drop (O.length / 2),3≤ x)
   (hE_ev : ∀ x ∈ E,Even x∧2≤ x)
   (hr_le : p₂ ≤ O.length / 2+E.length) (hp_pos : 1≤ p₂)
   (hcard : 2 * (O.length+E.length)+s=p₂ + q₂)
   (hsum : O.sum+E.sum=p₂ + q₂ + s) :
   ∃ (C Q : List ℕ),(C ++ Q).Perm (O ++ E) ∧
     _f (p₂ + q₂ + s) p₂ q₂ s C [] Q:=by
 set h:=O.length / 2
 have hO_div : 2 * h=O.length:=by rcases hO_even with ⟨m,hm⟩;omega
 have hO_pos1 : ∀ x ∈ O,1≤ x:=fun x hx => by rcases hO_odd x hx with ⟨k,rfl⟩;omega
 have hE_pos1 : ∀ x ∈ E,1≤ x:=fun x hx => by have:=(hE_ev x hx).2;omega
 have hO_wt:=_Z hO_pos1;have hE_wt:=_Z hE_pos1
 have hO_fe : (O.filter (fun x => decide (Even x))).length=0:=by
   rw [length_eq_zero_iff,filter_eq_nil_iff];intro x hx;simp [Nat.not_even_iff_odd.mpr (hO_odd x hx)]
 have hE_fe : (E.filter (fun x => decide (Even x))).length=E.length:=by
   rw [filter_eq_self.mpr (fun x hx => decide_eq_true (hE_ev x hx).1)]
 have hwt_tot : (O.map (fun x => (x - 1) / 2)).sum+(E.map (fun x => (x - 1) / 2)).sum=s+h:=by
   omega
 by_cases hp_ge_h : h≤ p₂
 · set O_small:=O.take h;set O_big:=O.drop h;set e_small:=O.length+E.length - p₂ - h;set E_small:=E.take e_small;set E_big:=E.drop e_small;set C:=O_big ++ E_big;set Q:=O_small ++ E_small;have hO_eq : O_small ++ O_big=O:=take_append_drop h O;have hE_eq : E_small ++ E_big=E:=take_append_drop e_small E
   have hOs_len : O_small.length=h:=by simp [O_small];omega
   have hOb_len : O_big.length=h:=by simp [O_big];omega
   have hEs_len : E_small.length=e_small:=by simp [E_small,e_small];omega
   have hEb_len : E_big.length=E.length - e_small:=by simp [E_big]
   have hC_len : C.length=p₂ := by simp [C,hOb_len,hEb_len,e_small];omega
   have hQ_len : Q.length=O.length+E.length - p₂ := by simp [Q,hOs_len,hEs_len,e_small];omega
   have hperm : (C ++ Q).Perm (O ++ E):=by
     have p1 : ((O_big ++ E_big) ++ (O_small ++ E_small)).Perm ((O_big ++ O_small) ++ (E_big ++ E_small)):=by
       simp only [append_assoc];exact List.Perm.append_left O_big (List.perm_append_comm_assoc E_big O_small E_small)
     have p2 : ((O_big ++ O_small) ++ (E_big ++ E_small)).Perm ((O_small ++ O_big) ++ (E_small ++ E_big)) :=
       List.Perm.append perm_append_comm perm_append_comm
     rw [hO_eq,hE_eq] at p2;exact p1.trans p2
   have hC2 : ∀ x ∈ C,2≤ x:=by
     intro x hx;rcases mem_append.mp hx with h1 | h2
     · have:=hObig3 x h1;omega
     · exact (hE_ev x (mem_of_mem_drop h2)).2
   have hQ1 : ∀ x ∈ Q,1≤ x:=by
     intro x hx;rcases mem_append.mp hx with h1 | h2
     · exact hO_pos1 x (mem_of_mem_take h1)
     · exact hE_pos1 x (mem_of_mem_take h2)
   have hOb_wt : h≤ (O_big.map (fun x => (x - 1) / 2)).sum:=by
     have h1:=_ab (L:=O_big) (m:=1) (fun x hx => by have:=hObig3 x hx;omega)
     rw [hOb_len,mul_one] at h1;exact h1
   have hO_wt_split : (O_small.map (fun x => (x - 1) / 2)).sum +
       (O_big.map (fun x => (x - 1) / 2)).sum=(O.map (fun x => (x - 1) / 2)).sum:=by
     rw [← sum_append,← map_append,hO_eq]
   have hE_wt_split : (E_small.map (fun x => (x - 1) / 2)).sum +
       (E_big.map (fun x => (x - 1) / 2)).sum=(E.map (fun x => (x - 1) / 2)).sum:=by
     rw [← sum_append,← map_append,hE_eq]
   have hQ_wt : (Q.map (fun x => (x - 1) / 2)).sum≤ s:=by
     simp only [Q,map_append,sum_append];omega
   have hC_odd : (C.filter (fun x => decide (Odd x))).length=h:=by
     have h1 : (O_big.filter (fun x => decide (Odd x))).length=h:=by
       rw [filter_eq_self.mpr (fun x hx => decide_eq_true (hO_odd x (mem_of_mem_drop hx))),hOb_len]
     have h2 : (E_big.filter (fun x => decide (Odd x))).length=0:=by
       rw [length_eq_zero_iff,filter_eq_nil_iff];intro x hx;simp [Nat.not_odd_iff_even.mpr (hE_ev x (mem_of_mem_drop hx)).1]
     simp [C,List.filter_append,h1,h2]
   have hQ_odd_cnt : (Q.filter (fun x => decide (Odd x))).length=h:=by
     have h1 : (O_small.filter (fun x => decide (Odd x))).length=h:=by
       rw [filter_eq_self.mpr (fun x hx => decide_eq_true (hO_odd x (mem_of_mem_take hx))),hOs_len]
     have h2 : (E_small.filter (fun x => decide (Odd x))).length=0:=by
       rw [length_eq_zero_iff,filter_eq_nil_iff];intro x hx;simp [Nat.not_odd_iff_even.mpr (hE_ev x (mem_of_mem_take hx)).1]
     simp [Q,List.filter_append,h1,h2]
   have hsum_CQ : C.sum+([] : List ℕ).sum+Q.sum=p₂ + q₂ + s:=by
     have:=hperm.sum_eq;simp only [sum_append,sum_nil] at this ⊢;omega
   have hcard_CQ : 2 * (C.length+([] : List ℕ).length+Q.length)+s=p₂ + q₂ := by
     simp only [List.length_nil];omega
   refine ⟨C,Q,hperm,?_⟩
   exact _a5 (by intro hc;rw [hc] at hC_len;simp at hC_len;omega)
     hC2 (by simp) hQ1 (fun h => absurd rfl h)
     (fun _ => by
       have hpos : 0 < (Q.filter (fun x => decide (Odd x))).length:=by omega
       rcases List.exists_mem_of_length_pos hpos with ⟨x,hx⟩
       exact ⟨x,(List.mem_filter.mp hx).1,of_decide_eq_true (List.mem_filter.mp hx).2⟩)
     (by simp [hC_len]) (by omega) (by simp [hC_odd,hQ_odd_cnt]) hcard_CQ hsum_CQ
 ·
   set O_pref:=O.take (O.length - p₂);set C:=O.drop (O.length - p₂);set Q:=O_pref ++ E;have hO_eq : O_pref ++ C=O:=take_append_drop (O.length - p₂) O
   have hOp_len : O_pref.length=O.length - p₂ := by simp [O_pref]
   have hC_len : C.length=p₂ := by simp [C];omega
   have hQ_len : Q.length=O.length - p₂ + E.length:=by simp [Q,hOp_len]
   have hperm : (C ++ Q).Perm (O ++ E):=by
     have p1 : (C ++ (O_pref ++ E)).Perm ((C ++ O_pref) ++ E):=by rw [append_assoc]
     have p2 : ((C ++ O_pref) ++ E).Perm ((O_pref ++ C) ++ E) :=
       List.Perm.append_right E perm_append_comm
     rw [hO_eq] at p2;exact p1.trans p2
   have hC_sub_big : ∀ x ∈ C,x ∈ O.drop h:=by
     intro x hx
     have hdrop : C=(O.drop h).drop (h - p₂):=by
       simp only [C,List.drop_drop];congr 1;omega
     rw [hdrop] at hx;exact mem_of_mem_drop hx
   have hC2 : ∀ x ∈ C,2≤ x:=fun x hx => by have:=hObig3 x (hC_sub_big x hx);omega
   have hQ1 : ∀ x ∈ Q,1≤ x:=by
     intro x hx;rcases mem_append.mp hx with h1 | h2
     · exact hO_pos1 x (mem_of_mem_take h1)
     · exact hE_pos1 x h2
   have hC_wt : p₂ ≤ (C.map (fun x => (x - 1) / 2)).sum:=by
     have h1:=_ab (L:=C) (m:=1)
       (fun x hx => by have:=hObig3 x (hC_sub_big x hx);omega)
     rw [hC_len,mul_one] at h1;exact h1
   have hO_wt_split : (O_pref.map (fun x => (x - 1) / 2)).sum +
       (C.map (fun x => (x - 1) / 2)).sum=(O.map (fun x => (x - 1) / 2)).sum:=by
     rw [← sum_append,← map_append,hO_eq]
   have hQ_wt_ge : h - p₂ ≤ (Q.map (fun x => (x - 1) / 2)).sum:=by
     have hsplit : O_pref=O.take h ++ (O.drop h).take (h - p₂):=by
       have h1:=take_append_drop h O_pref
       have h2 : O_pref.take h=O.take h:=by
         simp only [O_pref,List.take_take];congr 1;omega
       have h3 : O_pref.drop h=(O.drop h).take (h - p₂):=by
         simp only [O_pref,List.drop_take];congr 1;omega
       rw [← h1,h2,h3]
     have hmid_len : ((O.drop h).take (h - p₂)).length=h - p₂ := by simp;omega
     have hmid_wt : h - p₂ ≤ (((O.drop h).take (h - p₂)).map (fun x => (x - 1) / 2)).sum:=by
       have h1:=_ab (L:=(O.drop h).take (h - p₂)) (m:=1)
         (fun x hx => by have:=hObig3 x (mem_of_mem_take hx);omega)
       rw [hmid_len,mul_one] at h1;exact h1
     simp only [Q,hsplit,map_append,sum_append];omega
   have hQ_wt_id:=_Z hQ1
   have hQ_fe : (Q.filter (fun x => decide (Even x))).length=E.length:=by
     have h1 : (O_pref.filter (fun x => decide (Even x))).length=0:=by
       rw [length_eq_zero_iff,filter_eq_nil_iff];intro x hx;simp [Nat.not_even_iff_odd.mpr (hO_odd x (mem_of_mem_take hx))]
     simp [Q,List.filter_append,h1,hE_fe]
   have hC_odd : (C.filter (fun x => decide (Odd x))).length=p₂ := by
     rw [filter_eq_self.mpr (fun x hx => decide_eq_true (hO_odd x (mem_of_mem_drop hx))),hC_len]
   have hQ_wt_sum : (Q.map (fun x => (x - 1) / 2)).sum =
       (O_pref.map (fun x => (x - 1) / 2)).sum+(E.map (fun x => (x - 1) / 2)).sum:=by
     simp [Q,map_append,sum_append]
   have hsum_CQ : C.sum+([] : List ℕ).sum+Q.sum=p₂ + q₂ + s:=by
     have:=hperm.sum_eq;simp only [sum_append,sum_nil] at this ⊢;omega
   set dpQ:=E.length+2 * (h - p₂);refine ⟨C,Q,hperm,?_⟩
   exact _bJ (lp:=0) (lq:=s) (dpP:=0) (dpQ:=dpQ)
     (by intro hc;rw [hc] at hC_len;simp at hC_len;omega)
     hC2 (by simp) hQ1 (by omega) (by simp [hC_len]) (by omega)
     (fun _ => rfl) (fun h => absurd rfl h)
     (fun h => by rw [h] at hQ_len;simp at hQ_len;omega) (fun _ => by omega)
     (by simp) (by simp) ⟨0,by simp⟩ (by simp)
     (by omega) (by omega)
     ⟨(Q.map (fun x => (x - 1) / 2)).sum - (h - p₂),by omega⟩
     (by omega) (by simp [hC_odd];omega) hsum_CQ

private lemma _ao {α : Type*} [DecidableEq α] {t : α} {L : List α} (ht : t ∈ L) :
   ∃ L',L.Perm (t :: L') :=
 ⟨L.erase t,List.perm_cons_erase ht⟩

private lemma _N {d₂ p₂ q₂ s w : ℕ} {C P Q : List ℕ} {b : Multiset ℕ}
   (hw : 2≤ w)
   (hmem : w - 1 ∈ C∨w - 1 ∈ Q)
   (hb_eq : (((C ++ P ++ Q : List ℕ) : Multiset ℕ))=(w - 1)::ₘb.erase w)
   (hw_mem : w ∈ b)
   (h : _f d₂ p₂ q₂ s C P Q) :
   ∃ x y z : Perm (Fin (d₂ + 1)),
     fullCycleType x=p₂ ::ₘ (q₂ + 1)::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b ∧
     fullCycleType z=1::ₘMultiset.replicate (d₂ / 2) 2 ∧
     x * y * z=1∧Transitive x y z:=by
 rcases hmem with hC | hQ
 · rcases _ao hC with ⟨C',hCperm⟩;have h1:=(h.perm hCperm (List.Perm.refl _) (List.Perm.refl _)).swap_pq;rcases h1.finish_black_leaf_P with ⟨x,y,z,hx,hy,hz,hxyz,htr⟩;refine ⟨x,y,z,?_,?_,hz,hxyz,htr⟩
   · rw [hx,cons_swap]
   · rw [hy]
     have hperm_all : ((w - 1) :: (C' ++ Q ++ P)).Perm (C ++ P ++ Q):=by
       have p1 : ((w - 1) :: (C' ++ Q ++ P)).Perm ((w - 1) :: (C' ++ P ++ Q)):=by
         apply List.Perm.cons;simp only [append_assoc];exact List.Perm.append_left C' perm_append_comm
       exact p1.trans (by simpa [cons_append] using (hCperm.symm.append_right P).append_right Q)
     have hm : ((((w - 1) :: (C' ++ Q ++ P) : List ℕ) : Multiset ℕ))=(w - 1)::ₘb.erase w:=by
       rw [coe_eq_coe.mpr hperm_all];exact hb_eq
     simp only [cons_append,_o] at hm ⊢
     have htail : (((C' ++ Q ++ P : List ℕ) : Multiset ℕ))=b.erase w:=by
       have:=congrArg (·.erase (w - 1)) hm;simpa only [erase_cons_head] using this
     rw [htail,show w - 1+1=w by omega,cons_erase hw_mem]
 · rcases _ao hQ with ⟨Q',hQperm⟩;have h1:=(h.perm (List.Perm.refl _) (List.Perm.refl _) hQperm).swap_pq;rcases h1.finish_black_leaf_inP with ⟨x,y,z,hx,hy,hz,hxyz,htr⟩;refine ⟨x,y,z,?_,?_,hz,hxyz,htr⟩
   · rw [hx,cons_swap]
   · rw [hy]
     have hperm_all : (C ++ ((w - 1) :: Q') ++ P).Perm (C ++ P ++ Q):=by
       have p1 : (C ++ ((w - 1) :: Q') ++ P).Perm (C ++ P ++ ((w - 1) :: Q')):=by
         simp only [append_assoc];exact List.Perm.append_left C perm_append_comm
       exact p1.trans (List.Perm.append_left (C ++ P) hQperm.symm)
     have hm : ((C ++ ((w - 1) :: Q') ++ P : List ℕ) : Multiset ℕ)=(w - 1)::ₘb.erase w:=by
       rw [coe_eq_coe.mpr hperm_all];exact hb_eq
     simp only [← coe_add,_o] at hm ⊢
     have htail : (C : Multiset ℕ)+(Q' : Multiset ℕ)+(P : Multiset ℕ)=b.erase w:=by
       have hm' : (w - 1)::ₘ((C : Multiset ℕ)+(Q' : Multiset ℕ)+(P : Multiset ℕ)) =
           (w - 1)::ₘb.erase w:=by
         rw [← hm];simp only [← singleton_add];abel
       have:=congrArg (·.erase (w - 1)) hm';simpa only [erase_cons_head] using this
     have hgoal : (C : Multiset ℕ)+((w - 1+1)::ₘ(Q' : Multiset ℕ))+(P : Multiset ℕ) =
         w::ₘ((C : Multiset ℕ)+(Q' : Multiset ℕ)+(P : Multiset ℕ)):=by
       rw [show w - 1+1=w by omega];simp only [← singleton_add];abel
     rw [hgoal,htail,cons_erase hw_mem]

private lemma _aX {d₂ p₂ q₂ s w : ℕ} {C P Q : List ℕ} {b : Multiset ℕ}
   (hw : 2≤ w) (hC : w - 1 ∈ C)
   (hb_eq : (((C ++ P ++ Q : List ℕ) : Multiset ℕ))=(w - 1)::ₘb.erase w)
   (hw_mem : w ∈ b)
   (h : _f d₂ p₂ q₂ s C P Q) :
   ∃ x y z : Perm (Fin (d₂ + 1)),
     fullCycleType x=(p₂ + 1)::ₘq₂ ::ₘ Multiset.replicate s 1 ∧
     fullCycleType y=b ∧
     fullCycleType z=1::ₘMultiset.replicate (d₂ / 2) 2 ∧
     x * y * z=1∧Transitive x y z:=by
 rcases _ao hC with ⟨C',hCperm⟩;have h1:=h.perm hCperm (List.Perm.refl _) (List.Perm.refl _);rcases h1.finish_black_leaf_P with ⟨x,y,z,hx,hy,hz,hxyz,htr⟩;refine ⟨x,y,z,hx,?_,hz,hxyz,htr⟩;rw [hy]
 have hperm_all : ((w - 1) :: (C' ++ P ++ Q)).Perm (C ++ P ++ Q):=by
   simpa [cons_append] using (hCperm.symm.append_right P).append_right Q
 have hm : ((((w - 1) :: (C' ++ P ++ Q) : List ℕ) : Multiset ℕ))=(w - 1)::ₘb.erase w:=by
   rw [coe_eq_coe.mpr hperm_all];exact hb_eq
 simp only [cons_append,_o] at hm ⊢
 have htail : (((C' ++ P ++ Q : List ℕ) : Multiset ℕ))=b.erase w:=by
   have:=congrArg (·.erase (w - 1)) hm;simpa only [erase_cons_head] using this
 rw [htail,show w - 1+1=w by omega,cons_erase hw_mem]

private lemma _bw {L : List ℕ} {A B : ℕ}
   (hAB : A≤ B) (hA1 : 1≤ A) (hhi : A≤ (L.map (fun x => (x - 1) / 2)).sum+2 * L.length)
   (hstep : ∀ i (hi : i < L.length),(L[i] - 1) / 2≤ B - A) :
   ∃ ep≤ L.length,
     (A≤ ((L.take ep).map (fun x => (x - 1) / 2)).sum+2 * ep ∧
       ((L.take ep).map (fun x => (x - 1) / 2)).sum+2 * ep≤ B) ∨
     (A - 1≤ ((L.take ep).map (fun x => (x - 1) / 2)).sum+2 * ep ∧
       ((L.take ep).map (fun x => (x - 1) / 2)).sum+2 * ep≤ B - 1):=by
 let g : ℕ → ℕ := fun k => ((L.take k).map (fun x => (x - 1) / 2)).sum+2 * k
 have hg_step : ∀ k (hk : k < L.length),g (k+1)=g k+(L[k] - 1) / 2+2:=by
   intro k hk
   simp only [g,List.take_succ_eq_append_getElem hk,map_append,sum_append,
     List.map_singleton,List.sum_singleton]
   omega
 by_cases h0 : A - 1≤ 0
 · refine ⟨0,Nat.zero_le _,Or.inr ⟨h0,by simp⟩⟩
 · have hg0 : g 0 < A - 1:=by simp [g];omega
   rcases _bm (P:=fun k => g k < A - 1) (Nat.zero_le L.length) hg0 with
     ⟨k,_,hk_le,hgk,hk_max⟩
   have hkl : k < L.length:=by
     by_contra hge
     have hkeq : k=L.length:=by omega
     subst hkeq
     have : g L.length=(L.map (fun x => (x - 1) / 2)).sum+2 * L.length:=by
       simp only [g,List.take_length]
     omega
   have hnext_ge : A - 1≤ g (k+1):=by
     have:=hk_max hkl;omega
   have hnext_le : g (k+1)≤ B:=by
     rw [hg_step k hkl];have hs:=hstep k hkl;omega
   refine ⟨k+1,by omega,?_⟩
   by_cases hle : g (k+1)≤ B - 1
   · exact Or.inr ⟨hnext_ge,hle⟩
   · exact Or.inl ⟨by change A≤ g (k+1);omega,hnext_le⟩

private lemma _bj {b : Multiset ℕ} (hb23 : ∀ x ∈ b,x=2∨x=3) :
   b.sum=2 * b.card+b.count 3 ∧
   b.count 2+b.count 3=b.card ∧
   (b.filter Odd).card=b.count 3:=by
 induction b using Multiset.induction with
 | empty => simp
 | cons a t ih =>
   rcases ih (fun x hx => hb23 x (Multiset.mem_cons_of_mem hx)) with ⟨h1,h2,h3⟩;rw [Multiset.sum_cons,card_cons,Multiset.count_cons,Multiset.count_cons];rcases hb23 a (mem_cons_self a t) with rfl | rfl
   · rw [Multiset.filter_cons_of_neg t (by decide)];simp;omega
   · rw [Multiset.filter_cons_of_pos t ⟨1,rfl⟩,card_cons];simp;omega

private lemma _bg {p₂ q₂ s ep : ℕ} {O E : List ℕ}
   (hO_odd : ∀ x ∈ O,Odd x) (hO_ge3 : ∀ x ∈ O,3≤ x)
   (hO_even : Even O.length) (hO_pos : 2≤ O.length)
   (hE_ev : ∀ x ∈ E,Even x∧2≤ x)
   (hep : ep≤ O.length / 2)
   (hcard : 2 * (O.length+E.length)+s=p₂ + q₂)
   (hsum : O.sum+E.sum=p₂ + q₂ + s)
   (hP_wt : (((O.take (O.length / 2)).take ep).map (fun x => (x - 1) / 2)).sum +
     (O.length / 2+E.length)+2 * ep≤ p₂)
   (hQ_wt : (((O.take (O.length / 2)).drop ep).map (fun x => (x - 1) / 2)).sum +
     (O.length / 2+E.length)+2 * (O.length / 2 - ep)≤ q₂) :
   _f (p₂ + q₂ + s) p₂ q₂ s (O.drop (O.length / 2) ++ E)
     ((O.take (O.length / 2)).take ep) ((O.take (O.length / 2)).drop ep):=by
 set h:=O.length / 2
 have hO_div : 2 * h=O.length:=by rcases hO_even with ⟨m,hm⟩;omega
 set O_small:=O.take h;set O_big:=O.drop h;set C:=O_big ++ E;set P:=O_small.take ep;set Q:=O_small.drop ep
 have hOs_len : O_small.length=h:=by simp [O_small];omega
 have hOb_len : O_big.length=h:=by simp [O_big];omega
 have hC_len : C.length=h+E.length:=by simp [C,hOb_len]
 have hP_len : P.length=ep:=by simp [P,hOs_len];omega
 have hQ_len : Q.length=h - ep:=by simp [Q,hOs_len]
 have hO_eq : O_small ++ O_big=O:=take_append_drop h O
 have hperm : (C ++ P ++ Q).Perm (O ++ E):=by
   have h1 : C ++ P ++ Q=(O_big ++ E) ++ O_small:=by
     simp only [C,P,Q,append_assoc,take_append_drop]
   rw [h1]
   have p1 : ((O_big ++ E) ++ O_small).Perm ((O_big ++ O_small) ++ E):=by
     simp only [append_assoc];exact List.Perm.append_left O_big perm_append_comm
   have p2 : ((O_big ++ O_small) ++ E).Perm ((O_small ++ O_big) ++ E) :=
     List.Perm.append_right E perm_append_comm
   rw [hO_eq] at p2;exact p1.trans p2
 have hC_odd : (C.filter (fun x => decide (Odd x))).length=h:=by
   have h1 : (O_big.filter (fun x => decide (Odd x))).length=h:=by
     rw [filter_eq_self.mpr (fun x hx => decide_eq_true (hO_odd x (mem_of_mem_drop hx))),hOb_len]
   have h2 : (E.filter (fun x => decide (Odd x))).length=0:=by
     rw [length_eq_zero_iff,filter_eq_nil_iff];intro x hx;simp [Nat.not_odd_iff_even.mpr (hE_ev x hx).1]
   simp [C,List.filter_append,h1,h2]
 have hPo : (P.filter (fun x => decide (Odd x))).length=ep:=by
   rw [filter_eq_self.mpr (fun x hx => decide_eq_true (hO_odd x (mem_of_mem_take (mem_of_mem_take hx)))),hP_len]
 have hQo : (Q.filter (fun x => decide (Odd x))).length=h - ep:=by
   rw [filter_eq_self.mpr (fun x hx => decide_eq_true (hO_odd x (mem_of_mem_take (mem_of_mem_drop hx)))),hQ_len]
 exact _a5 (by intro hc;rw [hc] at hC_len;simp at hC_len;omega)
   (fun x hx => by
     rcases mem_append.mp hx with h1 | h2
     · have:=hO_ge3 x (mem_of_mem_drop h1);omega
     · exact (hE_ev x h2).2)
   (fun x hx => by have:=hO_ge3 x (mem_of_mem_take (mem_of_mem_take hx));omega)
   (fun x hx => by have:=hO_ge3 x (mem_of_mem_take (mem_of_mem_drop hx));omega)
   (fun hne => by
     rcases List.exists_cons_of_ne_nil hne with ⟨x,xs,hxeq⟩
     have hx : x ∈ P:=by simp [hxeq]
     exact ⟨x,hx,hO_odd x (mem_of_mem_take (mem_of_mem_take hx))⟩)
   (fun hne => by
     rcases List.exists_cons_of_ne_nil hne with ⟨x,xs,hxeq⟩
     have hx : x ∈ Q:=by simp [hxeq]
     exact ⟨x,hx,hO_odd x (mem_of_mem_take (mem_of_mem_drop hx))⟩)
   (by rw [hC_len,hP_len];exact hP_wt)
   (by rw [hC_len,hQ_len];exact hQ_wt)
   (by omega)
   (by rw [hC_len,hP_len,hQ_len];omega)
   (by have:=hperm.sum_eq;simp only [sum_append] at this ⊢;omega)

private lemma _b7 {d p q s k w ep : ℕ} {b : Multiset ℕ} {O E : List ℕ}
   (hd : d=2 * k+1) (hp3 : 3≤ p) (hpq : p≤ q) (hd_eq : p+q+s=d)
   (hnb_eq : 2 * b.card+s=p+q - 1)
   (hw_mem : w ∈ b) (hw3 : 3≤ w)
   (hO_odd : ∀ x ∈ O,Odd x) (hO_ge3 : ∀ x ∈ O,3≤ x)
   (hO_even : Even O.length) (hO_pos : 2≤ O.length)
   (hE_ev : ∀ x ∈ E,Even x∧2≤ x) (hOE_len : O.length+E.length=b.card)
   (hOE_sum : O.sum+E.sum=p+(q - 1)+s)
   (hOE_coe : (((O ++ E : List ℕ) : Multiset ℕ))=(w - 1)::ₘb.erase w)
   (hwm1_in_E : w - 1 ∈ E) (hep : ep≤ O.length / 2)
   (hP : (((O.take (O.length / 2)).take ep).map (fun x => (x - 1) / 2)).sum +
     (O.length / 2+E.length)+2 * ep≤ p)
   (hQ : (((O.take (O.length / 2)).drop ep).map (fun x => (x - 1) / 2)).sum +
     (O.length / 2+E.length)+2 * (O.length / 2 - ep)≤ q - 1) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=1::ₘMultiset.replicate k 2 ∧
     x * y * z=1∧Transitive x y z:=by
 have hO_eq : O.take (O.length / 2) ++ O.drop (O.length / 2)=O:=take_append_drop _ O
 have hperm : ((O.drop (O.length / 2) ++ E) ++ (O.take (O.length / 2)).take ep ++
     (O.take (O.length / 2)).drop ep).Perm (O ++ E):=by
   have h1 : (O.drop (O.length / 2) ++ E) ++ (O.take (O.length / 2)).take ep ++
       (O.take (O.length / 2)).drop ep=(O.drop (O.length / 2) ++ E) ++ O.take (O.length / 2):=by
     simp only [append_assoc,take_append_drop]
   rw [h1]
   have p1 : ((O.drop (O.length / 2) ++ E) ++ O.take (O.length / 2)).Perm
       ((O.drop (O.length / 2) ++ O.take (O.length / 2)) ++ E):=by
     simp only [append_assoc];exact List.Perm.append_left _ perm_append_comm
   have p2 : ((O.drop (O.length / 2) ++ O.take (O.length / 2)) ++ E).Perm
       ((O.take (O.length / 2) ++ O.drop (O.length / 2)) ++ E) :=
     List.Perm.append_right E perm_append_comm
   rw [hO_eq] at p2;exact p1.trans p2
 have hC2:=_bg (s:=s) hO_odd hO_ge3 hO_even hO_pos hE_ev hep
   (by omega) hOE_sum hP hQ
 have hres:=_N (by omega)
   (Or.inl (List.mem_append_right _ hwm1_in_E))
   (by rw [coe_eq_coe.mpr hperm];exact hOE_coe) hw_mem hC2
 rcases hres with ⟨x,y,z,hx,hy,hz,hxyz,htr⟩
 refine _D (by omega) ⟨x,y,z,?_,hy,?_,hxyz,htr⟩
 · rw [hx,show q - 1+1=q by omega]
 · rw [hz,show (p+(q - 1)+s) / 2=k by omega]

private lemma _bB {d p q s k w ep : ℕ} {b : Multiset ℕ} {O E : List ℕ}
   (hd : d=2 * k+1) (hp3 : 3≤ p) (hpq : p≤ q) (hd_eq : p+q+s=d)
   (hnb_eq : 2 * b.card+s=p+q - 1)
   (hw_mem : w ∈ b) (hw3 : 3≤ w)
   (hO_odd : ∀ x ∈ O,Odd x) (hO_ge3 : ∀ x ∈ O,3≤ x)
   (hO_even : Even O.length) (hO_pos : 2≤ O.length)
   (hE_ev : ∀ x ∈ E,Even x∧2≤ x) (hOE_len : O.length+E.length=b.card)
   (hOE_sum : O.sum+E.sum=p+(q - 1)+s)
   (hOE_coe : (((O ++ E : List ℕ) : Multiset ℕ))=(w - 1)::ₘb.erase w)
   (hwm1_in_E : w - 1 ∈ E) (hep : ep≤ O.length / 2)
   (hP : (((O.take (O.length / 2)).take ep).map (fun x => (x - 1) / 2)).sum +
     (O.length / 2+E.length)+2 * ep≤ p - 1)
   (hQ : (((O.take (O.length / 2)).drop ep).map (fun x => (x - 1) / 2)).sum +
     (O.length / 2+E.length)+2 * (O.length / 2 - ep)≤ q) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=1::ₘMultiset.replicate k 2 ∧
     x * y * z=1∧Transitive x y z:=by
 have hO_eq : O.take (O.length / 2) ++ O.drop (O.length / 2)=O:=take_append_drop _ O
 have hperm : ((O.drop (O.length / 2) ++ E) ++ (O.take (O.length / 2)).take ep ++
     (O.take (O.length / 2)).drop ep).Perm (O ++ E):=by
   have h1 : (O.drop (O.length / 2) ++ E) ++ (O.take (O.length / 2)).take ep ++
       (O.take (O.length / 2)).drop ep=(O.drop (O.length / 2) ++ E) ++ O.take (O.length / 2):=by
     simp only [append_assoc,take_append_drop]
   rw [h1]
   have p1 : ((O.drop (O.length / 2) ++ E) ++ O.take (O.length / 2)).Perm
       ((O.drop (O.length / 2) ++ O.take (O.length / 2)) ++ E):=by
     simp only [append_assoc];exact List.Perm.append_left _ perm_append_comm
   have p2 : ((O.drop (O.length / 2) ++ O.take (O.length / 2)) ++ E).Perm
       ((O.take (O.length / 2) ++ O.drop (O.length / 2)) ++ E) :=
     List.Perm.append_right E perm_append_comm
   rw [hO_eq] at p2;exact p1.trans p2
 have hC2:=_bg (s:=s) hO_odd hO_ge3 hO_even hO_pos hE_ev hep
   (by omega) (by omega) hP hQ
 have hres:=_aX (by omega)
   (List.mem_append_right _ hwm1_in_E)
   (by rw [coe_eq_coe.mpr hperm];exact hOE_coe) hw_mem hC2
 rcases hres with ⟨x,y,z,hx,hy,hz,hxyz,htr⟩
 refine _D (by omega) ⟨x,y,z,?_,hy,?_,hxyz,htr⟩
 · rw [hx,show p - 1+1=p by omega]
 · rw [hz,show ((p - 1)+q+s) / 2=k by omega]

private lemma _b3 {d p q s k w : ℕ} {b : Multiset ℕ} {O E : List ℕ}
   (hd : d=2 * k+1) (hb : Branch d b)
   (hp3 : 3≤ p) (hpq : p≤ q) (hs2 : 2≤ s) (hd_eq : p+q+s=d)
   (hnb_eq : 2 * b.card+s=p+q - 1) (hb2 : ∀ x ∈ b,2≤ x)
   (hspec : ¬ ((∀ x ∈ b,x=2∨x=3)∧(b.card - (s+1) < p) ∧
     (p - (b.card - (s+1))) % 3=0))
   (hw_mem : w ∈ b) (hw3 : 3≤ w)
   (hO_odd : ∀ x ∈ O,Odd x) (hO_ge3 : ∀ x ∈ O,3≤ x)
   (hO_even : Even O.length) (hO_pos : 2≤ O.length)
   (hO_len : O.length=(b.filter Odd).card - 1)
   (hO_le_w : ∀ x ∈ O,x≤ w)
   (hE_ev : ∀ x ∈ E,Even x∧2≤ x) (hOE_len : O.length+E.length=b.card)
   (hOE_sum : O.sum+E.sum=p+(q - 1)+s)
   (hOE_coe : (((O ++ E : List ℕ) : Multiset ℕ))=(w - 1)::ₘb.erase w)
   (hwm1_in_E : w - 1 ∈ E) (hr_lt : O.length / 2+E.length < p)
   (htot_eq : ((O.take (O.length / 2)).map (fun x => (x - 1) / 2)).sum=s)
   (hE_wt0 : (E.map (fun y => (y - 1) / 2)).sum=0) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b ∧
     fullCycleType z=1::ₘMultiset.replicate k 2 ∧
     x * y * z=1∧Transitive x y z:=by
 set h:=O.length / 2
 have hO_div : 2 * h=O.length:=by rcases hO_even with ⟨m,hm⟩;omega
 set O_small:=O.take h;set r:=h+E.length
 have hOs_len : O_small.length=h:=by simp [O_small];omega
 have hw_eq3 : w=3:=by
   have hmem_m : ((w - 1) - 1) / 2 ∈ E.map (fun y => (y - 1) / 2) :=
     List.mem_map.mpr ⟨w - 1,hwm1_in_E,rfl⟩
   have hle0:=List.le_sum_of_mem hmem_m;omega
 have hall23 : ∀ x ∈ b,x=2∨x=3:=by
   intro x hx
   by_cases hxw : x=w
   · omega
   · have hx_coe : x ∈ (w - 1)::ₘb.erase w :=
       Multiset.mem_cons_of_mem ((mem_erase_of_ne hxw).mpr hx)
     rw [← hOE_coe,Multiset.mem_coe] at hx_coe;rcases mem_append.mp hx_coe with hxO | hxE
     · have hx3:=hO_ge3 x hxO;have hxle:=hO_le_w x hxO;omega
     · have hmem_m : (x - 1) / 2 ∈ E.map (fun y => (y - 1) / 2) :=
         List.mem_map.mpr ⟨x,hxE,rfl⟩
       have hle0:=List.le_sum_of_mem hmem_m;have h2:=hb2 x hx;omega
 rcases _bj hall23 with ⟨hsum_23,_,hodd_23⟩
 have hcnt3 : b.count 3=2 * s+1:=by rw [hb.2.1] at hsum_23;omega
 have hho_eq : h=s:=by omega
 have hmod_ne : (p - (b.card - (s+1))) % 3≠ 0:=by
   intro hm;exact hspec ⟨hall23,by omega,hm⟩
 have hOs_all3 : ∀ x ∈ O_small,x=3:=by
   intro x hx;have hxO : x ∈ O:=mem_of_mem_take hx;have hx3:=hO_ge3 x hxO;have hxle:=hO_le_w x hxO;omega
 have hwt_take : ∀ ep≤ h,((O_small.take ep).map (fun x => (x - 1) / 2)).sum=ep:=by
   intro ep hep
   have hlen : (O_small.take ep).length=ep:=by simp [hOs_len];omega
   have hmap : (O_small.take ep).map (fun x => (x - 1) / 2)=List.replicate ep 1:=by
     apply List.eq_replicate_iff.mpr
     refine ⟨by rw [List.length_map,hlen],fun y hy => ?_⟩
     rcases List.mem_map.mp hy with ⟨x,hx,rfl⟩;rw [hOs_all3 x (mem_of_mem_take hx)]
   rw [hmap];simp
 have hPQ_wt : ∀ ep,((O_small.take ep).map (fun x => (x - 1) / 2)).sum +
     ((O_small.drop ep).map (fun x => (x - 1) / 2)).sum=s:=by
   intro ep;rw [← sum_append,← map_append,take_append_drop];exact htot_eq
 have hpr_le : p - r≤ 3 * h:=by omega
 by_cases hpm : (p - r) % 3=0
 · set ep:=(p - r) / 3
   have hep_le : ep≤ h:=Nat.div_le_of_le_mul (by omega)
   have hP:=hwt_take ep hep_le
   have hQ : ((O_small.drop ep).map (fun x => (x - 1) / 2)).sum=s - ep:=by
     have:=hPQ_wt ep;rw [hP] at this;exact Nat.eq_sub_of_add_eq' this
   have h3ep : 3 * ep=p - r:=by
     have hdiv_arith : ∀ m : ℕ,m % 3=0→ 3 * (m / 3)=m:=fun _ _ => by omega
     exact hdiv_arith (p - r) hpm
   have hP_le : ep+r+2 * ep≤ p:=by
     clear hpm hmod_ne hspec hOE_coe hwt_take hPQ_wt hP hQ;omega
   have hQ_le : (s - ep)+r+2 * (h - ep)≤ q - 1:=by
     clear hpm hmod_ne hspec hOE_coe hwt_take hPQ_wt hP hQ;omega
   exact _b7 hd hp3 hpq hd_eq hnb_eq hw_mem hw3 hO_odd hO_ge3 hO_even hO_pos
     hE_ev hOE_len hOE_sum hOE_coe hwm1_in_E hep_le
     (by change ((O_small.take ep).map (fun x => (x - 1) / 2)).sum+r+2 * ep≤ p;rw [hP];exact hP_le)
     (by change ((O_small.drop ep).map (fun x => (x - 1) / 2)).sum+r+2 * (h - ep)≤ q - 1;rw [hQ];exact hQ_le)
 · have hrb : b.card - (s+1)=r - 1:=by omega
   rw [hrb] at hmod_ne
   have hpm1 : (p - 1 - r) % 3=0:=by
     have hmod_arith : ∀ a c : ℕ,1≤ c→ c < a →
         (a - (c - 1)) % 3≠ 0→ (a - c) % 3≠ 0→ (a - 1 - c) % 3=0:=by
       intro a c _ _ _ _;omega
     exact hmod_arith p r (by omega) hr_lt hmod_ne hpm
   set ep:=(p - 1 - r) / 3
   have hep_le : ep≤ h:=Nat.div_le_of_le_mul (by omega)
   have hP:=hwt_take ep hep_le
   have hQ : ((O_small.drop ep).map (fun x => (x - 1) / 2)).sum=s - ep:=by
     have:=hPQ_wt ep;rw [hP] at this;exact Nat.eq_sub_of_add_eq' this
   have h3ep : 3 * ep=p - 1 - r:=by
     have hdiv_arith : ∀ m : ℕ,m % 3=0→ 3 * (m / 3)=m:=fun _ _ => by omega
     exact hdiv_arith (p - 1 - r) hpm1
   have hP_le : ep+r+2 * ep≤ p - 1:=by
     clear hpm hpm1 hmod_ne hspec hOE_coe hwt_take hPQ_wt hP hQ;omega
   have hQ_le : (s - ep)+r+2 * (h - ep)≤ q:=by
     clear hpm hpm1 hmod_ne hspec hOE_coe hwt_take hPQ_wt hP hQ;omega
   exact _bB hd hp3 hpq hd_eq hnb_eq hw_mem hw3 hO_odd hO_ge3 hO_even hO_pos
     hE_ev hOE_len hOE_sum hOE_coe hwm1_in_E hep_le
     (by change ((O_small.take ep).map (fun x => (x - 1) / 2)).sum+r+2 * ep≤ p - 1;rw [hP];exact hP_le)
     (by change ((O_small.drop ep).map (fun x => (x - 1) / 2)).sum+r+2 * (h - ep)≤ q;rw [hQ];exact hQ_le)

private lemma _b6 {d p q s k w Δ : ℕ} {b : Multiset ℕ} {O E : List ℕ}
   (hd : d=2 * k+1) (hp3 : 3≤ p) (hpq : p≤ q) (hs2 : 2≤ s) (hd_eq : p+q+s=d)
   (hnb_eq : 2 * b.card+s=p+q - 1)
   (hw_mem : w ∈ b) (hw3 : 3≤ w)
   (hO_sort : O.Pairwise (· ≤ ·)) (hO_odd : ∀ x ∈ O,Odd x) (hO_ge3 : ∀ x ∈ O,3≤ x)
   (hO_even : Even O.length) (hO_pos : 2≤ O.length)
   (hO_le_w : ∀ x ∈ O,x≤ w)
   (hE_ev : ∀ x ∈ E,Even x∧2≤ x) (hOE_len : O.length+E.length=b.card)
   (hOE_sum : O.sum+E.sum=p+(q - 1)+s)
   (hOE_coe : (((O ++ E : List ℕ) : Multiset ℕ))=(w - 1)::ₘb.erase w)
   (hwm1_in_E : w - 1 ∈ E) (hr_lt : O.length / 2+E.length < p)
   (htot_le : ((O.take (O.length / 2)).map (fun x => (x - 1) / 2)).sum≤ s)
   (hΔ_def : Δ = s - ((O.take (O.length / 2)).map (fun x => (x - 1) / 2)).sum)
   (hΔ_eq : Δ = (((O.drop (O.length / 2)).map (fun x => (x - 1) / 2)).sum - O.length / 2) +
     (E.map (fun x => (x - 1) / 2)).sum)
   (hΔ1 : 1≤ Δ) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b ∧
     fullCycleType z=1::ₘMultiset.replicate k 2 ∧
     x * y * z=1∧Transitive x y z:=by
 set h:=O.length / 2
 have hO_div : 2 * h=O.length:=by rcases hO_even with ⟨m,hm⟩;omega
 set O_small:=O.take h;set O_big:=O.drop h;set r:=h+E.length;set tot_wt:=(O_small.map (fun x => (x - 1) / 2)).sum
 have hOs_len : O_small.length=h:=by simp [O_small];omega
 have hOb_len : O_big.length=h:=by simp [O_big];omega
 have hPQ_wt : ∀ ep,((O_small.take ep).map (fun x => (x - 1) / 2)).sum +
     ((O_small.drop ep).map (fun x => (x - 1) / 2)).sum=tot_wt:=by
   intro ep;rw [← sum_append,← map_append,take_append_drop]
 have hstep_wt : ∀ i (hi : i < O_small.length),(O_small[i] - 1) / 2≤ Δ := by
   intro i hi;set u:=(O_small[i] - 1) / 2;have hOsi_mem : O_small[i] ∈ O:=mem_of_mem_take (List.getElem_mem hi);have hOsi_le_w : O_small[i]≤ w:=hO_le_w _ hOsi_mem
   have hE_wt_ge : u - 1≤ (E.map (fun x => (x - 1) / 2)).sum:=by
     have hmem_m : ((w - 1) - 1) / 2 ∈ E.map (fun x => (x - 1) / 2) :=
       List.mem_map.mpr ⟨w - 1,hwm1_in_E,rfl⟩
     have hle_sum:=List.le_sum_of_mem hmem_m
     have : u - 1≤ ((w - 1) - 1) / 2:=by omega
     omega
   have hOb_ge_u : ∀ x ∈ O_big,u≤ (x - 1) / 2:=by
     intro x hx;rcases List.getElem_of_mem hx with ⟨j,hj,rfl⟩
     have hj_len : h+j < O.length:=by simp [O_big] at hj;omega
     have hi_lt : i < h+j:=by omega
     have hle:=_ad hO_sort (Nat.le_of_lt hi_lt) hj_len
     have hu_eq : u=(O[i]'(by omega) - 1) / 2:=by simp [u,O_small]
     have hdrop : O_big[j] = O[h+j]'hj_len:=List.getElem_drop;rw [hdrop,hu_eq];omega
   have hOb_sum_ge : h * u≤ (O_big.map (fun x => (x - 1) / 2)).sum:=by
     have:=_ab hOb_ge_u;rwa [hOb_len] at this
   have h1 : h * (u - 1)≤ (O_big.map (fun x => (x - 1) / 2)).sum - h:=by
     have hmul : h * (u - 1)+h=h * u:=by
       have hu1 : 1≤ u:=by have:=hO_ge3 _ hOsi_mem;omega
       rw [← Nat.mul_succ,show (u - 1).succ=u by omega]
     omega
   have hpos_h : 1≤ h:=by omega
   have h2 : u - 1≤ (O_big.map (fun x => (x - 1) / 2)).sum - h:=by
     have : 1 * (u - 1)≤ h * (u - 1):=Nat.mul_le_mul_right _ hpos_h;omega
   omega
 set B:=p - r
 by_cases hB_le_Δ : B≤ Δ
 · exact _b7 hd hp3 hpq hd_eq hnb_eq hw_mem hw3 hO_odd hO_ge3 hO_even hO_pos
     hE_ev hOE_len hOE_sum hOE_coe hwm1_in_E (Nat.zero_le _)
     (by simp only [List.take_zero,List.map_nil,sum_nil];change 0+r+2 * 0≤ p;omega)
     (by simp only [List.drop_zero];change tot_wt+r+2 * (h - 0)≤ q - 1;omega)
 · set A:=B - Δ
   have hhi : A≤ tot_wt+2 * O_small.length:=by rw [hOs_len];omega
   rcases _bw (L:=O_small) (A:=A) (B:=B)
       (by omega) (by omega) hhi (fun i hi => by have:=hstep_wt i hi;omega) with
     ⟨ep,hep_le,hwin1 | hwin2⟩
   · have hep : ep≤ h:=by omega
     have hPQ:=hPQ_wt ep
     exact _b7 hd hp3 hpq hd_eq hnb_eq hw_mem hw3 hO_odd hO_ge3 hO_even hO_pos
       hE_ev hOE_len hOE_sum hOE_coe hwm1_in_E hep
       (by change ((O_small.take ep).map (fun x => (x - 1) / 2)).sum+r+2 * ep≤ p;omega)
       (by change ((O_small.drop ep).map (fun x => (x - 1) / 2)).sum+r+2 * (h - ep)≤ q - 1;omega)
   · have hep : ep≤ h:=by omega
     have hPQ:=hPQ_wt ep
     exact _bB hd hp3 hpq hd_eq hnb_eq hw_mem hw3 hO_odd hO_ge3 hO_even hO_pos
       hE_ev hOE_len hOE_sum hOE_coe hwm1_in_E hep
       (by change ((O_small.take ep).map (fun x => (x - 1) / 2)).sum+r+2 * ep≤ p - 1;omega)
       (by change ((O_small.drop ep).map (fun x => (x - 1) / 2)).sum+r+2 * (h - ep)≤ q;omega)

private lemma _bs {d p q s k w : ℕ} {b : Multiset ℕ} {O E : List ℕ}
   (hd : d=2 * k+1) (hb : Branch d b)
   (hp3 : 3≤ p) (hpq : p≤ q) (hs2 : 2≤ s) (hd_eq : p+q+s=d)
   (hnb_eq : 2 * b.card+s=p+q - 1) (hb2 : ∀ x ∈ b,2≤ x)
   (hspec : ¬ ((∀ x ∈ b,x=2∨x=3)∧(b.card - (s+1) < p) ∧
     (p - (b.card - (s+1))) % 3=0))
   (hw_mem : w ∈ b) (hw_odd : Odd w) (hw3 : 3≤ w)
   (hw_max : ∀ y ∈ b.filter Odd,y≤ w)
   (hO_sort : O.Pairwise (· ≤ ·)) (hO_odd : ∀ x ∈ O,Odd x) (hO_ge3 : ∀ x ∈ O,3≤ x)
   (hO_even : Even O.length) (hO_pos : 2≤ O.length)
   (hO_len : O.length=(b.filter Odd).card - 1)
   (hE_ev : ∀ x ∈ E,Even x∧2≤ x) (hOE_len : O.length+E.length=b.card)
   (hOE_sum : O.sum+E.sum=p+(q - 1)+s)
   (hOE_coe : (((O ++ E : List ℕ) : Multiset ℕ))=(w - 1)::ₘb.erase w)
   (hwm1_in_E : w - 1 ∈ E) (hr_lt : O.length / 2+E.length < p) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b ∧
     fullCycleType z=1::ₘMultiset.replicate k 2 ∧
     x * y * z=1∧Transitive x y z:=by
 have hwm1_ev : Even (w - 1):=by rcases hw_odd with ⟨m,rfl⟩;exact ⟨m,by omega⟩
 set h:=O.length / 2
 have hO_div : 2 * h=O.length:=by rcases hO_even with ⟨m,hm⟩;omega
 have hOb_len : (O.drop h).length=h:=by simp;omega
 have hO_eq : O.take h ++ O.drop h=O:=take_append_drop h O
 have hO_pos1 : ∀ x ∈ O,1≤ x:=fun x hx => by have:=hO_ge3 x hx;omega
 have hE_pos1 : ∀ x ∈ E,1≤ x:=fun x hx => by have:=(hE_ev x hx).2;omega
 have hO_wt:=_Z hO_pos1;have hE_wt:=_Z hE_pos1
 have hO_fe : (O.filter (fun x => decide (Even x))).length=0:=by
   rw [length_eq_zero_iff,filter_eq_nil_iff];intro x hx;simp [Nat.not_even_iff_odd.mpr (hO_odd x hx)]
 have hE_fe : (E.filter (fun x => decide (Even x))).length=E.length:=by
   rw [filter_eq_self.mpr (fun x hx => decide_eq_true (hE_ev x hx).1)]
 have hwt_tot : (O.map (fun x => (x - 1) / 2)).sum +
     (E.map (fun x => (x - 1) / 2)).sum=s+h:=by omega
 have hO_wt_split : ((O.take h).map (fun x => (x - 1) / 2)).sum +
     ((O.drop h).map (fun x => (x - 1) / 2)).sum=(O.map (fun x => (x - 1) / 2)).sum:=by
   rw [← sum_append,← map_append,hO_eq]
 have hOb_wt_ge : h≤ ((O.drop h).map (fun x => (x - 1) / 2)).sum:=by
   have h1:=_ab (L:=O.drop h) (m:=1)
     (fun x hx => by have:=hO_ge3 x (mem_of_mem_drop hx);omega)
   rw [hOb_len,mul_one] at h1;exact h1
 have htot_le_s : ((O.take h).map (fun x => (x - 1) / 2)).sum≤ s:=by omega
 set Δ := s - ((O.take h).map (fun x => (x - 1) / 2)).sum
 have hΔ_eq : Δ = (((O.drop h).map (fun x => (x - 1) / 2)).sum - h) +
     (E.map (fun x => (x - 1) / 2)).sum:=by omega
 have hO_le_w : ∀ x ∈ O,x≤ w:=by
   intro x hx
   have hx_coe : x ∈ (((O ++ E : List ℕ) : Multiset ℕ)) :=
     Multiset.mem_coe.mpr (List.mem_append_left E hx)
   rw [hOE_coe] at hx_coe;rcases Multiset.mem_cons.mp hx_coe with rfl | hxer
   · exact absurd (hO_odd _ hx) (Nat.not_odd_iff_even.mpr hwm1_ev)
   · exact hw_max x (Multiset.mem_filter.mpr ⟨mem_of_mem_erase hxer,hO_odd x hx⟩)
 by_cases hΔ0 : Δ = 0
 · exact _b3 hd hb hp3 hpq hs2 hd_eq hnb_eq hb2 hspec
     hw_mem hw3 hO_odd hO_ge3 hO_even hO_pos hO_len hO_le_w
     hE_ev hOE_len hOE_sum hOE_coe hwm1_in_E hr_lt
     (by change ((O.take h).map (fun x => (x - 1) / 2)).sum=s;omega) (by omega)
 · exact _b6 (Δ := Δ) hd hp3 hpq hs2 hd_eq hnb_eq
     hw_mem hw3 hO_sort hO_odd hO_ge3 hO_even hO_pos hO_le_w
     hE_ev hOE_len hOE_sum hOE_coe hwm1_in_E hr_lt htot_le_s rfl hΔ_eq (by omega)

private lemma _br {d p q s k : ℕ} {b : Multiset ℕ}
   (hd : d=2 * k+1) (hb : Branch d b)
   (hp3 : 3≤ p) (hpq : p≤ q) (hs2 : 2≤ s) (hd_eq : p+q+s=d)
   (hnb_eq : 2 * b.card+s=p+q - 1) (hb4 : 4≤ b.card)
   (hb2 : ∀ x ∈ b,2≤ x) (ho1 : (b.filter Odd).card=1) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b ∧
     fullCycleType z=1::ₘMultiset.replicate k 2 ∧
     x * y * z=1∧Transitive x y z:=by
 have hev_ne : b.filter Even≠ 0:=by
   intro h0
   have htot : (b.filter Odd).card+(b.filter Even).card=b.card:=by
     have:=Multiset.filter_add_not Odd b
     have hnot : b.filter (fun x => ¬ Odd x)=b.filter Even:=by
       congr 1;funext x;exact propext Nat.not_odd_iff_even
     rw [hnot] at this;have hc:=congrArg Multiset.card this;simpa [card_add] using hc
   rw [h0,Multiset.card_zero] at htot;omega
 rcases _L hev_ne with ⟨w,hw_ev_mem,hw_min⟩;have hw_mem : w ∈ b:=(Multiset.mem_filter.mp hw_ev_mem).1;have hw_ev : Even w:=(Multiset.mem_filter.mp hw_ev_mem).2;have hw2 : 2≤ w:=hb2 w hw_mem
 have hodd_ne : b.filter Odd≠ 0:=by
   intro h0;rw [h0,Multiset.card_zero] at ho1;omega
 rcases exists_mem_of_ne_zero hodd_ne with ⟨v,hv_odd_mem⟩;have hv_mem : v ∈ b:=(Multiset.mem_filter.mp hv_odd_mem).1;have hv_odd : Odd v:=(Multiset.mem_filter.mp hv_odd_mem).2
 have hv3 : 3≤ v:=by have:=hb2 v hv_mem;rcases hv_odd with ⟨m,rfl⟩;omega
 have hw_ne_v : w≠ v:=fun h => by subst h;exact Nat.not_odd_iff_even.mpr hw_ev hv_odd
 have hv_mem_er : v ∈ b.erase w:=(mem_erase_of_ne hw_ne_v.symm).mpr hv_mem;set E_m:=(b.erase w).erase v;set E:=E_m.sort (· ≤ ·)
 have hE_ev : ∀ x ∈ E,Even x∧w≤ x:=by
   intro x hx;have hx' : x ∈ E_m:=(Multiset.mem_sort _).mp hx;have hx_er : x ∈ b.erase w:=mem_of_mem_erase hx';have hxb : x ∈ b:=mem_of_mem_erase hx_er
   have hx_ne_v : x≠ v:=by
     intro hxv;subst hxv
     have hcnt1 : b.count x=1:=by
       have h1 : (b.filter Odd).card=1:=ho1
       have hsub : Multiset.replicate (b.count x) x≤ b.filter Odd:=by
         rw [Multiset.le_iff_count];intro y
         by_cases hy : y=x
         · subst hy;simp [hv_odd]
         · simp [count_replicate,Ne.symm hy]
       have hle:=Multiset.card_le_card hsub;simp at hle;have hpos:=count_pos.mpr hv_mem;omega
     have hcnt_er : (b.erase w).count x=1:=by
       rw [Multiset.count_erase_of_ne hw_ne_v.symm];exact hcnt1
     have hcnt_e : E_m.count x=0:=by
       simp [E_m,count_erase_self,hcnt_er]
     have:=count_pos.mpr hx';omega
   have hxe : Even x:=by
     by_contra hno
     have hxo:=Nat.not_even_iff_odd.mp hno;have hx_in : x ∈ b.filter Odd:=Multiset.mem_filter.mpr ⟨hxb,hxo⟩
     have hle2 : 2≤ (b.filter Odd).card:=by
       have hmem2 : v ∈ (b.filter Odd).erase x :=
         (mem_erase_of_ne hx_ne_v.symm).mpr hv_odd_mem
       have h1:=card_erase_add_one hx_in
       have h2 : 1≤ ((b.filter Odd).erase x).card :=
         Multiset.card_pos.mpr (_y hmem2)
       omega
     omega
   exact ⟨hxe,hw_min x (Multiset.mem_filter.mpr ⟨hxb,hxe⟩)⟩
 have hE_ev2 : ∀ x ∈ E,Even x∧2≤ x:=fun x hx => ⟨(hE_ev x hx).1,by have:=(hE_ev x hx).2;omega⟩
 have hE_len : E.length=b.card - 2:=by
   have h1 : E.length=E_m.card:=length_sort _;have h2 : E_m.card+1=(b.erase w).card:=card_erase_add_one hv_mem_er;have h3:=card_erase_add_one hw_mem;omega
 have hb2_eq : ((([min (w - 1) v,max (w - 1) v] ++ E : List ℕ) : Multiset ℕ)) =
     (w - 1)::ₘb.erase w:=by
   have hEm_coe : (E : Multiset ℕ)=E_m:=E_m.sort_eq (· ≤ ·)
   have hpair : ([min (w - 1) v,max (w - 1) v] : Multiset ℕ)=(w - 1)::ₘ{v}:=by
     by_cases hle : w - 1≤ v
     · rw [min_eq_left hle,max_eq_right hle];rfl
     · rw [min_eq_right (le_of_not_ge hle),max_eq_left (le_of_not_ge hle)];exact cons_swap v (w - 1) 0
   rw [← coe_add,hEm_coe];change ([min (w - 1) v,max (w - 1) v] : Multiset ℕ)+E_m=(w - 1)::ₘb.erase w;rw [hpair];have hve : v::ₘE_m=b.erase w:=cons_erase hv_mem_er;rw [← hve];simp only [← singleton_add];abel
 have hO_odd : ∀ x ∈ ([min (w - 1) v,max (w - 1) v] : List ℕ),Odd x:=by
   have hwm1 : Odd (w - 1):=by rcases hw_ev with ⟨m,rfl⟩;exact ⟨m - 1,by omega⟩
   intro x hx;simp only [List.mem_cons,List.not_mem_nil,or_false] at hx;rcases hx with rfl | rfl
   · by_cases hle : w - 1≤ v
     · rw [min_eq_left hle];exact hwm1
     · rw [min_eq_right (le_of_not_ge hle)];exact hv_odd
   · by_cases hle : w - 1≤ v
     · rw [max_eq_right hle];exact hv_odd
     · rw [max_eq_left (le_of_not_ge hle)];exact hwm1
 have hObig3 : ∀ x ∈ ([min (w - 1) v,max (w - 1) v] : List ℕ).drop 1,3≤ x:=by
   intro x hx;simp only [List.drop_succ_cons,List.drop_zero,List.mem_singleton] at hx;subst hx;exact le_trans hv3 (le_max_right _ _)
 have hsum_OE : ([min (w - 1) v,max (w - 1) v] : List ℕ).sum+E.sum=p+(q - 1)+s:=by
   have h1:=congrArg Multiset.sum hb2_eq;rw [← coe_add,sum_add,sum_coe,sum_coe] at h1;have h2:=sum_erase hw_mem;rw [hb.2.1] at h2;rw [Multiset.sum_cons] at h1;omega
 by_cases hp_le : p≤ b.card - 1
 · rcases _aY (p₂ := p) (q₂ := q - 1) (s:=s)
       (O:=[min (w - 1) v,max (w - 1) v]) (E:=E)
       hO_odd ⟨1,rfl⟩ (by simp) (by simpa using hObig3) hE_ev2 (by simp [hE_len];omega) (by omega)
       (by simp [hE_len];omega) hsum_OE with ⟨C,Q,hperm,hC2⟩
   have hmem : w - 1 ∈ C∨w - 1 ∈ Q:=by
     have hm : w - 1 ∈ [min (w - 1) v,max (w - 1) v] ++ E:=by
       by_cases hle : w - 1≤ v
       · simp [min_eq_left hle]
       · simp [max_eq_left (le_of_not_ge hle)]
     exact mem_append.mp (hperm.mem_iff.mpr hm)
   have hres:=_N hw2 hmem
     (by rw [append_nil,coe_eq_coe.mpr hperm];exact hb2_eq) hw_mem hC2
   rcases hres with ⟨x,y,z,hx,hy,hz,hxyz,htr⟩
   refine _D (by omega) ⟨x,y,z,?_,hy,?_,hxyz,htr⟩
   · rw [hx,show q - 1+1=q by omega]
   · rw [hz,show (p+(q - 1)+s) / 2=k by omega]
 · set m_lo:=min (w - 1) v;set m_hi:=max (w - 1) v;set C:=m_hi :: E;set Q:=[m_lo]
   have hC_len : C.length=b.card - 1:=by simp [C,hE_len];omega
   have hC2 : ∀ x ∈ C,2≤ x:=by
     intro x hx;rcases List.mem_cons.mp hx with rfl | hxe
     · exact le_trans (by omega : 2≤ 3) (le_trans hv3 (le_max_right _ _))
     · exact (hE_ev2 x hxe).2
   have hQ1 : ∀ x ∈ Q,1≤ x:=by
     intro x hx;simp only [Q,List.mem_singleton] at hx;subst hx
     have:=hO_odd m_lo (by simp [m_lo]);rcases this with ⟨t,ht⟩;omega
   have hC_odd : (C.filter (fun x => decide (Odd x))).length=1:=by
     have h1 : (E.filter (fun x => decide (Odd x))).length=0:=by
       rw [length_eq_zero_iff,filter_eq_nil_iff];intro x hx;simp [Nat.not_odd_iff_even.mpr (hE_ev2 x hx).1]
     have hm : Odd m_hi:=hO_odd m_hi (by simp [m_hi])
     simp [C,decide_eq_true hm,h1]
   have hQ_odd : (Q.filter (fun x => decide (Odd x))).length=1:=by
     have hm : Odd m_lo:=hO_odd m_lo (by simp [m_lo])
     simp [Q,decide_eq_true hm]
   have hperm : (C ++ [] ++ Q).Perm ([m_lo,m_hi] ++ E):=by
     simp only [C,Q,append_nil];simpa using List.perm_append_singleton m_lo (m_hi :: E)
   have hs_bound : 4 * ((m_lo - 1) / 2)≤ s+1∧(v≠ w - 1→ 4 * ((m_lo - 1) / 2)≤ s):=by
     by_cases hw2_eq : w=2
     · have : m_lo=1:=by simp [m_lo,hw2_eq];omega
       rw [this];exact ⟨by omega,fun _ => by omega⟩
     · have hw4 : 4≤ w:=by rcases hw_ev with ⟨m,rfl⟩;omega
       have hwt_E : E.length * ((w - 2) / 2)≤ (E.map (fun x => (x - 1) / 2)).sum :=
         _ab (fun x hx => by have:=(hE_ev x hx).2;omega)
       have hE_wt_id:=_Z (L:=E) (fun x hx => by have:=(hE_ev2 x hx).2;omega)
       have hE_fe : (E.filter (fun x => decide (Even x))).length=E.length:=by
         rw [filter_eq_self.mpr (fun x hx => decide_eq_true (hE_ev2 x hx).1)]
       have hE_wteq : 2 * (E.map (fun x => (x - 1) / 2)).sum+2 * E.length=E.sum:=by omega
       have hsum_m : m_lo+m_hi+E.sum=p+(q - 1)+s:=by
         simpa [List.sum_cons,sum_nil,add_assoc] using hsum_OE
       have h2 : 2 * ((m_lo - 1) / 2)+1=m_lo:=by
         rcases hO_odd m_lo (by simp [m_lo]) with ⟨t,ht⟩;omega
       have h3 : 2 * ((m_hi - 1) / 2)+1=m_hi:=by
         rcases hO_odd m_hi (by simp [m_hi]) with ⟨t,ht⟩;omega
       have hE2 : 2≤ E.length:=by omega
       have h4 : 2 * ((w - 2) / 2)≤ (E.map (fun x => (x - 1) / 2)).sum :=
         le_trans (Nat.mul_le_mul_right _ hE2) hwt_E
       by_cases hle : w - 1≤ v
       · have hmlo : m_lo=w - 1:=min_eq_left hle;have hmhi : m_hi=v:=max_eq_right hle
         have h6 : (m_lo - 1) / 2≤ (m_hi - 1) / 2:=by rw [hmlo,hmhi];omega
         have h7 : (m_lo - 1) / 2=(w - 2) / 2:=by rw [hmlo];omega
         refine ⟨by omega,fun hne => ?_⟩
         have h8 : (m_lo - 1) / 2+1≤ (m_hi - 1) / 2:=by
           rw [hmlo,hmhi];rcases hw_ev with ⟨a,ha⟩;rcases hv_odd with ⟨b0,hb0⟩;omega
         omega
       · have hmlo : m_lo=v:=min_eq_right (le_of_not_ge hle);have hmhi : m_hi=w - 1:=max_eq_left (le_of_not_ge hle)
         have h6 : (m_lo - 1) / 2+1≤ (w - 2) / 2:=by
           rw [hmlo];rcases hw_ev with ⟨a,ha⟩;rcases hv_odd with ⟨b0,hb0⟩;omega
         have h7 : (m_hi - 1) / 2=(w - 2) / 2:=by rw [hmhi];omega
         exact ⟨by omega,fun _ => by omega⟩
   by_cases hq_ok : (m_lo - 1) / 2+C.length+2≤ q - 1
   · have hC2_res : _f (p+(q - 1)+s) p (q - 1) s C [] Q :=
       _a5 (by simp [C]) hC2 (by simp) hQ1 (fun h => absurd rfl h)
         (fun _ => ⟨m_lo,by simp [Q],hO_odd m_lo (by simp [m_lo])⟩)
         (by simp [hC_len];omega) (by simp [Q];omega)
         (by simp [hC_odd,hQ_odd]) (by simp [Q,hC_len];omega)
         (by have:=hperm.sum_eq;simp only [sum_append,sum_nil] at this ⊢;omega)
     have hmem : w - 1 ∈ C∨w - 1 ∈ Q:=by
       by_cases hle : w - 1≤ v
       · exact Or.inr (by simp [Q,m_lo,min_eq_left hle])
       · exact Or.inl (by simp [C,m_hi,max_eq_left (le_of_not_ge hle)])
     have hres:=_N hw2 hmem
       (by rw [coe_eq_coe.mpr hperm];exact hb2_eq) hw_mem hC2_res
     rcases hres with ⟨x,y,z,hx,hy,hz,hxyz,htr⟩
     refine _D (by omega) ⟨x,y,z,?_,hy,?_,hxyz,htr⟩
     · rw [hx,show q - 1+1=q by omega]
     · rw [hz,show (p+(q - 1)+s) / 2=k by omega]
   · have hv_eq : v=w - 1:=by by_contra hne;have:=hs_bound.2 hne;omega
     have hC2_res : _f (p+(q - 1)+s) p (q - 1) s C Q [] :=
       _a5 (by simp [C]) hC2 hQ1 (by simp)
         (fun _ => ⟨m_lo,by simp [Q],hO_odd m_lo (by simp [m_lo])⟩)
         (fun h => absurd rfl h)
         (by simp [Q,hC_len];omega) (by simp [hC_len];omega)
         (by simp [hC_odd,hQ_odd]) (by simp [Q,hC_len];omega)
         (by have:=hperm.sum_eq;simp only [sum_append,sum_nil] at this ⊢;omega)
     have hperm_P : (C ++ Q ++ []).Perm ([m_lo,m_hi] ++ E):=by
       simpa [append_nil] using hperm
     have hmem : w - 1 ∈ C∨w - 1 ∈ ([] : List ℕ) :=
       Or.inl (by simp [C,m_hi,hv_eq])
     have hres:=_N hw2 hmem
       (by rw [coe_eq_coe.mpr hperm_P];exact hb2_eq) hw_mem hC2_res
     rcases hres with ⟨x,y,z,hx,hy,hz,hxyz,htr⟩
     refine _D (by omega) ⟨x,y,z,?_,hy,?_,hxyz,htr⟩
     · rw [hx,show q - 1+1=q by omega]
     · rw [hz,show (p+(q - 1)+s) / 2=k by omega]

private lemma _bl {d p q s k : ℕ} {b : Multiset ℕ}
   (hd : d=2 * k+1) (hb : Branch d b)
   (hp3 : 3≤ p) (hpq : p≤ q) (hs2 : 2≤ s) (hd_eq : p+q+s=d)
   (hnb_eq : 2 * b.card+s=p+q - 1)
   (hb23 : ∀ x ∈ b,x=2∨x=3)
   (hr_lt : b.card - (s+1) < p) (hmod3 : (p - (b.card - (s+1))) % 3=0) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b ∧
     fullCycleType z=1::ₘMultiset.replicate k 2 ∧
     x * y * z=1∧Transitive x y z:=by
 rcases _bj hb23 with ⟨hsum_23,hcard_23,_⟩
 have hcnt3 : b.count 3=2 * s+1:=by rw [hb.2.1] at hsum_23;omega
 have h2mem : 2 ∈ b:=by
   by_contra h2n
   have hall3 : ∀ x ∈ b,3 ∣ x:=by
     intro x hx;rcases hb23 x hx with rfl | rfl
     · exact absurd hx h2n
     · exact dvd_refl 3
   have hg3 : 3 ∣ b.gcd:=dvd_gcd.mpr hall3;rw [hb.2.2.2] at hg3
   have:=Nat.le_of_dvd (by omega) hg3;omega
 set m2:=b.count 2;have hm2_pos : 1≤ m2:=count_pos.mpr h2mem
 have hm2_eq : m2+(2 * s+1)=b.card:=by omega
 set r:=b.card - (s+1);set ep:=(p - r) / 3;set eq:=(s+1) - ep
 have hep_le : ep≤ s:=by omega
 have heq_pos : 1≤ eq:=by omega
 set C:=List.replicate (s+1) 3 ++ List.replicate (m2 - 1) 2;set P:=List.replicate ep 3;set Q:=1 :: List.replicate (eq - 1) 3
 have hC_len : C.length=r:=by simp [C,r];omega
 have hP_len : P.length=ep:=by simp [P]
 have hQ_len : Q.length=eq:=by simp [Q];omega
 have hP_wt : (P.map (fun x => (x - 1) / 2)).sum=ep:=by simp [P]
 have hQ_wt : (Q.map (fun x => (x - 1) / 2)).sum=eq - 1:=by simp [Q]
 have hb_rep : b=Multiset.replicate (2 * s+1) 3+Multiset.replicate m2 2:=by
   ext x
   rw [count_add,count_replicate,count_replicate]
   by_cases hx3 : x=3
   · subst hx3;simp [hcnt3]
   · by_cases hx2 : x=2
     · subst hx2;simp [m2]
     · simp [Ne.symm hx3,Ne.symm hx2];intro hxm;rcases hb23 x hxm with h | h <;> contradiction
 have hb2_eq : (((C ++ P ++ Q : List ℕ) : Multiset ℕ))=1::ₘb.erase 2:=by
   have hber : b.erase 2=Multiset.replicate (2 * s+1) 3+Multiset.replicate (m2 - 1) 2:=by
     rw [hb_rep,Multiset.erase_add_right_pos _ (Multiset.mem_replicate.mpr ⟨by omega,rfl⟩)]
     congr 1
     conv_lhs => rw [show m2=(m2 - 1)+1 by omega,Multiset.replicate_succ]
     exact erase_cons_head 2 _
   rw [hber];simp only [C,P,Q,← coe_add,_o]
   have hcoe : ∀ n a : ℕ,((List.replicate n a : List ℕ) : Multiset ℕ)=Multiset.replicate n a :=
     fun n a => rfl
   simp only [hcoe]
   have h3sum : Multiset.replicate (s+1) 3+Multiset.replicate ep 3 +
       Multiset.replicate (eq - 1) 3=Multiset.replicate (2 * s+1) 3:=by
     rw [← replicate_add,← replicate_add];congr 1;omega
   rw [← h3sum];simp only [← singleton_add];abel
 have hC2_res : _f (p+(q - 1)+s) p (q - 1) s C P Q :=
   _a5 (by simp [C])
     (fun x hx => by simp [C] at hx;rcases hx with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> omega)
     (fun x hx => by simp [P] at hx;omega)
     (fun x hx => by simp [Q] at hx;rcases hx with rfl | ⟨_,rfl⟩ <;> omega)
     (fun hne => by
       have hep_pos : 0 < ep:=by
         by_contra h0
         apply hne;simp [P];omega
       exact ⟨3,List.mem_replicate.mpr ⟨by omega,rfl⟩,⟨1,rfl⟩⟩)
     (fun _ => ⟨1,by simp [Q],⟨0,rfl⟩⟩)
     (by rw [hP_wt,hC_len,hP_len];omega)
     (by rw [hQ_wt,hC_len,hQ_len];omega)
     (by
       have hd2 : decide (Odd 2)=false:=by decide
       have hd3 : decide (Odd 3)=true:=by decide
       have hC_o : (C.filter (fun x => decide (Odd x))).length=s+1:=by
         simp [C,List.filter_append,hd2,hd3]
       have hP_o : (P.filter (fun x => decide (Odd x))).length=ep:=by
         simp [P,hd3]
       have hQ_o : (Q.filter (fun x => decide (Odd x))).length=eq:=by
         simp [Q,hd3];omega
       omega)
     (by rw [hC_len,hP_len,hQ_len];omega)
     (by simp [C,P,Q];omega)
 have hres:=_N (w:=2) (by omega)
   (Or.inr (by simp [Q])) hb2_eq h2mem hC2_res
 rcases hres with ⟨x,y,z,hx,hy,hz,hxyz,htr⟩
 refine _D (by omega) ⟨x,y,z,?_,hy,?_,hxyz,htr⟩
 · rw [hx,show q - 1+1=q by omega]
 · rw [hz,show (p+(q - 1)+s) / 2=k by omega]

private lemma _bk {d p q s k : ℕ} {b : Multiset ℕ}
   (hd : d=2 * k+1) (hb : Branch d b)
   (hp3 : 3≤ p) (hpq : p≤ q) (hs2 : 2≤ s) (hd_eq : p+q+s=d)
   (hb_card : b.card+(k+1)=p+q) (hb4 : 4≤ b.card)
   (hb2 : ∀ x ∈ b,2≤ x) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b ∧
     fullCycleType z=1::ₘMultiset.replicate k 2 ∧
     x * y * z=1∧Transitive x y z:=by
 have hnb_eq : 2 * b.card+s=p+q - 1:=by omega
 have hodd_b_odd : Odd (b.filter Odd).card:=by
   have hsum_mod : b.sum % 2=(b.filter Odd).card % 2:=by
     clear hb hd_eq hb_card hb4 hb2 hnb_eq
     induction b using Multiset.induction with
     | empty => simp
     | cons a t ih =>
       rw [Multiset.sum_cons]
       by_cases ho : Odd a
       · rw [Multiset.filter_cons_of_pos t ho,card_cons];rcases ho with ⟨m,rfl⟩;omega
       · rw [Multiset.filter_cons_of_neg t ho];have he:=Nat.not_odd_iff_even.mp ho;rcases he with ⟨m,rfl⟩;omega
   rw [hb.2.1,hd] at hsum_mod
   exact Nat.odd_iff.mpr (by omega)
 by_cases ho1 : (b.filter Odd).card=1
 · exact _br hd hb hp3 hpq hs2 hd_eq hnb_eq hb4 hb2 ho1
 · have ho3 : 3≤ (b.filter Odd).card:=by rcases hodd_b_odd with ⟨m,hm⟩;omega
   by_cases hspec : (∀ x ∈ b,x=2∨x=3)∧(b.card - (s+1) < p) ∧
       (p - (b.card - (s+1))) % 3=0
   · exact _bl hd hb hp3 hpq hs2 hd_eq hnb_eq hspec.1 hspec.2.1 hspec.2.2
   · have hodd_ne : b.filter Odd≠ 0:=by
       intro h0;rw [h0,Multiset.card_zero] at ho3;omega
     rcases _E hodd_ne with ⟨w,hw_odd_mem,hw_max⟩;have hw_mem : w ∈ b:=(Multiset.mem_filter.mp hw_odd_mem).1;have hw_odd : Odd w:=(Multiset.mem_filter.mp hw_odd_mem).2
     have hw3 : 3≤ w:=by have:=hb2 w hw_mem;rcases hw_odd with ⟨m,rfl⟩;omega
     have hwm1_ev : Even (w - 1)∧2≤ w - 1:=by rcases hw_odd with ⟨m,rfl⟩;exact ⟨⟨m,by omega⟩,by omega⟩
     set b₂_m:=(w - 1)::ₘb.erase w;set L₂ := b₂_m.sort (· ≤ ·);set O:=L₂.filter (fun x => decide (Odd x));set E:=L₂.filter (fun x => decide (Even x));have hL₂_sort : L₂.Pairwise (· ≤ ·):=Multiset.pairwise_sort _ _;have hO_sort : O.Pairwise (· ≤ ·):=hL₂_sort.filter _;have hOE_perm : (O ++ E).Perm L₂ := (_b1 L₂).symm;have hL₂_coe : (L₂ : Multiset ℕ)=b₂_m:=b₂_m.sort_eq (· ≤ ·)
     have hOE_coe : (((O ++ E : List ℕ) : Multiset ℕ))=b₂_m:=by
       rw [coe_eq_coe.mpr hOE_perm,hL₂_coe]
     have hO_odd : ∀ x ∈ O,Odd x:=fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
     have hO_ge3 : ∀ x ∈ O,3≤ x:=by
       intro x hx
       have hxL : x ∈ b₂_m:=by rw [← hL₂_coe];exact (List.mem_filter.mp hx).1
       rcases Multiset.mem_cons.mp hxL with rfl | hxer
       · exact absurd (hO_odd _ hx) (Nat.not_odd_iff_even.mpr hwm1_ev.1)
       · have h2:=hb2 x (mem_of_mem_erase hxer);rcases hO_odd x hx with ⟨m,rfl⟩;omega
     have hE_ev : ∀ x ∈ E,Even x∧2≤ x:=by
       intro x hx;have hxe:=of_decide_eq_true (List.mem_filter.mp hx).2
       have hxL : x ∈ b₂_m:=by rw [← hL₂_coe];exact (List.mem_filter.mp hx).1
       rcases Multiset.mem_cons.mp hxL with rfl | hxer
       · exact hwm1_ev
       · exact ⟨hxe,hb2 x (mem_of_mem_erase hxer)⟩
     have hO_len : O.length=(b.filter Odd).card - 1:=by
       have hcoe_f : ∀ L : List ℕ,
           (L.filter (fun x => decide (Odd x))).length=((L : Multiset ℕ).filter Odd).card:=by
         intro L;induction L with
         | nil => simp
         | cons a t ih =>
           simp only [filter_cons,_o]
           by_cases ho : Odd a
           · rw [decide_eq_true ho,if_pos rfl,length_cons,
               Multiset.filter_cons_of_pos (t : Multiset ℕ) ho,card_cons,ih]
           · rw [decide_eq_false ho,if_neg Bool.false_ne_true,
               Multiset.filter_cons_of_neg (t : Multiset ℕ) ho,ih]
       have h1:=hcoe_f L₂;rw [hL₂_coe] at h1;change O.length=(b₂_m.filter Odd).card at h1;rw [h1,Multiset.filter_cons_of_neg _ (Nat.not_odd_iff_even.mpr hwm1_ev.1)]
       have her : (b.erase w).filter Odd=(b.filter Odd).erase w:=by
         ext x
         by_cases hx : x=w
         · subst hx;simp [hw_odd,count_erase_self]
         · simp [Multiset.count_filter,Multiset.count_erase_of_ne hx]
       rw [her];have hce:=card_erase_add_one hw_odd_mem;omega
     have hO_even : Even O.length:=by rcases hodd_b_odd with ⟨m,hm⟩;exact ⟨m,by omega⟩
     have hO_pos : 2≤ O.length:=by omega
     have hOE_len : O.length+E.length=b.card:=by
       have:=hOE_perm.length_eq;rw [List.length_append] at this;have hce:=card_erase_add_one hw_mem;rw [this,length_sort,card_cons];omega
     have hOE_sum : O.sum+E.sum=p+(q - 1)+s:=by
       have:=congrArg Multiset.sum hOE_coe;rw [← coe_add,sum_add,sum_coe,sum_coe] at this;have h2:=sum_erase hw_mem;rw [hb.2.1] at h2;rw [Multiset.sum_cons] at this;omega
     have hwm1_in_E : w - 1 ∈ E:=by
       refine List.mem_filter.mpr ⟨?_,decide_eq_true hwm1_ev.1⟩;have : w - 1 ∈ b₂_m:=mem_cons_self _ _
       rwa [← hL₂_coe] at this
     by_cases hp_le : p≤ O.length / 2+E.length
     · rcases _aY (p₂ := p) (q₂ := q - 1) (s:=s) (O:=O) (E:=E)
           hO_odd hO_even hO_pos (fun x hx => hO_ge3 x (mem_of_mem_drop hx)) hE_ev
           hp_le (by omega) (by omega) hOE_sum with ⟨C,Q,hperm,hC2⟩
       have hmem : w - 1 ∈ C∨w - 1 ∈ Q :=
         mem_append.mp (hperm.mem_iff.mpr (List.mem_append_right O hwm1_in_E))
       have hres:=_N (by omega) hmem
         (by rw [append_nil,coe_eq_coe.mpr hperm];exact hOE_coe) hw_mem hC2
       rcases hres with ⟨x,y,z,hx,hy,hz,hxyz,htr⟩
       refine _D (by omega) ⟨x,y,z,?_,hy,?_,hxyz,htr⟩
       · rw [hx,show q - 1+1=q by omega]
       · rw [hz,show (p+(q - 1)+s) / 2=k by omega]
     · exact _bs hd hb hp3 hpq hs2 hd_eq hnb_eq hb2 hspec
         hw_mem hw_odd hw3 hw_max hO_sort hO_odd hO_ge3 hO_even hO_pos hO_len
         hE_ev hOE_len hOE_sum hOE_coe hwm1_in_E (by omega)

private lemma _V {M : Multiset ℕ} (hM : ∀ x ∈ M,4≤ x) :
   (M.map (fun x => x - 4)).sum+4 * M.card=M.sum:=by
 induction M using Multiset.induction with
 | empty => simp
 | cons a t ih =>
   have ha:=hM a (mem_cons_self a t);have iht:=ih (fun x hx => hM x (Multiset.mem_cons_of_mem hx));simp only [Multiset.map_cons,Multiset.sum_cons,card_cons];omega

private lemma _aD {M A : Multiset ℕ} {k : ℕ}
   (hA_le : A≤ M) (hA_card : A.card=k) (hk_pos : 1≤ k) :
   _aN (M.sort (· ≤ ·)) k≤ A.sum:=by
 rcases Multiset.le_iff_exists_add.mp hA_le with ⟨B,hM_eq⟩;set SL:=M.sort (· ≤ ·);have hSL_len : SL.length=M.card:=length_sort _;have hSL_sort : SL.Pairwise (· ≤ ·):=Multiset.pairwise_sort _ _
 have hk_le : k≤ SL.length:=by
   rw [hSL_len,hM_eq,card_add,hA_card];omega
 have hkm1 : k - 1 < SL.length:=by omega
 set t:=SL[k - 1]'hkm1
 have htake_le : ∀ x ∈ SL.take k,x≤ t:=by
   intro x hx;rcases List.getElem_of_mem hx with ⟨i,hi,rfl⟩;rw [List.getElem_take]
   exact _ad hSL_sort (by simp at hi;omega) hkm1
 have hdrop_ge : ∀ x ∈ SL.drop k,t≤ x:=by
   intro x hx;rcases List.getElem_of_mem hx with ⟨j,hj,rfl⟩;rw [List.getElem_drop]
   exact _ad hSL_sort (by omega) (by simp at hj;omega)
 have htk_len : (SL.take k).length=k:=by simp [hk_le]
 have htk_eq : ((SL.take k : Multiset ℕ).map (fun x => t - x)).sum+(SL.take k).sum=k * t:=by
   have haux : ∀ l : List ℕ,(∀ x ∈ l,x≤ t) →
       (l.map (fun x => t - x)).sum+l.sum=l.length * t:=by
     intro l hl;induction l with
     | nil => simp
     | cons a r ih =>
       have ha:=hl a (by simp)
       have ihr:=ih (fun x hx => hl x (by simp [hx]))
       simp only [List.map_cons,List.sum_cons,length_cons,Nat.succ_mul];omega
   have h1:=haux (SL.take k) htake_le;rw [htk_len] at h1;simpa [map_coe,sum_coe] using h1
 have hdr_zero : ((SL.drop k : Multiset ℕ).map (fun x => t - x)).sum=0:=by
   rw [map_coe,sum_coe]
   have haux : ∀ l : List ℕ,(∀ x ∈ l,t≤ x)→ (l.map (fun x => t - x)).sum=0:=by
     intro l hl;induction l with
     | nil => simp
     | cons a r ih =>
       have ha:=hl a (by simp)
       simp only [List.map_cons,List.sum_cons,Nat.sub_eq_zero_of_le ha,zero_add]
       exact ih (fun x hx => hl x (by simp [hx]))
   exact haux (SL.drop k) hdrop_ge
 have hall_map : ((SL.take k : Multiset ℕ).map (fun x => t - x)).sum =
     (A.map (fun x => t - x)).sum+(B.map (fun x => t - x)).sum:=by
   have h1 : (SL : Multiset ℕ)=(SL.take k : Multiset ℕ)+(SL.drop k : Multiset ℕ):=by
     rw [coe_add,take_append_drop]
   have h2:=congrArg (fun m => (m.map (fun x => t - x)).sum) h1
   rw [M.sort_eq (· ≤ ·),hM_eq,map_add,sum_add,
     map_add,sum_add,hdr_zero,add_zero] at h2
   exact h2.symm
 have hA_ge : A.card * t≤ (A.map (fun x => t - x)).sum+A.sum:=by
   clear hA_le hA_card hM_eq htk_eq hdr_zero hall_map
   induction A using Multiset.induction with
   | empty => simp
   | cons a s ih =>
     simp only [Multiset.map_cons,Multiset.sum_cons,card_cons,Nat.succ_mul];omega
 rw [hA_card] at hA_ge;simp only [_aN];omega

private lemma _f.finish_black_leaf_inC_and_opA_C {d p q s w : ℕ}
   {bC bP bQ : List ℕ} (delta : ℕ)
   (h : _f d p q s (w :: bC) bP bQ) :
   ∃ x y z : Perm (Fin (d+1+delta)),
     fullCycleType x=p::ₘ(q+1)::ₘMultiset.replicate (s+delta) 1 ∧
     fullCycleType y=((((w+1+delta) :: bC) ++ bP ++ bQ : List ℕ) : Multiset ℕ) ∧
     fullCycleType z=1::ₘ(2+delta)::ₘMultiset.replicate (d / 2 - 1) 2 ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,_,fq,uC,_,_,hxyz,htr,hfx,hfy,hfz,_,
   _,hfq,_,hmC,_,_,_,hiC,_,_⟩
 rcases uC with _ | ⟨u0,uC'⟩
 · simp at hmC
 simp only [List.map_cons,List.cons.injEq] at hmC
 rcases (hiC u0 (by simp)).2 with ⟨a,hya,hxa⟩
 have hoLa : oL y a=w:=by rw [← _e hya];exact hmC.1
 have hza : oL z a=2:=by
   have hm:=_H z a;rw [hfz,Multiset.mem_replicate] at hm;exact hm.2
 have hd_pos : 1≤ d / 2:=by
   have hm:=_H z a;rw [hfz,Multiset.mem_replicate] at hm;omega
 rcases _aL hxyz htr a with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,_,_,_,_,hsame_y,hall_z⟩;let x1:=_g x * swap (y a).succ 0;let y1:=_g y * swap a.succ 0;let z1:=_g z
 have hfx1' : fullCycleType x1=p::ₘ(q+1)::ₘMultiset.replicate s 1:=by
   have h1:=hfx1;rw [_e hxa,hfq,hfx] at h1
   have h2 : fullCycleType x1+{q}=(p::ₘ(q+1)::ₘMultiset.replicate s 1)+{q}:=by
     rw [h1];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfy1' : fullCycleType y1=((((w+1) :: bC) ++ bP ++ bQ : List ℕ) : Multiset ℕ):=by
   have h1:=hfy1;rw [hoLa,hfy] at h1
   have h2 : fullCycleType y1+{w} =
       ((((w+1) :: bC) ++ bP ++ bQ : List ℕ) : Multiset ℕ)+{w}:=by
     rw [h1];simp only [cons_append,_o,← singleton_add];abel
   exact add_right_cancel h2
 have hfz1' : fullCycleType z1=1::ₘ2::ₘMultiset.replicate (d / 2 - 1) 2:=by
   have hdiv : d / 2=(d / 2 - 1)+1:=by omega
   rw [hfz1,hfz]
   conv_lhs => rw [hdiv,Multiset.replicate_succ]
   simp only [← singleton_add];abel
 have hy1_a : oL y1 a.succ=w+1:=by
   rw [(hsame_y a (SameCycle.refl y a)).1,hoLa]
 have hz1_a : oL z1 a.succ=2:=by
   rw [(hall_z a).1];exact hza
 suffices hstep : ∀ k : ℕ,∃ (xk yk zk : Perm (Fin (d+1+k))) (uk : Fin (d+1+k)),
     xk * yk * zk=1∧Transitive xk yk zk ∧
     fullCycleType xk=p::ₘ(q+1)::ₘMultiset.replicate (s+k) 1 ∧
     fullCycleType yk=((((w+1+k) :: bC) ++ bP ++ bQ : List ℕ) : Multiset ℕ) ∧
     fullCycleType zk=1::ₘ(2+k)::ₘMultiset.replicate (d / 2 - 1) 2 ∧
     oL yk uk=w+1+k∧oL zk uk=2+k by
   rcases hstep delta with ⟨xk,yk,zk,_,h1,h2,h3,h4,h5,_,_⟩;exact ⟨xk,yk,zk,h3,h4,h5,h1,h2⟩
 intro k;induction k with
 | zero => exact ⟨x1,y1,z1,a.succ,hxyz1,htr1,hfx1',hfy1',hfz1',hy1_a,hz1_a⟩
 | succ k ih =>
   rcases ih with ⟨xk,yk,zk,uk,hxyz_k,htr_k,hfx_k,hfy_k,hfz_k,hy_uk,hz_uk⟩;rcases _aK hxyz_k htr_k uk with ⟨h1,h2,h3,h4,h5,_,hy_sc,_,hz_sc⟩;let t:=swap uk.succ (0 : Fin (d+1+k+1));refine ⟨t * _g xk * t,t * _g yk,_g zk * t,uk.succ,h1,h2,?_,?_,?_,?_,?_⟩
   · rw [h3,hfx_k,← add_assoc,Multiset.replicate_succ];simp only [← singleton_add];abel
   · rw [hy_uk,hfy_k] at h4
     have heq : fullCycleType (t * _g yk)+{w+1+k} =
         ((((w+1+(k+1)) :: bC) ++ bP ++ bQ : List ℕ) : Multiset ℕ)+{w+1+k}:=by
       rw [h4,show w+1+k+1=w+1+(k+1) by omega]
       simp only [cons_append,_o,← singleton_add];abel
     exact add_right_cancel heq
   · rw [hz_uk,hfz_k] at h5
     have heq : fullCycleType (_g zk * t)+{2+k} =
         (1::ₘ(2+(k+1))::ₘMultiset.replicate (d / 2 - 1) 2)+{2+k}:=by
       rw [h5,show 2+k+1=2+(k+1) by omega]
       simp only [← singleton_add];abel
     exact add_right_cancel heq
   · rw [(hy_sc uk (SameCycle.refl yk uk)).1,hy_uk];omega
   · rw [(hz_sc uk (SameCycle.refl zk uk)).1,hz_uk];omega

private lemma _bn {d u v : ℕ} {A B : Multiset ℕ}
   (hu : Odd u) (hv : Odd v)
   (hA : ∀ x ∈ A,Even x∧2≤ x) (hB : ∀ y ∈ B,Even y∧2≤ y)
   (hAsum : u+A.sum=d) (hBsum : v+B.sum=d) :
   ((u::ₘA)+(v::ₘB)).gcd * (A.card+B.card+1)≤ d:=by
 set M:=(u::ₘA)+(v::ₘB);set g:=M.gcd
 have hg_pos : 0 < g:=_I (_y (a:=u) (by simp [M])) (by
   intro x hx;simp only [M,mem_add,Multiset.mem_cons] at hx;rcases hx with (rfl | hxA) | (rfl | hxB)
   · rcases hu with ⟨k,rfl⟩;omega
   · have:=(hA x hxA).2;omega
   · rcases hv with ⟨k,rfl⟩;omega
   · have:=(hB x hxB).2;omega)
 have hgu : g ∣ u:=gcd_dvd (by simp [M])
 have hgv : g ∣ v:=gcd_dvd (by simp [M])
 have hg_odd : Odd g:=by
   by_contra hne
   have hge : Even g:=Nat.not_odd_iff_even.mp hne;rcases hge with ⟨k,hk⟩
   have h2u : 2 ∣ u:=dvd_trans ⟨k,by omega⟩ hgu
   rcases hu with ⟨m,rfl⟩;rcases h2u with ⟨t,ht⟩;omega
 have hcop : Nat.Coprime 2 g:=by
   rw [Nat.coprime_two_left];exact hg_odd
 have hA2g : ∀ x ∈ A,2 * g≤ x:=by
   intro x hx
   have hgx : g ∣ x:=gcd_dvd (by simp [M,hx])
   have h2x : 2 ∣ x:=even_iff_two_dvd.mp (hA x hx).1;have h2gx : 2 * g ∣ x:=hcop.mul_dvd_of_dvd_of_dvd h2x hgx
   exact _q (by have:=(hA x hx).2;omega) h2gx
 have hB2g : ∀ y ∈ B,2 * g≤ y:=by
   intro y hy
   have hgy : g ∣ y:=gcd_dvd (by simp [M,hy])
   have h2y : 2 ∣ y:=even_iff_two_dvd.mp (hB y hy).1;have h2gy : 2 * g ∣ y:=hcop.mul_dvd_of_dvd_of_dvd h2y hgy
   exact _q (by have:=(hB y hy).2;omega) h2gy
 have hAs : A.card * (2 * g)≤ A.sum:=_a hA2g;have hBs : B.card * (2 * g)≤ B.sum:=_a hB2g
 have hgu_le : g≤ u:=_q (by rcases hu with ⟨k,rfl⟩;omega) hgu
 have hgv_le : g≤ v:=_q (by rcases hv with ⟨k,rfl⟩;omega) hgv
 have h2d : 2 * (g * (A.card+B.card+1))≤ 2 * d:=by
   nlinarith only [hAs,hBs,hgu_le,hgv_le,hAsum,hBsum]
 omega

private lemma _aO {d f f_other s k v : ℕ} {L' F' : Multiset ℕ}
   (hf : f=2 * k+3) (hs2 : 2≤ s) (hd_eq : f+f_other+s=d)
   (hcard : (L'.card+1)+(F'.card+1)=f+f_other)
   (hv_odd : Odd v) (hv3 : 3≤ v)
   (hL' : ∀ x ∈ L',Even x∧2≤ x) (hF' : ∀ y ∈ F',Even y∧2≤ y)
   (hLsum : 1+L'.sum=d) (hFsum : v+F'.sum=d)
   (hw_ex : ∃ w ∈ L',4≤ w)
   (hl2 : k≤ L'.count 2) (hf2 : k+1≤ F'.count 2) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=f::ₘf_other::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘL'∧fullCycleType z=v::ₘF' ∧
     x * y * z=1∧Transitive x y z:=by
 rcases hw_ex with ⟨w,hw_mem,hw4⟩
 have hne2 : w≠ 2:=by omega
 have hl2_er : k≤ (L'.erase w).count 2:=by
   rw [Multiset.count_erase_of_ne hne2.symm];exact hl2
 rcases _R hl2_er with ⟨A,hA_eq⟩;rcases _R hf2 with ⟨B,hB_eq⟩
 have hL'_eq : L'=w::ₘ(Multiset.replicate k 2+A):=by
   rw [← hA_eq,cons_erase hw_mem]
 have hA_ev : ∀ x ∈ A,Even x∧2≤ x:=fun x hx =>
   hL' x (by rw [hL'_eq];exact Multiset.mem_cons_of_mem (mem_add.mpr (Or.inr hx)))
 have hB_ev : ∀ y ∈ B,Even y∧2≤ y:=fun y hy =>
   hF' y (by rw [hB_eq];exact mem_add.mpr (Or.inr hy))
 have hw_ev : Even w:=(hL' w hw_mem).1
 have hwm1_odd : Odd (w - 1):=by rcases hw_ev with ⟨m,rfl⟩;exact ⟨m - 1,by omega⟩
 set d0:=d - (2 * k+2)
 have hA_card : A.card+k+1=L'.card:=by
   have:=congrArg Multiset.card hL'_eq;simp at this;omega
 have hB_card : B.card+(k+1)=F'.card:=by
   have:=congrArg Multiset.card hB_eq;simp at this;omega
 have hA_sum : (w - 1)+A.sum=d0:=by
   have:=congrArg Multiset.sum hL'_eq;simp at this;omega
 have hB_sum : v+B.sum=d0:=by
   have:=congrArg Multiset.sum hB_eq;simp at this;omega
 have hn0 : A.card+1+(v::ₘB).card=f_other+1:=by simp;omega
 have hgcd:=_bn hwm1_odd hv_odd hA_ev hB_ev hA_sum hB_sum
 have hdg : _t d0 ((w - 1)::ₘA) (v::ₘB) (w - 1) :=
   _W (f_other+1) hn0 cons_ne_zero (by omega)
     (fun x hx => by have:=(hA_ev x hx).2;omega)
     (fun y hy => by
       rcases Multiset.mem_cons.mp hy with rfl | hyB
       · omega
       · have:=(hB_ev y hyB).2;omega)
     hA_sum (by simpa using hB_sum) (by omega)
     (by rw [show f_other+1 - 1=A.card+B.card+1 by rw [card_cons] at hn0;omega];exact hgcd)
     (Or.inl (by omega))
 have hbl0:=_aH (by simp at hn0 ⊢;omega) hdg
 have hbl1:=_bf k hbl0;have hwl:=_aS hbl1;rcases hwl with ⟨x,y,z,_,hxyz,htr,hx,hy,hz,_,_⟩
 refine _D (by omega) ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hx]
   have hq_eq : A.card+(v::ₘB).card=f_other:=by simp;omega
   rw [hq_eq,show d0 - (f_other+1)=s by omega,show 2+2 * k+1=f by omega]
 · rw [hy,hL'_eq,show w - 1+1=w by omega]
   simp only [← singleton_add];abel
 · rw [hz,hB_eq]
   have hr : 2::ₘMultiset.replicate k 2=Multiset.replicate (k+1) 2:=by
     rw [Multiset.replicate_succ]
   simp only [← singleton_add] at hr ⊢
   calc {2}+(Multiset.replicate k 2+({v}+B))
       = {v}+(({2}+Multiset.replicate k 2)+B):=by abel
     _={v}+(Multiset.replicate (k+1) 2+B):=by rw [hr]

private lemma _bb {d f f_other s k v : ℕ} {L' F' : Multiset ℕ}
   (hf : f=2 * k+2) (_hk1 : 1≤ k) (hs2 : 2≤ s) (hd_eq : f+f_other+s=d)
   (hcard : (L'.card+1)+(F'.card+1)=f+f_other)
   (hv_odd : Odd v) (hv3 : 3≤ v)
   (hL' : ∀ x ∈ L',Even x∧2≤ x) (hF' : ∀ y ∈ F',Even y∧2≤ y)
   (hLsum : 1+L'.sum=d) (hFsum : v+F'.sum=d)
   (hu_ex : ∃ u ∈ F',4≤ u)
   (hl2 : k≤ L'.count 2) (hf2 : k≤ F'.count 2) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=f::ₘf_other::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘL'∧fullCycleType z=v::ₘF' ∧
     x * y * z=1∧Transitive x y z:=by
 rcases hu_ex with ⟨u,hu_mem,hu4⟩
 have hne2 : u≠ 2:=by omega
 have hf2_er : k≤ (F'.erase u).count 2:=by
   rw [Multiset.count_erase_of_ne hne2.symm];exact hf2
 rcases _R hf2_er with ⟨B,hB_eq⟩;rcases _R hl2 with ⟨A,hA_eq⟩
 have hF'_eq : F'=u::ₘ(Multiset.replicate k 2+B):=by
   rw [← hB_eq,cons_erase hu_mem]
 have hA_ev : ∀ x ∈ A,Even x∧2≤ x:=fun x hx =>
   hL' x (by rw [hA_eq];exact mem_add.mpr (Or.inr hx))
 have hB_ev : ∀ y ∈ B,Even y∧2≤ y:=fun y hy =>
   hF' y (by rw [hF'_eq];exact Multiset.mem_cons_of_mem (mem_add.mpr (Or.inr hy)))
 have hu_ev : Even u:=(hF' u hu_mem).1
 have hum1_odd : Odd (u - 1):=by rcases hu_ev with ⟨m,rfl⟩;exact ⟨m - 1,by omega⟩
 set d0:=d - (2 * k+1)
 have hA_card : A.card+k=L'.card:=by
   have:=congrArg Multiset.card hA_eq;simp at this;omega
 have hB_card : B.card+k+1=F'.card:=by
   have:=congrArg Multiset.card hF'_eq;simp at this;omega
 have hA_sum : A.sum=d0:=by
   have:=congrArg Multiset.sum hA_eq;simp at this;omega
 have hB_sum : (u - 1)+(v::ₘB).sum=d0:=by
   have:=congrArg Multiset.sum hF'_eq;simp only [Multiset.sum_cons,sum_add,
     sum_replicate,smul_eq_mul] at this ⊢;omega
 have hAne : A≠ 0:=by
   intro h0;rw [h0,Multiset.sum_zero] at hA_sum;omega
 have hgcd : (((u - 1)::ₘv::ₘB)+A).gcd * ((v::ₘB).card+1+A.card - 1)≤ d0:=by
   set M:=((u - 1)::ₘv::ₘB)+A;set g:=M.gcd
   have hg_pos : 0 < g:=_I (_y (a:=v) (by simp [M])) (by
     intro x hx;simp only [M,mem_add,Multiset.mem_cons] at hx;rcases hx with (rfl | rfl | hxB) | hxA
     · omega
     · omega
     · have:=(hB_ev x hxB).2;omega
     · have:=(hA_ev x hxA).2;omega)
   have hgu : g ∣ u - 1:=gcd_dvd (by simp [M])
   have hgv : g ∣ v:=gcd_dvd (by simp [M])
   have hg_odd : Odd g:=by
     by_contra hne
     rcases Nat.not_odd_iff_even.mp hne with ⟨m,hm⟩
     have h2u : 2 ∣ u - 1:=dvd_trans ⟨m,by omega⟩ hgu
     rcases hum1_odd with ⟨t,ht⟩;rcases h2u with ⟨r,hr⟩;omega
   have hcop : Nat.Coprime 2 g:=by rw [Nat.coprime_two_left];exact hg_odd
   have hA2g : ∀ x ∈ A,2 * g≤ x:=fun x hx =>
     _q (by have:=(hA_ev x hx).2;omega)
       (hcop.mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp (hA_ev x hx).1) (gcd_dvd (by simp [M,hx])))
   have hB2g : ∀ y ∈ B,2 * g≤ y:=fun y hy =>
     _q (by have:=(hB_ev y hy).2;omega)
       (hcop.mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp (hB_ev y hy).1) (gcd_dvd (by simp [M,hy])))
   have hAs : A.card * (2 * g)≤ A.sum:=_a hA2g;have hBs : B.card * (2 * g)≤ B.sum:=_a hB2g
   have hgu_le : g≤ u - 1:=_q (by omega) hgu
   have hgv_le : g≤ v:=_q (by omega) hgv
   simp only [card_cons] at hB_sum ⊢;rw [Multiset.sum_cons] at hB_sum
   rw [show B.card+1+1+A.card - 1=B.card+A.card+1 by omega]
   have h2d : 2 * (g * (B.card+A.card+1))≤ 2 * d0:=by
     nlinarith only [hAs,hBs,hgu_le,hgv_le,hA_sum,hB_sum]
   omega
 have hn0 : (v::ₘB).card+1+A.card=f_other+1:=by simp;omega
 have hdg : _t d0 ((u - 1)::ₘv::ₘB) A (u - 1) :=
   _W (f_other+1) hn0 hAne (by omega)
     (fun x hx => by
       rcases Multiset.mem_cons.mp hx with rfl | hxB
       · omega
       · have:=(hB_ev x hxB).2;omega)
     (fun y hy => by have:=(hA_ev y hy).2;omega)
     hB_sum hA_sum (by omega) (by rw [← hn0];exact hgcd) (Or.inl (by omega))
 have hbl0:=_aH (by simp at hn0 ⊢;omega) hdg
 have hbl1:=_bf k hbl0;rcases hbl1 with ⟨x,y,z,_,hxyz,htr,hx,hy,hz,_,_⟩;apply _Y
 refine _D (by omega) ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hx]
   have hq_eq : (v::ₘB).card+A.card=f_other:=by simp;omega
   rw [hq_eq,show d0 - (f_other+1)=s by omega,show 2+2 * k=f by omega]
 · rw [hy,hF'_eq,show u - 1+1=u by omega]
   simp only [← singleton_add];abel
 · rw [hz,← hA_eq]

private lemma _ac {d f1 f2 s v w w1 w2 kb kc : ℕ}
   {L' F' S_L R_L : Multiset ℕ}
   (hf1_ge2 : 2≤ f1) (hf2_ge2 : 2≤ f2) (hd_eq : f1+f2+s=d)
   (hcard : (L'.card+1)+(F'.card+1)=f1+f2)
   (hv_odd : Odd v) (hv3 : 3≤ v)
   (hL' : ∀ x ∈ L',Even x∧2≤ x) (hF' : ∀ y ∈ F',Even y∧2≤ y)
   (hLsum : 1+L'.sum=d) (hFsum : v+F'.sum=d)
   (hw_mem : w ∈ L') (hw_eq : w1+w2=w) (hw1_3 : 3≤ w1) (hw2_odd : Odd w2)
   (hSL_split : L'.erase w=S_L+R_L)
   (hSL_card : S_L.card=kb) (hSL_sum : w1+1+S_L.sum=2 * kc)
   (hk_sum : kb+kc=f1 - 1) (hkc_pos : 1≤ kc) (hkc_le : kc≤ F'.count 2)
   (hd1_ge : f1+1≤ 2 * kc) (hd1_le : 2 * kc≤ d - (f2 - 1))
   (hg2_one : w2=1∨2 ∈ R_L∨kc < F'.count 2) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘL'∧fullCycleType z=v::ₘF' ∧
     x * y * z=1∧Transitive x y z:=by
 rcases _R hkc_le with ⟨F_rem,hF_rem⟩;set d1:=2 * kc;set d2:=d - d1
 have hT1_gcd : ((w1::ₘ1::ₘS_L)+Multiset.replicate kc 2).gcd=1 :=
   _M (by simp)
 have hT1 : _t d1 (w1::ₘ1::ₘS_L) (Multiset.replicate kc 2) w1 :=
   _W (f1+1) (by simp [hSL_card];omega)
     (Multiset.card_pos.mp (by simp;omega)) (by omega)
     (fun x hx => by
       rcases Multiset.mem_cons.mp hx with rfl | hxS
       · omega
       · have hxL : x ∈ L':=mem_of_mem_erase
           (by rw [hSL_split];exact mem_add.mpr (Or.inl hxS))
         have:=(hL' x hxL).2;omega)
     (fun y hy => by rw [Multiset.mem_replicate] at hy;omega)
     (by simp only [Multiset.sum_cons];omega) (by simp [d1,Nat.mul_comm])
     (by omega) (by rw [hT1_gcd,one_mul];omega) (Or.inl hw1_3)
 have hT2_gcd : ((w2::ₘR_L)+(v::ₘF_rem)).gcd=1:=by
   rcases hg2_one with rfl | h2R | hkc_lt
   · exact _M (by simp)
   · exact _Q (by simp [h2R]) (by simp) hw2_odd
   · have h2F : 2 ∈ F_rem:=by
       have hcnt:=congrArg (Multiset.count 2) hF_rem;rw [count_add,count_replicate_self] at hcnt
       exact count_pos.mp (by omega)
     exact _Q (by simp [h2F]) (by simp) hw2_odd
 have hRL_card : R_L.card+kb+1=L'.card:=by
   have h1:=congrArg Multiset.card hSL_split;have h2:=card_erase_add_one hw_mem;rw [card_add,hSL_card] at h1;omega
 have hFrem_card : F_rem.card+kc=F'.card:=by
   have:=congrArg Multiset.card hF_rem;simp at this;omega
 have hRL_sum : w2+R_L.sum=d2:=by
   have h1:=congrArg Multiset.sum hSL_split;have h2:=sum_erase hw_mem;rw [sum_add] at h1;omega
 have hFrem_sum : v+F_rem.sum=d2:=by
   have:=congrArg Multiset.sum hF_rem;simp at this;omega
 have hT2 : _F d2 (w2::ₘR_L) (v::ₘF_rem) :=
   _U f2 (by simp;omega)
     cons_ne_zero cons_ne_zero
     (fun x hx => by
       rcases Multiset.mem_cons.mp hx with rfl | hxR
       · rcases hw2_odd with ⟨t,rfl⟩;omega
       · have hxL : x ∈ L':=mem_of_mem_erase
           (by rw [hSL_split];exact mem_add.mpr (Or.inr hxR))
         have:=(hL' x hxL).2;omega)
     (fun y hy => by
       rcases Multiset.mem_cons.mp hy with rfl | hyF
       · omega
       · have hyF' : y ∈ F':=by rw [hF_rem];exact mem_add.mpr (Or.inr hyF)
         have:=(hF' y hyF').2;omega)
     (by simpa using hRL_sum) (by simpa using hFrem_sum)
     (by rw [hT2_gcd,one_mul];simp;omega)
 have hgl:=_aA (p:=f1) (q:=f2) (w₁ := w1) (w₂ := w2)
   (b₁_rem:=1::ₘS_L) (b₂_rem:=R_L) (c₁ := Multiset.replicate kc 2) (c₂ := v::ₘF_rem)
   (by simp [hSL_card];omega) (by simp;omega)
   (by omega) (by omega) hf2_ge2 hT1 hT2
 rcases hgl with ⟨x,y,z,hx,hy,hz,hxyz,htr⟩
 refine _D (by omega) ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hx];congr 2;congr 1;omega
 · rw [hy,hw_eq];have hcons:=cons_erase hw_mem;rw [hSL_split] at hcons;rw [← hcons];simp only [← singleton_add];abel
 · rw [hz,hF_rem];simp only [← singleton_add];abel

private lemma _bD {d p q s v m w : ℕ} {L' : Multiset ℕ}
   (hp3 : 3≤ p) (hpq_eq : p=q) (hs2 : 2≤ s) (hd_eq : p+q+s=d)
   (hcard : (L'.card+1)+(m+1)=p+q)
   (hL_card_ge : s+2≤ L'.card+1)
   (hL_card_eq : L'.card=p - 1)
   (hv_odd : Odd v) (hv3 : 3≤ v) (hv_eq : v=s+2)
   (hL' : ∀ x ∈ L',Even x∧2≤ x) (hw_mem : w ∈ L') (hvw : v < w)
   (hLsum : 1+L'.sum=d) (hFsum : v+2 * m=d) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘL' ∧
     fullCycleType z=v::ₘMultiset.replicate m 2 ∧
     x * y * z=1∧Transitive x y z:=by
 have hm_eq : m=p - 1:=by omega
 have hs_odd : Odd s:=by rcases hv_odd with ⟨t,ht⟩;exact ⟨t - 1,by omega⟩
 have hs3 : 3≤ s:=by rcases hs_odd with ⟨t,ht⟩;omega
 have hEm_ge : (L'.erase w).card * 2≤ (L'.erase w).sum :=
   _a (fun x hx => (hL' x (mem_of_mem_erase hx)).2)
 have hEm_card : (L'.erase w).card=p - 2:=by
   have:=card_erase_add_one hw_mem;omega
 have hEm_sum:=sum_erase hw_mem
 have hw_eq : w=s+3:=by
   rcases (hL' w hw_mem).1 with ⟨a,ha⟩;omega
 have hEm_all2 : ∀ x ∈ L'.erase w,x=2:=by
   intro x hx;have hx2:=(hL' x (mem_of_mem_erase hx)).2;have her:=sum_erase hx
   have hge:=_a (s:=(L'.erase w).erase x) (m:=2)
     (fun y hy => (hL' y (mem_of_mem_erase (mem_of_mem_erase hy))).2)
   have hc:=card_erase_add_one hx;omega
 have hEm_rep : L'.erase w=Multiset.replicate (p - 2) 2 :=
   eq_replicate.mpr ⟨hEm_card,hEm_all2⟩
 have hF_ev : ∀ y ∈ Multiset.replicate m 2,Even y∧2≤ y:=fun y hy => by
   rw [Multiset.mem_replicate] at hy;rcases hy with ⟨_,rfl⟩;exact ⟨⟨1,rfl⟩,le_rfl⟩
 have hF_sum : v+(Multiset.replicate m 2).sum=d:=by
   simp only [sum_replicate,smul_eq_mul];omega
 have hcard' : (L'.card+1)+((Multiset.replicate m 2).card+1)=p+q:=by
   simp;omega
 by_cases hmod : (2 * p - s - 5) % 4=0
 · set kb:=(2 * p - s - 5) / 4;set kc:=p - 1 - kb
   have hsplit : L'.erase w=Multiset.replicate kb 2+Multiset.replicate (p - 2 - kb) 2:=by
     rw [hEm_rep,← replicate_add];congr 1;omega
   exact _ac (f1:=p) (f2:=q) (w:=w) (w1:=s+2) (w2:=1)
     (kb:=kb) (kc:=kc) (S_L:=Multiset.replicate kb 2)
     (R_L:=Multiset.replicate (p - 2 - kb) 2)
     (by omega) (by omega) hd_eq hcard' hv_odd hv3 hL' hF_ev hLsum hF_sum
     hw_mem (by omega) (by omega) ⟨0,rfl⟩ hsplit (by simp)
     (by simp only [sum_replicate,smul_eq_mul];omega)
     (by omega) (by omega) (by rw [count_replicate_self];omega)
     (by omega) (by omega) (Or.inl rfl)
 · set kb:=(2 * p - s - 3) / 4;set kc:=p - 1 - kb
   have hmod2 : (2 * p - s - 3) % 4=0:=by rcases hs_odd with ⟨t,rfl⟩;omega
   have hsplit : L'.erase w=Multiset.replicate kb 2+Multiset.replicate (p - 2 - kb) 2:=by
     rw [hEm_rep,← replicate_add];congr 1;omega
   exact _ac (f1:=p) (f2:=q) (w:=w) (w1:=s) (w2:=3)
     (kb:=kb) (kc:=kc) (S_L:=Multiset.replicate kb 2)
     (R_L:=Multiset.replicate (p - 2 - kb) 2)
     (by omega) (by omega) hd_eq hcard' hv_odd hv3 hL' hF_ev hLsum hF_sum
     hw_mem (by omega) (by omega) ⟨1,rfl⟩ hsplit (by simp)
     (by simp only [sum_replicate,smul_eq_mul];omega)
     (by omega) (by omega) (by rw [count_replicate_self];omega)
     (by omega) (by omega) (Or.inr (Or.inr (by rw [count_replicate_self];omega)))

private lemma _c1 {d p q s v m w : ℕ} {L' : Multiset ℕ}
   (hp3 : 3≤ p) (hpq : p≤ q) (hs2 : 2≤ s) (hd_eq : p+q+s=d)
   (hcard : (L'.card+1)+(m+1)=p+q)
   (hL_card_ge : s+2≤ L'.card+1)
   (hv_odd : Odd v) (hv3 : 3≤ v) (hvs : v - 2≤ s)
   (hL' : ∀ x ∈ L',Even x∧2≤ x) (hw_mem : w ∈ L') (hvw : v < w)
   (hLsum : 1+L'.sum=d) (hFsum : v+2 * m=d) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘL' ∧
     fullCycleType z=v::ₘMultiset.replicate m 2 ∧
     x * y * z=1∧Transitive x y z:=by
 set delta:=v - 2;set d0:=d - delta;set s0:=s - delta;set w0:=w - delta
 have hw0_odd : Odd w0:=by
   rcases (hL' w hw_mem).1 with ⟨a,ha⟩;rcases hv_odd with ⟨b,hb⟩;exact ⟨a - b,by omega⟩
 have hw0_3 : 3≤ w0:=by
   rcases (hL' w hw_mem).1 with ⟨a,ha⟩;rcases hv_odd with ⟨b,hb⟩;omega
 set E_m:=L'.erase w;set E:=E_m.sort (· ≤ ·)
 have hE_ev : ∀ x ∈ E,Even x∧2≤ x:=fun x hx =>
   hL' x (mem_of_mem_erase ((Multiset.mem_sort _).mp hx))
 have hE_len : E.length=L'.card - 1:=by
   have h1 : E.length=(L'.erase w).card:=length_sort _;have h2:=card_erase_add_one hw_mem;omega
 have hL'_pos : 1≤ L'.card:=Multiset.card_pos.mpr (_y hw_mem)
 have hsum_OE : ([1,w0] : List ℕ).sum+E.sum=p+q+s0:=by
   have h1 : E.sum=(L'.erase w).sum:=by rw [← sum_coe,E_m.sort_eq (· ≤ ·)]
   have h2:=sum_erase hw_mem;simp only [List.sum_cons,sum_nil];omega
 have hcard_OE : 2 * (([1,w0] : List ℕ).length+E.length)+s0=p+q:=by
   simp [hE_len];omega
 have hOE_coe : ((([1,w0] ++ E : List ℕ) : Multiset ℕ))=1::ₘw0::ₘE_m:=by
   rw [← coe_add,E_m.sort_eq (· ≤ ·)];simp [_o]
 by_cases hbd : 1+E.length < p∧q < 3+E.length
 · exact _bD hp3 (by omega) hs2 hd_eq hcard hL_card_ge (by omega)
     hv_odd hv3 (by omega) hL' hw_mem hvw hLsum hFsum
 have hbuild : ∃ (C P Q : List ℕ),w0 ∈ C∧(C ++ P ++ Q).Perm ([1,w0] ++ E) ∧
     _f d0 p q s0 C P Q:=by
   by_cases hp_le : p≤ 1+E.length
   · set e_small:=2+E.length - p - 1;set C':=w0 :: E.drop e_small;set Q':=1 :: E.take e_small
     have hperm' : (C' ++ [] ++ Q').Perm ([1,w0] ++ E):=by
       simp only [C',Q',append_nil]
       have h1 : ((w0 :: E.drop e_small) ++ (1 :: E.take e_small)).Perm
           (1 :: w0 :: (E.take e_small ++ E.drop e_small)):=by
         have p1 : ((w0 :: E.drop e_small) ++ (1 :: E.take e_small)).Perm
             (1 :: ((w0 :: E.drop e_small) ++ E.take e_small)):=perm_middle
         have p2 : ((w0 :: E.drop e_small) ++ E.take e_small).Perm
             (w0 :: (E.take e_small ++ E.drop e_small)):=by
           simp only [cons_append];exact List.Perm.cons w0 perm_append_comm
         exact p1.trans (List.Perm.cons 1 p2)
       rwa [take_append_drop] at h1
     have hC'_len : C'.length=p:=by simp [C',e_small];omega
     have hQ'_len : Q'.length=2+E.length - p:=by simp [Q',e_small];omega
     have hE_wt:=_Z (L:=E) (fun x hx => by have:=(hE_ev x hx).2;omega)
     have hE_fe : (E.filter (fun x => decide (Even x))).length=E.length :=
       congrArg List.length (filter_eq_self.mpr (fun x hx => decide_eq_true (hE_ev x hx).1))
     have hQ'_wt : (Q'.map (fun x => (x - 1) / 2)).sum≤ s0:=by
       have htake_le : ((E.take e_small).map (fun x => (x - 1) / 2)).sum ≤
           (E.map (fun x => (x - 1) / 2)).sum:=by
         have hsp : ((E.take e_small).map (fun x => (x - 1) / 2)).sum +
             ((E.drop e_small).map (fun x => (x - 1) / 2)).sum =
             (E.map (fun x => (x - 1) / 2)).sum:=by
           rw [← sum_append,← map_append,take_append_drop]
         omega
       simp only [Q',List.map_cons,List.sum_cons]
       have : 1≤ (w0 - 1) / 2:=by omega
       have : 2 * ((w0 - 1) / 2)+1=w0:=by rcases hw0_odd with ⟨t,ht⟩;omega
       simp only [List.sum_cons,sum_nil] at hsum_OE;omega
     have hC2' : _f d0 p q s0 C' [] Q':=by
       rw [show d0=p+q+s0 by omega]
       refine _a5 (by simp [C'])
         (fun x hx => by
           rcases List.mem_cons.mp hx with rfl | hxe
           · omega
           · exact (hE_ev x (mem_of_mem_drop hxe)).2)
         (by simp)
         (fun x hx => by
           rcases List.mem_cons.mp hx with rfl | hxe
           · omega
           · have:=(hE_ev x (mem_of_mem_take hxe)).2;omega)
         (fun h => absurd rfl h)
         (fun _ => ⟨1,by simp [Q'],⟨0,rfl⟩⟩)
         (by simp [hC'_len])
         (by rw [hC'_len,hQ'_len];omega)
         (by
           have h1 : ((E.drop e_small).filter (fun x => decide (Odd x))).length=0:=by
             rw [length_eq_zero_iff,filter_eq_nil_iff];intro x hx;simp [Nat.not_odd_iff_even.mpr (hE_ev x (mem_of_mem_drop hx)).1]
           have h2 : ((E.take e_small).filter (fun x => decide (Odd x))).length=0:=by
             rw [length_eq_zero_iff,filter_eq_nil_iff];intro x hx;simp [Nat.not_odd_iff_even.mpr (hE_ev x (mem_of_mem_take hx)).1]
           simp [C',Q',decide_eq_true hw0_odd,h1,h2])
         (by simp [hC'_len,hQ'_len];omega)
         (by have:=hperm'.sum_eq;simp only [sum_append,sum_nil] at this ⊢;omega)
     exact ⟨C',[],Q',by simp [C'],hperm',hC2'⟩
   · set C':=w0 :: E;set Q':=[1]
     have hperm' : (C' ++ [] ++ Q').Perm ([1,w0] ++ E):=by
       simp only [C',Q',append_nil];simpa using List.perm_append_singleton 1 (w0 :: E)
     have hC'_len : C'.length=1+E.length:=by simp [C'];omega
     have hq_ge : 3+E.length≤ q:=by omega
     have hC2' : _f d0 p q s0 C' [] Q':=by
       rw [show d0=p+q+s0 by omega]
       refine _a5 (by simp [C'])
         (fun x hx => by
           rcases List.mem_cons.mp hx with rfl | hxe
           · omega
           · exact (hE_ev x hxe).2)
         (by simp)
         (fun x hx => by simp [Q'] at hx;omega)
         (fun h => absurd rfl h)
         (fun _ => ⟨1,by simp [Q'],⟨0,rfl⟩⟩)
         (by simp [hC'_len];omega)
         (by simp [Q',hC'_len];omega)
         (by
           have h1 : (E.filter (fun x => decide (Odd x))).length=0:=by
             rw [length_eq_zero_iff,filter_eq_nil_iff];intro x hx;simp [Nat.not_odd_iff_even.mpr (hE_ev x hx).1]
           simp [C',Q',decide_eq_true hw0_odd,h1])
         (by simp [Q',hC'_len];omega)
         (by have:=hperm'.sum_eq;simp only [sum_append,sum_nil] at this ⊢;omega)
     exact ⟨C',[],Q',by simp [C'],hperm',hC2'⟩
 rcases hbuild with ⟨C,P,Q,hw0_C,hperm,hC2⟩;rcases _ao hw0_C with ⟨C',hCperm⟩;have h1:=hC2.perm hCperm (List.Perm.refl P) (List.Perm.refl Q);rcases h1.finish_opA_head delta with ⟨x,y,z,hx,hy,hz,hxyz,htr⟩
 refine _D (by omega) ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hx,show s0+delta=s by omega]
 · rw [hy]
   have hpa : ((w0 :: C') ++ P ++ Q).Perm ([1,w0] ++ E) :=
     ((hCperm.symm.append_right P).append_right Q).trans hperm
   have hm : ((((w0 :: C') ++ P ++ Q : List ℕ) : Multiset ℕ))=1::ₘw0::ₘE_m:=by
     rw [coe_eq_coe.mpr hpa];exact hOE_coe
   simp only [cons_append,_o] at hm ⊢
   have htail : (((C' ++ P ++ Q : List ℕ) : Multiset ℕ))=1::ₘE_m:=by
     have hm' : w0::ₘ(((C' ++ P ++ Q : List ℕ) : Multiset ℕ))=w0::ₘ(1::ₘE_m):=by
       rw [hm,cons_swap]
     exact (Multiset.cons_inj_right w0).mp hm'
   rw [htail,show w0+delta=w by omega,cons_swap,cons_erase hw_mem]
 · rw [hz,show 2+delta=v by omega,show d0 / 2 - 1=m by omega]

private lemma _bT {d p q s v w a m : ℕ}
   (hp3 : 3≤ p) (hpq : p≤ q) (hs2 : 2≤ s) (hd_eq : p+q+s=d)
   (hcard : (a+2)+(m+1)=p+q)
   (hF_card_ge : s+2≤ m+1)
   (hv_odd : Odd v) (hw_ev : Even w) (hw4 : 4≤ w) (hwv : w < v) (hws : w - 2≤ s)
   (hm1 : 1≤ m) (hLsum : 1+w+2 * a=d) (hFsum : v+2 * m=d) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘMultiset.replicate a 2 ∧
     fullCycleType z=v::ₘMultiset.replicate m 2 ∧
     x * y * z=1∧Transitive x y z:=by
 set delta:=w - 2;set d0:=d - 1 - delta;set s0:=s - delta;set v0:=v - delta
 have hv0_odd : Odd v0:=by
   rcases hv_odd with ⟨k1,hk1⟩;rcases hw_ev with ⟨k2,hk2⟩;exact ⟨k1 - (k2 - 1),by omega⟩
 have hv0_3 : 3≤ v0:=by
   rcases hv_odd with ⟨k1,hk1⟩;rcases hw_ev with ⟨k2,hk2⟩;omega
 by_cases hpm : p≤ m
 · set e_big:=p - 1;set e_small:=m - p;set C:=v0 :: List.replicate e_big 2;set Q:=1 :: List.replicate e_small 2
   have hC_len : C.length=e_big+1:=by simp [C]
   have hQ_len : Q.length=e_small+1:=by simp [Q]
   have hC2 : _f d0 p (q - 1) s0 C [] Q:=by
     rw [show d0=p+(q - 1)+s0 by omega]
     refine _a5 (by simp [C])
       (fun x hx => by simp [C] at hx;rcases hx with rfl | ⟨_,rfl⟩ <;> omega)
       (by simp)
       (fun x hx => by simp [Q] at hx;rcases hx with rfl | ⟨_,rfl⟩ <;> omega)
       (fun h => absurd rfl h)
       (fun _ => ⟨1,by simp [Q],⟨0,rfl⟩⟩)
       (by simp [hC_len,e_big];omega)
       (by
         have hwtQ : (Q.map (fun x => (x - 1) / 2)).sum=0:=by
           simp [Q,List.map_replicate]
         rw [hwtQ,hC_len,hQ_len];omega)
       (by
         have h1 : ((List.replicate e_big 2).filter (fun x => decide (Odd x))).length=0:=by
           rw [List.filter_replicate];simp
         have h2 : ((List.replicate e_small 2).filter (fun x => decide (Odd x))).length=0:=by
           rw [List.filter_replicate];simp
         simp only [C,Q,filter_cons,List.filter_nil,List.length_nil,
           decide_eq_true hv0_odd,show decide (Odd 1)=true by decide,
           ↓reduceIte,length_cons,h1,h2]
         omega)
       (by simp [hC_len,hQ_len,e_big,e_small];omega)
       (by simp [C,Q,e_big,e_small,smul_eq_mul];omega)
   rcases hC2.finish_black_leaf_inQ_and_opA_C delta with ⟨x,y,z,hx,hy,hz,hxyz,htr⟩;apply _Y
   refine _D (by omega) ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
   · rw [hx,show q - 1+1=q by omega,show s0+delta=s by omega]
   · rw [hy];simp only [append_nil,cons_append,← coe_add,_o];have hcoe : ∀ n : ℕ,((List.replicate n 2 : List ℕ) : Multiset ℕ)=Multiset.replicate n 2:=fun _ => rfl
     simp only [hcoe,show v0+delta=v by omega,show (1+1 : ℕ)=2 from rfl]
     have h2s : Multiset.replicate e_big 2+(2::ₘMultiset.replicate e_small 2) =
         Multiset.replicate m 2:=by
       have : m=(e_big+e_small)+1:=by omega
       rw [this,Multiset.replicate_succ,replicate_add];simp only [← singleton_add];abel
     rw [h2s]
   · rw [hz,show 2+delta=w by omega,show d0 / 2 - 1=a by omega]
 · by_cases hmq : m≤ q - 2
   · set C:=(v0 - 1) :: List.replicate m 2
     have hC_len : C.length=m+1:=by simp [C]
     have hv0m1_ev : Even (v0 - 1):=by rcases hv0_odd with ⟨t,ht⟩;exact ⟨t,by omega⟩
     have hC2 : _f d0 p (q - 1) s0 C [] []:=by
       rw [show d0=p+(q - 1)+s0 by omega]
       refine _a5 (by simp [C])
         (fun x hx => by simp [C] at hx;rcases hx with rfl | ⟨_,rfl⟩ <;> omega)
         (by simp) (by simp)
         (fun h => absurd rfl h) (fun h => absurd rfl h)
         (by simp [hC_len];omega)
         (by simp [hC_len];omega)
         (by
           have h1 : (C.filter (fun x => decide (Odd x))).length=0:=by
             rw [length_eq_zero_iff,filter_eq_nil_iff];intro x hx;simp [C] at hx;rcases hx with rfl | ⟨_,rfl⟩
             · simp [Nat.not_odd_iff_even.mpr hv0m1_ev]
             · decide
           simp [h1])
         (by simp [hC_len];omega)
         (by simp [C];omega)
     rcases hC2.finish_black_leaf_inC_and_opA_C delta with ⟨x,y,z,hx,hy,hz,hxyz,htr⟩;apply _Y
     refine _D (by omega) ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
     · rw [hx,show q - 1+1=q by omega,show s0+delta=s by omega]
     · rw [hy]
       simp only [append_nil,_o,show v0 - 1+1+delta=v by omega]
       rfl
     · rw [hz,show 2+delta=w by omega,show d0 / 2 - 1=a by omega]
   ·
     have hm_eq : m=p - 1:=by omega
     have hq_eq : q=p+1:=by omega
     have ha_eq : a=p - 1:=by omega
     have hs0_eq : s0=0:=by omega
     have hw_eq : w=s+2:=by omega
     have hv_eq : v=s+3:=by omega
     have hs_ev : Even s:=by rcases hw_ev with ⟨t,ht⟩;exact ⟨t - 1,by omega⟩
     have hL'_ev : ∀ x ∈ w::ₘMultiset.replicate a 2,Even x∧2≤ x:=fun x hx => by
       rcases Multiset.mem_cons.mp hx with rfl | hx2
       · exact ⟨hw_ev,by omega⟩
       · rw [Multiset.mem_replicate] at hx2;rcases hx2 with ⟨_,rfl⟩;exact ⟨⟨1,rfl⟩,le_rfl⟩
     have hF'_ev : ∀ y ∈ Multiset.replicate m 2,Even y∧2≤ y:=fun y hy => by
       rw [Multiset.mem_replicate] at hy;rcases hy with ⟨_,rfl⟩;exact ⟨⟨1,rfl⟩,le_rfl⟩
     have hLsum' : 1+(w::ₘMultiset.replicate a 2).sum=d:=by
       simp only [Multiset.sum_cons,sum_replicate,smul_eq_mul];omega
     have hFsum' : v+(Multiset.replicate m 2).sum=d:=by
       simp only [sum_replicate,smul_eq_mul];omega
     have hcard' : ((w::ₘMultiset.replicate a 2).card+1)+((Multiset.replicate m 2).card+1)=p+q:=by
       simp;omega
     by_cases hmod : (2 * p - s - 2) % 4=0
     · set kb:=(2 * p - s - 2) / 4;set kc:=q - 1 - kb
       have hsplit : (w::ₘMultiset.replicate a 2).erase w =
           Multiset.replicate kb 2+Multiset.replicate (a - kb) 2:=by
         rw [erase_cons_head,← replicate_add];congr 1;omega
       rcases _ac (f1:=q) (f2:=p) (w:=w) (w1:=s+1) (w2:=1)
           (kb:=kb) (kc:=kc) (S_L:=Multiset.replicate kb 2)
           (R_L:=Multiset.replicate (a - kb) 2)
           (by omega) (by omega) (by omega) (by omega) hv_odd (by omega) hL'_ev hF'_ev hLsum' hFsum'
           (mem_cons_self _ _) (by omega) (by omega) ⟨0,rfl⟩ hsplit (by simp)
           (by simp only [sum_replicate,smul_eq_mul];omega)
           (by omega) (by omega) (by rw [count_replicate_self];omega)
           (by omega) (by omega) (Or.inl rfl) with
         ⟨x,y,z,hx,hy,hz,hxyz,htr⟩
       exact ⟨x,y,z,by rw [hx,cons_swap],hy,hz,hxyz,htr⟩
     · by_cases hs4 : 4≤ s
       · set kb:=(2 * p - s) / 4;set kc:=q - 1 - kb
         have hmod2 : (2 * p - s) % 4=0:=by rcases hs_ev with ⟨t,rfl⟩;omega
         have hsplit : (w::ₘMultiset.replicate a 2).erase w =
             Multiset.replicate kb 2+Multiset.replicate (a - kb) 2:=by
           rw [erase_cons_head,← replicate_add];congr 1;omega
         rcases _ac (f1:=q) (f2:=p) (w:=w) (w1:=s - 1) (w2:=3)
             (kb:=kb) (kc:=kc) (S_L:=Multiset.replicate kb 2)
             (R_L:=Multiset.replicate (a - kb) 2)
             (by omega) (by omega) (by omega) (by omega) hv_odd (by omega) hL'_ev hF'_ev hLsum' hFsum'
             (mem_cons_self _ _) (by omega) (by omega) ⟨1,rfl⟩ hsplit (by simp)
             (by simp only [sum_replicate,smul_eq_mul];omega)
             (by omega) (by omega) (by rw [count_replicate_self];omega)
             (by omega) (by omega) (Or.inr (Or.inr (by rw [count_replicate_self];omega))) with
           ⟨x,y,z,hx,hy,hz,hxyz,htr⟩
         exact ⟨x,y,z,by rw [hx,cons_swap],hy,hz,hxyz,htr⟩
       · have hs_eq2 : s=2:=by rcases hs_ev with ⟨t,rfl⟩;omega
         have hp_odd : Odd p:=by
           rcases Nat.even_or_odd p with ⟨t,rfl⟩ | h
           · omega
           · exact h
         exact _aO (k:=(p - 3) / 2)
           (by rcases hp_odd with ⟨t,rfl⟩;omega) hs2 hd_eq hcard' hv_odd (by omega)
           hL'_ev hF'_ev hLsum' hFsum' ⟨w,mem_cons_self _ _,hw4⟩
           (by rw [Multiset.count_cons_of_ne (by omega : 2≠ w),count_replicate_self];omega)
           (by rw [count_replicate_self];omega)

private lemma _bY {d p q s v : ℕ} {L' F' : Multiset ℕ}
   (hp3 : 3≤ p) (_hs2 : 2≤ s) (hd_eq : p+q+s=d)
   (hcard : (L'.card+1)+(F'.card+1)=p+q)
   (hL' : ∀ x ∈ L',Even x∧2≤ x) (hF' : ∀ y ∈ F',Even y∧2≤ y)
   (hLsum : 1+L'.sum=d) (hFsum : v+F'.sum=d)
   (hp_lt : p - 1 < L'.card)
   (hv_ge : _aN (L'.sort (· ≤ ·)) (p - 1)+3≤ v)
   (hd1_ge : _aN (L'.sort (· ≤ ·)) (p - 1)+q+1≤ d) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘL'∧fullCycleType z=v::ₘF' ∧
     x * y * z=1∧Transitive x y z:=by
 set SL:=L'.sort (· ≤ ·);have hSL_len : SL.length=L'.card:=length_sort _;set C2_l:=SL.take (p - 1);set C1_l:=SL.drop (p - 1);set C2 : Multiset ℕ := (C2_l : Multiset ℕ);set C1_rem : Multiset ℕ := (C1_l : Multiset ℕ)
 have hsplit : C2+C1_rem=L':=by
   rw [show C2+C1_rem=((C2_l ++ C1_l : List ℕ) : Multiset ℕ) from by rw [coe_add]]
   rw [take_append_drop];exact L'.sort_eq (· ≤ ·)
 set v2:=C2.sum
 have hv2_eq : v2=_aN SL (p - 1):=by simp [v2,C2,C2_l,_aN]
 have hC2_card : C2.card=p - 1:=by simp [C2,C2_l,hSL_len];omega
 have hC1_card : C1_rem.card=L'.card - (p - 1):=by
   have:=congrArg Multiset.card hsplit;rw [card_add,hC2_card] at this;omega
 have hC2_pos : ∀ x ∈ C2,0 < x:=fun x hx => by
   have hxL : x ∈ L':=by rw [← hsplit];exact mem_add.mpr (Or.inl hx)
   have:=(hL' x hxL).2;omega
 have hC1_pos : ∀ x ∈ C1_rem,0 < x:=fun x hx => by
   have hxL : x ∈ L':=by rw [← hsplit];exact mem_add.mpr (Or.inr hx)
   have:=(hL' x hxL).2;omega
 set v1:=v - v2;set d1:=d - v2
 have hv2_ge : 2 * (p - 1)≤ v2:=by
   have hge:=_a (s:=C2) (m:=2) (fun x hx => by
     have hxL : x ∈ L':=by rw [← hsplit];exact mem_add.mpr (Or.inl hx)
     exact (hL' x hxL).2)
   omega
 have hv2_pos : 0 < v2:=by omega
 have hT2_gcd : ({v2}+C2).gcd * (1+C2.card - 1)≤ v2:=by
   have h1 : ∀ x ∈ C2,({v2}+C2).gcd≤ x:=fun x hx =>
     _q (hC2_pos x hx) (gcd_dvd (mem_add.mpr (Or.inr hx)))
   have h2:=_a h1
   rw [hC2_card,show 1+(p - 1) - 1=p - 1 by omega]
   rw [hC2_card] at h2;simpa [v2,Nat.mul_comm] using h2
 have hT2 : _F v2 (v2::ₘ0) C2 :=
   _U p (by simp [hC2_card];omega)
     cons_ne_zero (Multiset.card_pos.mp (by omega))
     (fun x hx => by simp at hx;subst hx;exact hv2_pos) hC2_pos
     (by simp) rfl
     (by simpa [hC2_card,show 1+(p - 1) - 1=p - 1 by omega] using hT2_gcd)
 have hT1_gcd : ((v1::ₘF')+(1::ₘC1_rem)).gcd=1 :=
   _M (by simp)
 have hT1 : _t d1 (v1::ₘF') (1::ₘC1_rem) v1 :=
   _W (q+1) (by simp [hC1_card];omega)
     cons_ne_zero (by omega)
     (fun y hy => by have:=(hF' y hy).2;omega)
     (fun x hx => by
       rcases Multiset.mem_cons.mp hx with rfl | hx1
       · omega
       · exact hC1_pos x hx1)
     (by omega) (by
       have:=congrArg Multiset.sum hsplit;rw [sum_add] at this
       simp only [Multiset.sum_cons];omega)
     (by omega) (by rw [hT1_gcd,one_mul];omega) (Or.inl (by omega))
 have hgl:=_aA (p:=q) (q:=p) (w₁ := v1) (w₂ := v2)
   (b₁_rem:=F') (b₂_rem:=0) (c₁ := 1::ₘC1_rem) (c₂ := C2)
   (by simp [hC1_card];omega) (by simp [hC2_card];omega)
   (by omega) (by omega) (by omega) hT1 hT2
 rcases hgl with ⟨x,y,z,hx,hy,hz,hxyz,htr⟩;apply _Y
 refine _D (by omega) ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hx,cons_swap]
   congr 2;congr 1;dsimp only [d1];omega
 · rw [hy,Multiset.add_zero,show v1+v2=v by omega]
 · rw [hz]
   rw [show (1::ₘC1_rem)+C2=1::ₘ(C2+C1_rem) by
     simp only [← singleton_add];abel,hsplit]

private lemma _bM {α : Type*} (wt : α → ℕ) (chunks : List α) {n2 s0 T W : ℕ}
   (hs0_le : s0≤ T) (hs0_ev : Even (T - s0))
   (hW : W≤ 2 * n2+2)
   (hwt_ev : ∀ c ∈ chunks,Even (wt c))
   (hwt_le : ∀ c ∈ chunks,wt c≤ W)
   (htot : T≤ s0+(chunks.map wt).sum+2 * n2) :
   ∃ j≤ chunks.length,
     let s:=s0+((chunks.take j).map wt).sum
     T≤ s+2 * n2∧s≤ T∧Even (T - s)∧(s=s0∨s+2 * n2+2≤ T+W):=by
 let g : ℕ → ℕ := fun j => s0+((chunks.take j).map wt).sum
 have hg_ev : ∀ j≤ chunks.length,Even (g j - s0):=by
   intro j _
   have : g j - s0=((chunks.take j).map wt).sum:=by simp [g]
   rw [this]
   have hsub : ∀ l : List α,(∀ c ∈ l,Even (wt c))→ Even (l.map wt).sum:=by
     intro l hl;induction l with
     | nil => exact ⟨0,rfl⟩
     | cons a t ih =>
       rw [List.map_cons,List.sum_cons]
       exact (hl a (by simp)).add (ih (fun c hc => hl c (by simp [hc])))
   exact hsub _ (fun c hc => hwt_ev c (mem_of_mem_take hc))
 by_cases h0 : T≤ s0+2 * n2
 · exact ⟨0,Nat.zero_le _,by simp [h0],hs0_le,hs0_ev,Or.inl (by simp)⟩
 · have hlt0 : g 0+2 * n2 < T:=by simp [g];omega
   rcases _bm (P:=fun j => g j+2 * n2 < T) (Nat.zero_le chunks.length) hlt0 with
     ⟨j,_,hj_le,hgj,hj_max⟩
   have hjl : j < chunks.length:=by
     by_contra hge
     have hjeq : j=chunks.length:=by omega
     subst hjeq
     have : g chunks.length=s0+(chunks.map wt).sum:=by simp only [g,List.take_length]
     omega
   have hstep : g (j+1)=g j+wt (chunks[j]'hjl):=by
     simp only [g,List.take_succ_eq_append_getElem hjl,map_append,sum_append,
       List.map_singleton,List.sum_singleton]
     omega
   have hnext_ge : T≤ g (j+1)+2 * n2:=by have:=hj_max hjl;omega
   have hgj_ev : Even (T - g j):=by
     rcases hs0_ev with ⟨a,ha⟩;rcases hg_ev j hj_le with ⟨b,hb⟩
     have hge_s0 : s0≤ g j:=by simp [g]
     exact ⟨a - b,by omega⟩
   have hgj_le2 : g j+2 * n2+2≤ T:=by
     rcases hgj_ev with ⟨a,ha⟩;omega
   have hwt_j:=hwt_le (chunks[j]'hjl) (List.getElem_mem hjl)
   have hnext_le : g (j+1)≤ T:=by omega
   have hnext_ev : Even (T - g (j+1)):=by
     rcases hgj_ev with ⟨a,ha⟩;rcases hwt_ev (chunks[j]'hjl) (List.getElem_mem hjl) with ⟨b,hb⟩
     exact ⟨a - b,by omega⟩
   exact ⟨j+1,by omega,hnext_ge,hnext_le,hnext_ev,Or.inr (by change g (j+1)+2 * n2+2≤ T+W;omega)⟩

private def _bv : List ℕ → List (List ℕ)
 | a :: b :: rest => [a,b] :: _bv rest
 | _ => []

private lemma _aP (L : List ℕ) :
   ∃ rem : List ℕ,rem.length≤ 1∧((_bv L).flatten ++ rem).Perm L ∧
     (∀ x ∈ rem,x ∈ L):=by
 match L with
 | [] => exact ⟨[],by simp,List.Perm.refl _,by simp⟩
 | [a] => exact ⟨[a],by simp,List.Perm.refl _,by simp⟩
 | a :: b :: rest =>
   rcases _aP rest with ⟨rem,hlen,hperm,hmem⟩
   refine ⟨rem,hlen,?_,fun x hx => by simp [hmem x hx]⟩
   simpa [_bv] using (hperm.cons b).cons a

private lemma _aG {L : List ℕ} {c : List ℕ} (hc : c ∈ _bv L) :
   ∃ a b,c=[a,b]∧a ∈ L∧b ∈ (L : Multiset ℕ).erase a:=by
 match L with
 | [] => simp [_bv] at hc
 | [_] => simp [_bv] at hc
 | a :: b :: rest =>
   simp only [_bv,List.mem_cons] at hc;rcases hc with rfl | hcr
   · refine ⟨a,b,rfl,by simp,?_⟩
     rw [_o,erase_cons_head,_o];exact mem_cons_self b _
   · rcases _aG hcr with ⟨x,y,rfl,hx,hy⟩
     refine ⟨x,y,rfl,by simp [hx],?_⟩
     have hsub : (rest : Multiset ℕ)≤ (a :: b :: rest : Multiset ℕ):=by
       simp only [_o];exact le_trans (Multiset.le_cons_self _ _) (Multiset.le_cons_self _ _)
     exact Multiset.mem_of_le (Multiset.erase_le_erase x hsub) hy

private lemma _aq {M : Multiset ℕ} {n2 T W : ℕ}
   (hM : ∀ x ∈ M,Even x∧4≤ x)
   (hW : W≤ 2 * n2+2)
   (hstep_ev : ∀ x ∈ M,Even (x / 2+1)→ x / 2+1≤ W)
   (hstep_odd : ∀ x ∈ M,∀ y ∈ M.erase x,Odd (x / 2+1)→ Odd (y / 2+1) →
     (x / 2+1)+(y / 2+1)≤ W)
   (hT_parity : Even T ∨ ∃ a ∈ M,Odd (a / 2+1)∧a / 2+1≤ T)
   (htot_even : ∀ rem : ℕ,(rem=0∨rem ∈ M) →
     T≤ (M.map (fun x => x / 2+1)).sum - (if rem=0 then 0 else rem / 2+1)+2 * n2) :
   ∃ S R : Multiset ℕ,M=S+R ∧
     let s:=(S.map (fun x => x / 2+1)).sum
     T≤ s+2 * n2∧s≤ T∧Even (T - s) ∧
     ((Even T∧s=0)∨(∃ a ∈ M,Odd (a / 2+1)∧s=a / 2+1)∨s+2 * n2+2≤ T+W):=by
 have hbase : ∃ (S0 M1 : Multiset ℕ),M=S0+M1 ∧
     (S0.map (fun x => x / 2+1)).sum≤ T ∧
     Even (T - (S0.map (fun x => x / 2+1)).sum) ∧
     ((Even T∧(S0.map (fun x => x / 2+1)).sum=0) ∨
       ∃ a ∈ M,Odd (a / 2+1)∧(S0.map (fun x => x / 2+1)).sum=a / 2+1):=by
   by_cases hTev : Even T
   · exact ⟨0,M,(zero_add M).symm,Nat.zero_le _,by simpa using hTev,Or.inl ⟨hTev,by simp⟩⟩
   · rcases hT_parity with hTev' | ⟨a,ha,ha_odd,ha_le⟩
     · exact absurd hTev' hTev
     · refine ⟨{a},M.erase a,(cons_erase ha).symm,by simpa using ha_le,?_,
         Or.inr ⟨a,ha,ha_odd,by simp⟩⟩
       simp only [Multiset.map_singleton,Multiset.sum_singleton];have hTodd:=Nat.not_even_iff_odd.mp hTev
       rcases hTodd with ⟨k1,hk1⟩;rcases ha_odd with ⟨k2,hk2⟩;exact ⟨k1 - k2,by omega⟩
 rcases hbase with ⟨S0,M1,hM_eq,hs0_le,hs0_ev,hs0_tag⟩;set L1:=M1.sort (· ≤ ·);have hL1_coe : (L1 : Multiset ℕ)=M1:=M1.sort_eq (· ≤ ·);set E1:=L1.filter (fun x => decide (Even (x / 2+1)));set O1:=L1.filter (fun x => decide (Odd (x / 2+1)))
 have hL1_perm : (E1 ++ O1).Perm L1:=by
   have haux : ∀ l : List ℕ,
       l.Perm (l.filter (fun x => decide (Odd (x / 2+1))) ++ l.filter (fun x => decide (Even (x / 2+1)))):=by
     intro l;induction l with
     | nil => simp
     | cons a t ih =>
       simp only [filter_cons]
       by_cases he : Even (a / 2+1)
       · have hno : ¬ Odd (a / 2+1):=Nat.not_odd_iff_even.mpr he;simp only [decide_eq_true he,decide_eq_false hno,↓reduceIte,Bool.false_eq_true];exact (ih.cons a).trans perm_middle.symm
       · have ho : Odd (a / 2+1):=Nat.not_even_iff_odd.mp he;simp only [decide_eq_false he,decide_eq_true ho,↓reduceIte,Bool.false_eq_true,cons_append];exact ih.cons a
   exact perm_append_comm.trans (haux L1).symm
 have hO1_le_M : (O1 : Multiset ℕ)≤ M:=by
   have h1 : (O1 : Multiset ℕ)≤ (L1 : Multiset ℕ):=by
     rw [← coe_eq_coe.mpr hL1_perm,← coe_add];exact Multiset.le_add_left _ _
   rw [hL1_coe] at h1
   exact le_trans h1 (by rw [hM_eq];exact Multiset.le_add_left _ _)
 rcases _aP O1 with ⟨rem,hrem_len,hrem_perm,hrem_mem⟩;set chunks : List (List ℕ):=E1.map (fun x => [x]) ++ _bv O1;let cwt : List ℕ → ℕ := fun c => (c.map (fun x => x / 2+1)).sum
 have hc_ev : ∀ c ∈ chunks,Even (cwt c):=by
   intro c hc;rcases mem_append.mp hc with hcE | hcO
   · rcases List.mem_map.mp hcE with ⟨x,hx,rfl⟩;simpa [cwt] using of_decide_eq_true (List.mem_filter.mp hx).2
   · rcases _aG hcO with ⟨a,b,rfl,ha,hb⟩;have hb_in : b ∈ O1:=mem_of_mem_erase hb;have hoa:=of_decide_eq_true (List.mem_filter.mp ha).2;have hob:=of_decide_eq_true (List.mem_filter.mp hb_in).2;simp only [cwt,List.map_cons,List.map_nil,List.sum_cons,sum_nil,add_zero];exact hoa.add_odd hob
 have hc_le : ∀ c ∈ chunks,cwt c≤ W:=by
   intro c hc;rcases mem_append.mp hc with hcE | hcO
   · rcases List.mem_map.mp hcE with ⟨x,hx,rfl⟩
     have hxM : x ∈ M:=by
       rw [hM_eq];apply mem_add.mpr;right;rw [← hL1_coe];exact (List.mem_filter.mp hx).1
     simpa [cwt] using hstep_ev x hxM (of_decide_eq_true (List.mem_filter.mp hx).2)
   · rcases _aG hcO with ⟨a,b,rfl,ha,hb⟩;have hb_in : b ∈ O1:=mem_of_mem_erase hb;have haM : a ∈ M:=Multiset.mem_of_le hO1_le_M ha;have hbM : b ∈ M.erase a:=Multiset.mem_of_le (Multiset.erase_le_erase a hO1_le_M) hb;simp only [cwt,List.map_cons,List.map_nil,List.sum_cons,sum_nil,add_zero]
     exact hstep_odd a haM b hbM
       (of_decide_eq_true (List.mem_filter.mp ha).2) (of_decide_eq_true (List.mem_filter.mp hb_in).2)
 have hflat_perm : (chunks.flatten ++ rem).Perm L1:=by
   have hmap_sing : ∀ l : List ℕ,(l.map (fun x => [x])).flatten=l:=by
     intro l;induction l with
     | nil => rfl
     | cons a t ih => simp [ih]
   have h1 : chunks.flatten=E1 ++ (_bv O1).flatten:=by
     simp [chunks,List.flatten_append,hmap_sing]
   rw [h1,append_assoc];exact (List.Perm.append_left E1 hrem_perm).trans hL1_perm
 have hwt_flat_aux : ∀ cs : List (List ℕ),(cs.map cwt).sum=(cs.flatten.map (fun x => x / 2+1)).sum:=by
   intro cs;induction cs with
   | nil => simp
   | cons c rest ih =>
     simp only [List.map_cons,List.sum_cons,List.flatten_cons,map_append,sum_append,cwt,ih]
 have hwt_flat : (chunks.map cwt).sum=(chunks.flatten.map (fun x => x / 2+1)).sum :=
   hwt_flat_aux chunks
 have htot : T≤ (S0.map (fun x => x / 2+1)).sum+(chunks.map cwt).sum+2 * n2:=by
   rw [hwt_flat]
   have hsum_all : (S0.map (fun x => x / 2+1)).sum +
       (chunks.flatten.map (fun x => x / 2+1)).sum +
       (rem.map (fun x => x / 2+1)).sum=(M.map (fun x => x / 2+1)).sum:=by
     have h1 : (chunks.flatten.map (fun x => x / 2+1)).sum +
         (rem.map (fun x => x / 2+1)).sum=(L1.map (fun x => x / 2+1)).sum:=by
       rw [← sum_append,← map_append];exact (hflat_perm.map _).sum_eq
     have h2 : (L1.map (fun x => x / 2+1)).sum=(M1.map (fun x => x / 2+1)).sum:=by
       rw [← sum_coe,← map_coe,hL1_coe]
     rw [hM_eq,map_add,sum_add];omega
   rcases rem with _ | ⟨r0,_ | _⟩
   · have:=htot_even 0 (Or.inl rfl);simp at hsum_all this ⊢;omega
   · have hrM : r0 ∈ M:=by
       rw [hM_eq];apply mem_add.mpr;right;rw [← hL1_coe]
       exact (List.mem_filter.mp (hrem_mem r0 (by simp))).1
     have hr0_ne : r0≠ 0:=by have:=(hM r0 hrM).2;omega
     have:=htot_even r0 (Or.inr hrM);rw [if_neg hr0_ne] at this;simp only [List.map_singleton,List.sum_singleton] at hsum_all;omega
   · simp at hrem_len
 rcases _bM cwt chunks hs0_le hs0_ev hW hc_ev hc_le htot with
   ⟨j,_,hge,hle,hev,hfirst⟩
 set P_flat:=(chunks.take j).flatten;set R_flat:=(chunks.drop j).flatten ++ rem
 have hPR_perm : (P_flat ++ R_flat).Perm L1:=by
   have : P_flat ++ R_flat=chunks.flatten ++ rem:=by
     simp only [P_flat,R_flat,← append_assoc,← List.flatten_append,take_append_drop]
   rw [this];exact hflat_perm
 have hP_wt : ((P_flat : Multiset ℕ).map (fun x => x / 2+1)).sum=((chunks.take j).map cwt).sum:=by
   rw [map_coe,sum_coe,← hwt_flat_aux (chunks.take j)]
 refine ⟨S0+(P_flat : Multiset ℕ),(R_flat : Multiset ℕ),?_,?_,?_,?_,?_⟩
 · rw [hM_eq,add_assoc]
   congr 1
   rw [← hL1_coe,← coe_eq_coe.mpr hPR_perm,coe_add]
 · simp only [map_add,sum_add,hP_wt];exact hge
 · simp only [map_add,sum_add,hP_wt];exact hle
 · simp only [map_add,sum_add,hP_wt];exact hev
 · simp only [map_add,sum_add,hP_wt];rcases hfirst with h0 | hstep
   · rcases hs0_tag with ⟨hTev,h0s⟩ | ⟨a,ha,ha_odd,has⟩
     · exact Or.inl ⟨hTev,by omega⟩
     · exact Or.inr (Or.inl ⟨a,ha,ha_odd,by omega⟩)
   · exact Or.inr (Or.inr hstep)

private lemma _bH {d f1 f2 s v u u1 u2 kb kc : ℕ}
   {L' F' S_F R_F : Multiset ℕ}
   (hf1_ge2 : 2≤ f1) (hf2_ge2 : 2≤ f2) (hd_eq : f1+f2+s=d)
   (hcard : (L'.card+1)+(F'.card+1)=f1+f2)
   (hv_odd : Odd v) (hv3 : 3≤ v)
   (hL' : ∀ x ∈ L',Even x∧2≤ x) (hF' : ∀ y ∈ F',Even y∧2≤ y)
   (hLsum : 1+L'.sum=d) (hFsum : v+F'.sum=d)
   (hu_mem : u ∈ F') (hu_eq : u1+u2=u) (hu1_3 : 3≤ u1) (hu2_odd : Odd u2)
   (hSF_split : F'.erase u=S_F+R_F)
   (hSF_card : S_F.card=kb) (hSF_sum : u1+S_F.sum=1+2 * kc)
   (hk_sum : kb+kc=f1 - 1) (hkc_le : kc≤ L'.count 2)
   (hL_rem_pos : kc < L'.card)
   (hd1_ge : f1+1≤ 1+2 * kc) (hd1_le : 1+2 * kc≤ d - (f2 - 1))
   (hg2_one : u2=1∨2 ∈ R_F∨kc < L'.count 2) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘL'∧fullCycleType z=v::ₘF' ∧
     x * y * z=1∧Transitive x y z:=by
 rcases _R hkc_le with ⟨L_rem,hL_rem⟩;set d1:=1+2 * kc;set d2:=d - d1
 have hT1_gcd : ((u1::ₘS_F)+(1::ₘMultiset.replicate kc 2)).gcd=1 :=
   _M (by simp)
 have hT1 : _t d1 (u1::ₘS_F) (1::ₘMultiset.replicate kc 2) u1 :=
   _W (f1+1) (by simp [hSF_card];omega)
     cons_ne_zero (by omega)
     (fun y hy => by
       have hyF : y ∈ F':=mem_of_mem_erase
         (by rw [hSF_split];exact mem_add.mpr (Or.inl hy))
       have:=(hF' y hyF).2;omega)
     (fun x hx => by
       rcases Multiset.mem_cons.mp hx with rfl | hx2
       · omega
       · rw [Multiset.mem_replicate] at hx2;omega)
     hSF_sum (by simp [d1,Nat.mul_comm])
     (by omega) (by rw [hT1_gcd,one_mul];omega) (Or.inl hu1_3)
 have hT2_gcd : ((u2::ₘv::ₘR_F)+L_rem).gcd=1:=by
   rcases hg2_one with rfl | h2R | hkc_lt
   · exact _M (by simp)
   · exact _Q (by simp [h2R]) (by simp) hu2_odd
   · have h2L : 2 ∈ L_rem:=by
       have hcnt:=congrArg (Multiset.count 2) hL_rem;rw [count_add,count_replicate_self] at hcnt
       exact count_pos.mp (by omega)
     exact _Q (by simp [h2L]) (by simp) hu2_odd
 have hRF_card : R_F.card+kb+1=F'.card:=by
   have h1:=congrArg Multiset.card hSF_split;have h2:=card_erase_add_one hu_mem;rw [card_add,hSF_card] at h1;omega
 have hLrem_card : L_rem.card+kc=L'.card:=by
   have:=congrArg Multiset.card hL_rem;simp at this;omega
 have hRF_sum : u2+v+R_F.sum=d2:=by
   have h1:=congrArg Multiset.sum hSF_split;have h2:=sum_erase hu_mem;rw [sum_add] at h1;omega
 have hLrem_sum : L_rem.sum=d2:=by
   have:=congrArg Multiset.sum hL_rem;simp at this;omega
 have hT2 : _F d2 (u2::ₘv::ₘR_F) L_rem :=
   _U f2 (by simp;omega)
     cons_ne_zero (Multiset.card_pos.mp (by omega))
     (fun y hy => by
       rcases Multiset.mem_cons.mp hy with rfl | hy1
       · rcases hu2_odd with ⟨t,rfl⟩;omega
       · rcases Multiset.mem_cons.mp hy1 with rfl | hyR
         · omega
         · have hyF : y ∈ F':=mem_of_mem_erase
             (by rw [hSF_split];exact mem_add.mpr (Or.inr hyR))
           have:=(hF' y hyF).2;omega)
     (fun x hx => by
       have hxL : x ∈ L':=by rw [hL_rem];exact mem_add.mpr (Or.inr hx)
       have:=(hL' x hxL).2;omega)
     (by simp only [Multiset.sum_cons];omega) hLrem_sum
     (by rw [hT2_gcd,one_mul];simp;omega)
 have hgl:=_aA (p:=f1) (q:=f2) (w₁ := u1) (w₂ := u2)
   (b₁_rem:=S_F) (b₂_rem:=v::ₘR_F) (c₁ := 1::ₘMultiset.replicate kc 2) (c₂ := L_rem)
   (by simp [hSF_card];omega) (by simp;omega)
   (by omega) (by omega) hf2_ge2 hT1 hT2
 rcases hgl with ⟨x,y,z,hx,hy,hz,hxyz,htr⟩;apply _Y
 refine _D (by omega) ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hx];congr 2;congr 1;omega
 · rw [hy,hu_eq];have hcons:=cons_erase hu_mem;rw [hSF_split] at hcons;rw [← hcons];simp only [← singleton_add];abel
 · rw [hz,hL_rem];simp only [← singleton_add];abel

private lemma _G {M : Multiset ℕ} (hM : ∀ x ∈ M,Even x∧2≤ x) :
   M=Multiset.replicate (M.count 2) 2+M.filter (4≤ ·):=by
 ext x
 rw [count_add,count_replicate,Multiset.count_filter]
 by_cases hx2 : x=2
 · subst hx2;simp
 · by_cases hx4 : 4≤ x
   · simp [Ne.symm hx2,hx4]
   · simp only [Ne.symm hx2,hx4,↓reduceIte,zero_add];rw [count_eq_zero];intro hxm;rcases (hM x hxm).1 with ⟨k,rfl⟩;have:=(hM (k+k) hxm).2;omega

private lemma _O {M : Multiset ℕ} (hM : ∀ x ∈ M,Even x) :
   2 * (M.map (fun x => x / 2+1)).sum=M.sum+2 * M.card:=by
 induction M using Multiset.induction with
 | empty => simp
 | cons a t ih =>
   have ha:=hM a (mem_cons_self a t);have iht:=ih (fun x hx => hM x (Multiset.mem_cons_of_mem hx));rcases ha with ⟨k,rfl⟩;simp only [Multiset.map_cons,Multiset.sum_cons,card_cons];omega

private lemma _ak {d p q s v l2 f2 w w1 w2 T : ℕ}
   {L' F' L_ge4 M : Multiset ℕ}
   (hp4 : 4≤ p) (hpq : p≤ q) (_hs2 : 2≤ s) (hd_eq : p+q+s=d)
   (hcard : (L'.card+1)+(F'.card+1)=p+q)
   (hL_card_ge : s+2≤ L'.card+1) (_hF_card_ge : s+2≤ F'.card+1)
   (hv_odd : Odd v) (hv3 : 3≤ v)
   (hL' : ∀ x ∈ L',Even x∧2≤ x) (hF' : ∀ y ∈ F',Even y∧2≤ y)
   (hLsum : 1+L'.sum=d) (hFsum : v+F'.sum=d)
   (hl2_eq : l2=L'.count 2)
   (hL_sp : L'=Multiset.replicate l2 2+L_ge4)
   (hF'_rep : F'=Multiset.replicate f2 2)
   (hL_sum_sp : 2 * l2+L_ge4.sum=L'.sum)
   (hL_card_sp : l2+L_ge4.card=L'.card)
   (hF_card_sp : f2=F'.card) (hFsum_2 : v+2 * f2=d)
   (hl2_ge2 : 2≤ l2) (hL_ge4_2 : 2≤ L_ge4.card)
   (h5 : ¬ (p - 1 < L'.card∧_aN (L'.sort (· ≤ ·)) (p - 1)+3≤ v ∧
     _aN (L'.sort (· ≤ ·)) (p - 1)+q+1≤ d))
   (h6 : ¬ (v - 2≤ s∧v < w))
   (hw_fmem : w ∈ L_ge4) (hw_mem : w ∈ L') (hw4 : 4≤ w) (hw_ev : Even w)
   (hM_eq : M=L_ge4.erase w) (hM_card : M.card+1=L_ge4.card) (hM_sum : w+M.sum=L_ge4.sum)
   (hM_ev4 : ∀ x ∈ M,Even x∧4≤ x) (hM_le_w : ∀ x ∈ M,x≤ w)
   (hL_ge4_4 : L_ge4.card * 4≤ L_ge4.sum)
   (hstep_ev : ∀ x ∈ M,Even (x / 2+1)→ x / 2+1≤ 2 * l2+2)
   (hstep_odd : ∀ x ∈ M,∀ y ∈ M.erase x,Odd (x / 2+1)→ Odd (y / 2+1) →
     (x / 2+1)+(y / 2+1)≤ 2 * l2+2)
   (hw12 : w1+w2=w) (hw13 : 3≤ w1) (hw2o : Odd w2) (hw2_13 : w2=1∨w2=3)
   (hT_eq : 2 * T+w1+1=2 * (q - 1))
   (hT_par : Even T ∨ ∃ a ∈ M,Odd (a / 2+1)∧a / 2+1≤ T) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘL'∧fullCycleType z=v::ₘF' ∧
     x * y * z=1∧Transitive x y z:=by
 have htot_even : ∀ rem : ℕ,(rem=0∨rem ∈ M) →
     T≤ (M.map (fun x => x / 2+1)).sum - (if rem=0 then 0 else rem / 2+1)+2 * l2:=by
   clear h5 hstep_ev hstep_odd hT_par;intro rem hrem;have hM_wt:=_O (M:=M) (fun x hx => (hM_ev4 x hx).1);rcases hrem with rfl | hrm
   · simp only [↓reduceIte,Nat.sub_zero];omega
   · have hr0 : rem≠ 0:=by have:=(hM_ev4 rem hrm).2;omega
     rw [if_neg hr0];have hr_le_w : rem≤ w:=hM_le_w rem hrm;have hr_4 : 4≤ rem:=(hM_ev4 rem hrm).2
     have hrem_bd : rem≤ (v - 2)+2 * p - 7:=by
       by_cases hvs : v - 2≤ s
       · have hvw : w < v:=by
           by_contra hle
           have hlt : v < w:=by rcases hw_ev with ⟨a,rfl⟩;rcases hv_odd with ⟨b,rfl⟩;omega
           exact h6 ⟨hvs,hlt⟩
         omega
       · have h2rem : (w - 2)+(rem - 2)≤ L_ge4.sum - 2 * L_ge4.card:=by
           have hs2m:=sum_erase hrm
           have hm2:=_a (s:=M.erase rem) (m:=2)
             (fun x hx => by have:=(hM_ev4 x (mem_of_mem_erase hx)).2;omega)
           have hc2:=card_erase_add_one hrm;omega
         omega
     omega
 rcases _aq hM_ev4 (W:=2 * l2+2) le_rfl hstep_ev hstep_odd
     hT_par htot_even with
   ⟨S,R,hM_sp,hs_ge,hs_le,hs_ev,h_unused⟩
 clear h_unused hT_par htot_even hstep_ev hstep_odd h6;obtain ⟨s_wt,hs_wt⟩ : ∃ s_wt,s_wt=(S.map (fun x => x / 2+1)).sum:=⟨_,rfl⟩;rw [← hs_wt] at hs_ge hs_le hs_ev;obtain ⟨m2,hm2⟩ : ∃ m2,m2=(T - s_wt) / 2:=⟨_,rfl⟩
 have hm2_2 : 2 * m2=T - s_wt:=by rcases hs_ev with ⟨t,ht⟩;omega
 clear hs_ev
 have hS_wt_eq : 2 * s_wt=S.sum+2 * S.card:=by
   rw [hs_wt];exact _O (M:=S)
     (fun x hx => (hM_ev4 x (by rw [hM_sp];exact mem_add.mpr (Or.inl hx))).1)
 have hS2 : 2 * S.card≤ S.sum:=by
   have:=_a (s:=S) (m:=2) (fun x hx => by
     have:=(hM_ev4 x (by rw [hM_sp];exact mem_add.mpr (Or.inl hx))).2;omega)
   omega
 obtain ⟨kb,hkb⟩ : ∃ kb,kb=S.card+m2:=⟨_,rfl⟩
 have hkb_le : kb≤ q - 1:=by omega
 obtain ⟨kc,hkc⟩ : ∃ kc,kb+kc=q - 1:=⟨q - 1 - kb,Nat.add_sub_of_le hkb_le⟩
 have hS_sum : w1+1+(S+Multiset.replicate m2 2).sum=2 * kc:=by
   simp only [sum_add,sum_replicate,smul_eq_mul];omega
 have hL'_er_sp : L'.erase w=(S+Multiset.replicate m2 2)+(R+Multiset.replicate (l2 - m2) 2):=by
   have h1 : L'.erase w=Multiset.replicate l2 2+M:=by
     have h2:=congrArg (Multiset.erase · w) hL_sp;rw [Multiset.erase_add_right_pos _ hw_fmem,← hM_eq] at h2;exact h2
   rw [h1,hM_sp]
   have hrep : Multiset.replicate l2 2=Multiset.replicate m2 2+Multiset.replicate (l2 - m2) 2:=by
     rw [← replicate_add];congr 1;omega
   rw [hrep];abel
 have hR_sum_eq : S.sum+R.sum=M.sum:=by
   have h1:=congrArg Multiset.sum hM_sp;rw [sum_add] at h1;exact h1.symm
 have hR_card_eq : S.card+R.card=M.card:=by
   have h2:=congrArg Multiset.card hM_sp;rw [card_add] at h2;exact h2.symm
 have hR2 : 2 * R.card≤ R.sum:=by
   have:=_a (s:=R) (m:=2) (fun x hx => by
     have:=(hM_ev4 x (by rw [hM_sp];exact mem_add.mpr (Or.inr hx))).2;omega)
   linarith
 have hw2_ge1 : 1≤ w2:=by rcases hw2_13 with rfl | rfl <;> decide
 have h4kc_id : 4 * kc+2 * S.card+1=2 * q+w1+S.sum:=by
   have h2m2 : 2 * m2+s_wt=T:=by rw [hm2_2];exact Nat.sub_add_cancel hs_le
   have hq_sub : q - 1+1=q:=Nat.sub_add_cancel (by linarith only [hp4,hpq])
   linarith only [h2m2,hq_sub,hT_eq,hS_wt_eq,hkb,hkc]
 have hp_sub : p - 1+1=p:=Nat.sub_add_cancel (by linarith only [hp4])
 have hp_sub2 : p - 2+2=p:=Nat.sub_add_cancel (by linarith only [hp4])
 have hq_sub : q - 1+1=q:=Nat.sub_add_cancel (by linarith only [hp4,hpq])
 have h2m2 : 2 * m2+s_wt=T:=by rw [hm2_2];exact Nat.sub_add_cancel hs_le
 have hm2_le : m2≤ l2:=by linarith only [h2m2,hs_ge]
 have hS_sum' : w1+1+S.sum+2 * m2=2 * kc:=by
   have h:=hS_sum;simp only [sum_add,sum_replicate,smul_eq_mul] at h;linarith only [h]
 have hkc_le_f2 : kc≤ f2:=by
   by_contra hgt
   have hgt : f2 < kc:=Nat.lt_of_not_le hgt
   have h4kc_le : 4 * kc+2 * L_ge4.card≤ 2 * q+L_ge4.sum:=by
     linarith only [h4kc_id,hR_sum_eq,hR_card_eq,hR2,hM_sum,hM_card,hw12,hw2_ge1]
   have h2f2_le : 2 * f2+p+1≤ q+s:=by
     linarith only [hgt,h4kc_le,hFsum_2,hd_eq,hLsum,hL_sum_sp,hL_card_sp,hcard,hF_card_sp]
   have hv_big : 2 * (p - 1)+3≤ v:=by
     linarith only [h2f2_le,hFsum_2,hd_eq,hp_sub]
   have hl2_ge_p : p - 1≤ L'.count 2:=by
     rw [← hl2_eq];linarith only [h2f2_le,hL_card_ge,hL_ge4_4,hL_sum_sp,hL_card_sp,hLsum,hd_eq,hcard,hF_card_sp,hp_sub]
   have hmin_le : _aN (L'.sort (· ≤ ·)) (p - 1)≤ 2 * (p - 1):=by
     rcases _R (k:=p - 1) hl2_ge_p with ⟨L_rem2,hL_rem2⟩
     have hle2 : Multiset.replicate (p - 1) 2≤ L':=by
       rw [hL_rem2];exact Multiset.le_add_right _ _
     have h1:=_aD (k:=p - 1) hle2 (Multiset.card_replicate (p - 1) 2)
       (by linarith only [hp4,hp_sub])
     simpa [Nat.mul_comm] using h1
   have hp_le_s : p - 1≤ s:=by
     linarith only [h2f2_le,hL_ge4_4,hL_sum_sp,hL_card_sp,hLsum,hd_eq,hcard,hF_card_sp,hp_sub]
   exact h5 ⟨by linarith only [hl2_ge_p,hl2_eq,hL_card_sp,hL_ge4_2],
     by linarith only [hmin_le,hv_big],
     by linarith only [hmin_le,hp_le_s,hd_eq,hp_sub]⟩
 have hg2_ok : w2=1∨2 ∈ R+Multiset.replicate (l2 - m2) 2∨kc < f2:=by
   rcases hw2_13 with rfl | rfl
   · exact Or.inl rfl
   · by_cases hlt : kc < f2
     · exact Or.inr (Or.inr hlt)
     · by_cases hm2_lt : m2 < l2
       · exact Or.inr (Or.inl (mem_add.mpr (Or.inr
           (Multiset.mem_replicate.mpr ⟨Nat.sub_ne_zero_of_lt hm2_lt,rfl⟩))))
       · exfalso
         have hkc_eq : kc=f2:=by linarith only [hkc_le_f2,hlt]
         have hm2_eq : m2=l2:=by linarith only [hm2_le,hm2_lt]
         have hR_card : R.card=p - 2:=by
           linarith only [hR_card_eq,hM_card,hL_card_sp,hcard,hF_card_sp,hkb,hkc,
             hkc_eq,hm2_eq,hp_sub2,hq_sub]
         have hR_sum : 3+R.sum=v:=by
           linarith only [hS_sum',hR_sum_eq,hM_sum,hL_sum_sp,hLsum,hFsum_2,hw12,
             hkc_eq,hm2_eq]
         have hR_ne : R≠ 0:=Multiset.card_pos.mp (by linarith only [hR_card,hp4,hp_sub2])
         rcases exists_mem_of_ne_zero hR_ne with ⟨r0,hr0⟩
         have hr0_4 : 4≤ r0:=(hM_ev4 r0 (by rw [hM_sp];exact mem_add.mpr (Or.inr hr0))).2
         have hsub2 : (2::ₘ2::ₘR.erase r0)≤ L':=by
           have h1 : R+Multiset.replicate l2 2≤ L':=by
             have h2:=Multiset.erase_le w L';rw [hL'_er_sp,hm2_eq,Nat.sub_self] at h2;simp only [Multiset.replicate_zero,add_zero] at h2
             have h3 : R+Multiset.replicate l2 2≤ (S+Multiset.replicate l2 2)+R:=by
               have hle:=Multiset.le_add_left (R+Multiset.replicate l2 2) S
               rw [show S+(R+Multiset.replicate l2 2)=(S+Multiset.replicate l2 2)+R by abel] at hle
               exact hle
             exact le_trans h3 h2
           have h2 : (2::ₘ2::ₘR.erase r0)≤ R+Multiset.replicate l2 2:=by
             have hr_le : R.erase r0≤ R:=Multiset.erase_le r0 R
             have h2_le : Multiset.replicate 2 2≤ Multiset.replicate l2 2 :=
               (Multiset.replicate_le_replicate 2).mpr hl2_ge2
             have hle:=add_le_add hr_le h2_le;simpa [Multiset.replicate_succ,add_assoc,add_comm,add_left_comm,← singleton_add] using hle
           exact le_trans h2 h1
         have hv_sub : v - 3+3=v:=Nat.sub_add_cancel hv3
         have hcard_22 : (2::ₘ2::ₘR.erase r0).card=p - 1:=by
           have h1:=card_erase_add_one hr0;simp only [card_cons];linarith only [h1,hR_card,hp4,hp_sub2,hp_sub]
         have hsum_22 : (2::ₘ2::ₘR.erase r0).sum≤ v - 3:=by
           have h1:=sum_erase hr0;simp only [Multiset.sum_cons];linarith only [h1,hR_sum,hr0_4,hv_sub]
         have hmin_le2 : _aN (L'.sort (· ≤ ·)) (p - 1)≤ v - 3 :=
           le_trans (_aD hsub2 hcard_22 (by linarith only [hp4,hp_sub]))
             hsum_22
         exact h5 ⟨by linarith only [hR_card,hR_card_eq,hM_card,hL_card_sp,hl2_ge2,hp_sub2,hp_sub],
           by linarith only [hmin_le2,hv_sub],
           by linarith only [hmin_le2,hv_sub,hFsum_2,h4kc_id,hS2,hw13,hkc_eq]⟩
 clear h5
 have hq2 : 2≤ q:=by linarith only [hp4,hpq]
 have hp2 : 2≤ p:=by linarith only [hp4]
 have hd_eq' : q+p+s=d:=by linarith only [hd_eq]
 have hcard' : (L'.card+1)+(F'.card+1)=q+p:=by linarith only [hcard]
 have hkc_pos : 1≤ kc:=by linarith only [h4kc_id,hS2,hw13,hp4,hpq]
 have hd1_ge : q+1≤ 2 * kc:=by linarith only [h4kc_id,hS2,hw13]
 have hd1_le : 2 * kc≤ d - (p - 1):=by
   have hl2_sub : l2 - m2+m2=l2:=Nat.sub_add_cancel hm2_le
   have hd_ge : 2 * kc+(p - 1)≤ d:=by
     linarith only [hS_sum',hR_sum_eq,hM_sum,hL_sum_sp,hLsum,hw12,hw2_ge1,hR2,
       hR_card_eq,hM_card,hL_card_sp,hFsum_2,hv3,hF_card_sp,hcard,hkb,hkc,
       hl2_sub,hq_sub,hp_sub]
   exact Nat.le_sub_of_add_le hd_ge
 rcases _ac (f1:=q) (f2:=p) (w:=w) (w1:=w1) (w2:=w2)
     (kb:=kb) (kc:=kc) (S_L:=S+Multiset.replicate m2 2)
     (R_L:=R+Multiset.replicate (l2 - m2) 2)
     hq2 hp2 hd_eq' hcard' hv_odd hv3 hL' hF' hLsum hFsum hw_mem hw12 hw13 hw2o
     hL'_er_sp (by simp [hkb]) hS_sum hkc hkc_pos
     (by rw [hF'_rep,count_replicate_self];exact hkc_le_f2)
     hd1_ge hd1_le
     (by rw [hF'_rep,count_replicate_self];exact hg2_ok) with
   ⟨x,y,z,hx,hy,hz,hxyz,htr⟩
 exact ⟨x,y,z,by rw [hx,cons_swap],hy,hz,hxyz,htr⟩

private lemma _bz {d p q s v : ℕ} {L' F' : Multiset ℕ}
   (hp4 : 4≤ p) (hpq : p≤ q) (hs2 : 2≤ s) (hd_eq : p+q+s=d)
   (hd_odd : Odd d)
   (hcard : (L'.card+1)+(F'.card+1)=p+q)
   (hL_card_ge : s+2≤ L'.card+1) (hF_card_ge : s+2≤ F'.card+1)
   (hv_odd : Odd v) (hv3 : 3≤ v)
   (hL' : ∀ x ∈ L',Even x∧2≤ x) (hF' : ∀ y ∈ F',Even y∧2≤ y)
   (hLsum : 1+L'.sum=d) (hFsum : v+F'.sum=d)
   (hL_ge4 : ∃ x ∈ L',4≤ x)
   (hf2_ge2 : 2≤ F'.count 2) (hl2_ge1 : 1≤ L'.count 2)
   (h5 : ¬ (p - 1 < L'.card∧_aN (L'.sort (· ≤ ·)) (p - 1)+3≤ v ∧
     _aN (L'.sort (· ≤ ·)) (p - 1)+q+1≤ d))
   (hF0 : F'.filter (4≤ ·)=0) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘL'∧fullCycleType z=v::ₘF' ∧
     x * y * z=1∧Transitive x y z:=by
 set l2:=L'.count 2;set f2:=F'.count 2;set L_ge4:=L'.filter (4≤ ·);have hL_sp : L'=Multiset.replicate l2 2+L_ge4:=_G hL'
 have hF'_rep : F'=Multiset.replicate f2 2:=by
   have h:=_G hF';rw [hF0,add_zero] at h;exact h
 have hL_sum_sp : 2 * l2+L_ge4.sum=L'.sum:=by
   have:=congrArg Multiset.sum hL_sp;simp [Nat.mul_comm] at this;omega
 have hL_card_sp : l2+L_ge4.card=L'.card:=by
   have:=congrArg Multiset.card hL_sp;simp at this;omega
 have hF_card_sp : f2=F'.card:=by
   have:=congrArg Multiset.card hF'_rep;simp at this;omega
 have hFsum_2 : v+2 * f2=d:=by
   rw [hF'_rep] at hFsum;simpa [Nat.mul_comm] using hFsum
 have hL_ge4_ne : L_ge4≠ 0:=by
   rcases hL_ge4 with ⟨x,hx,hx4⟩;exact _y (Multiset.mem_filter.mpr ⟨hx,hx4⟩)
 rcases _E hL_ge4_ne with ⟨w,hw_fmem,hw_max⟩;have hw_mem : w ∈ L':=(Multiset.mem_filter.mp hw_fmem).1;have hw4 : 4≤ w:=(Multiset.mem_filter.mp hw_fmem).2;have hw_ev : Even w:=(hL' w hw_mem).1
 by_cases h6 : v - 2≤ s∧v < w
 · rw [hF'_rep]
   exact _c1 (by omega) hpq hs2 hd_eq (by rw [hF'_rep] at hcard;simpa using hcard)
     hL_card_ge hv_odd hv3 h6.1 hL' hw_mem h6.2 hLsum hFsum_2
 by_cases h7 : L_ge4.card=1
 · have hL_ge4_sing : L_ge4={w}:=by
     have her:=card_erase_add_one hw_fmem
     have h0 : L_ge4.erase w=0:=Multiset.card_eq_zero.mp (by omega)
     rw [← cons_erase hw_fmem,h0];rfl
   have hL'_rep : L'=w::ₘMultiset.replicate l2 2:=by
     rw [hL_sp,hL_ge4_sing];simp only [← singleton_add];abel
   have hLsum_2 : 1+w+2 * l2=d:=by
     rw [hL'_rep] at hLsum;simp only [Multiset.sum_cons,sum_replicate,smul_eq_mul] at hLsum;omega
   have hcard_2 : (l2+2)+(f2+1)=p+q:=by
     rw [hL'_rep,hF'_rep] at hcard;simp at hcard;omega
   have hws : w - 2≤ s:=by
     by_contra hgt
     have hvs : v - 2≤ s:=by omega
     have hvw : v < w:=by omega
     exact h6 ⟨hvs,hvw⟩
   have hwv : w < v:=by omega
   rw [hL'_rep,hF'_rep]
   exact _bT (by omega) hpq hs2 hd_eq hcard_2
     (by rw [hF'_rep] at hF_card_ge;simpa using hF_card_ge)
     hv_odd hw_ev hw4 hwv hws (by omega) hLsum_2 hFsum_2
 · have hL_ge4_2 : 2≤ L_ge4.card:=by
     have:=Multiset.card_pos.mpr hL_ge4_ne;omega
   have hL_ge4_4 : L_ge4.card * 4≤ L_ge4.sum :=
     _a (fun x hx => (Multiset.mem_filter.mp hx).2)
   have hl2_ge2 : 2≤ l2:=by
     by_contra hl1
     have hl2_eq1 : l2=1:=by change 1≤ l2 at hl2_ge1;omega
     exact h6 ⟨by omega,by omega⟩
   set M:=L_ge4.erase w;have hM_card : M.card+1=L_ge4.card:=card_erase_add_one hw_fmem;have hM_sum : w+M.sum=L_ge4.sum:=sum_erase hw_fmem
   have hM_ne : M≠ 0:=Multiset.card_pos.mp (by omega)
   have hM_ev4 : ∀ x ∈ M,Even x∧4≤ x:=fun x hx =>
     ⟨(hL' x (Multiset.mem_filter.mp (mem_of_mem_erase hx)).1).1,
      (Multiset.mem_filter.mp (mem_of_mem_erase hx)).2⟩
   have hM_le_w : ∀ x ∈ M,x≤ w:=fun x hx => hw_max x (mem_of_mem_erase hx)
   have h2l2_ge : 4+(w - 4)+(M.map (fun x => x - 4)).sum≤ 2 * l2+2:=by
     have hsum_sub:=_V (M:=L_ge4) (fun x hx => (Multiset.mem_filter.mp hx).2)
     have hM_sub : (w - 4)+(M.map (fun x => x - 4)).sum=(L_ge4.map (fun x => x - 4)).sum:=by
       have:=congrArg (fun m => (m.map (fun x => x - 4)).sum) (cons_erase hw_fmem);simpa [M] using this
     omega
   have hstep_ev : ∀ x ∈ M,Even (x / 2+1)→ x / 2+1≤ 2 * l2+2:=by
     intro x hx _
     have h1 : x - 4≤ (M.map (fun y => y - 4)).sum :=
       Multiset.le_sum_of_mem (mem_map_of_mem (fun y => y - 4) hx)
     have hx4:=(hM_ev4 x hx).2;omega
   have hstep_odd : ∀ x ∈ M,∀ y ∈ M.erase x,Odd (x / 2+1)→ Odd (y / 2+1) →
       (x / 2+1)+(y / 2+1)≤ 2 * l2+2:=by
     intro x hx y hy hox hoy;have hx4:=(hM_ev4 x hx).2;have hy4:=(hM_ev4 y (mem_of_mem_erase hy)).2
     have h1 : (x - 4)+(y - 4)≤ (M.map (fun z => z - 4)).sum:=by
       have hsp : M=x::ₘy::ₘ(M.erase x).erase y:=by
         rw [cons_erase hy,cons_erase hx]
       rw [hsp];simp only [Multiset.map_cons,Multiset.sum_cons];omega
     rcases (hM_ev4 x hx).1 with ⟨a,rfl⟩;rcases (hM_ev4 y (mem_of_mem_erase hy)).1 with ⟨b,rfl⟩;rcases hox with ⟨c,hc⟩;rcases hoy with ⟨e,he⟩;omega
   set T0:=q - 1 - w / 2
   have hw_le_q : w / 2≤ q - 2:=by
     have hm:=_a (s:=M) (m:=4) (fun x hx => (hM_ev4 x hx).2);omega
   by_cases hT0_ev : Even T0
   · exact _ak hp4 hpq hs2 hd_eq hcard hL_card_ge hF_card_ge
       hv_odd hv3 hL' hF' hLsum hFsum rfl hL_sp hF'_rep hL_sum_sp hL_card_sp hF_card_sp hFsum_2
       hl2_ge2 hL_ge4_2 h5 h6 hw_fmem hw_mem hw4 hw_ev rfl hM_card hM_sum hM_ev4 hM_le_w
       hL_ge4_4 hstep_ev hstep_odd (w1:=w - 1) (w2:=1) (T:=T0)
       (by omega) (by omega) ⟨0,rfl⟩ (Or.inl rfl)
       (by rcases hw_ev with ⟨a,rfl⟩;omega) (Or.inl hT0_ev)
   · by_cases hw6 : 6≤ w
     · exact _ak hp4 hpq hs2 hd_eq hcard hL_card_ge hF_card_ge
         hv_odd hv3 hL' hF' hLsum hFsum rfl hL_sp hF'_rep hL_sum_sp hL_card_sp hF_card_sp hFsum_2
         hl2_ge2 hL_ge4_2 h5 h6 hw_fmem hw_mem hw4 hw_ev rfl hM_card hM_sum hM_ev4 hM_le_w
         hL_ge4_4 hstep_ev hstep_odd (w1:=w - 3) (w2:=3) (T:=T0+1)
         (by omega) (by omega) ⟨1,rfl⟩ (Or.inr rfl)
         (by rcases hw_ev with ⟨a,rfl⟩;omega)
         (Or.inl (by rcases Nat.not_even_iff_odd.mp hT0_ev with ⟨t,ht⟩;exact ⟨t+1,by omega⟩))
     · have hw_eq4 : w=4:=by rcases hw_ev with ⟨a,rfl⟩;omega
       rcases exists_mem_of_ne_zero hM_ne with ⟨x0,hx0⟩
       have hx0_eq4 : x0=4:=by have:=hM_le_w x0 hx0;have:=(hM_ev4 x0 hx0).2;omega
       have hq6 : 6≤ q:=by
         by_contra hq5
         rcases hd_odd with ⟨m,hm⟩;rcases Nat.not_even_iff_odd.mp hT0_ev with ⟨t,ht⟩;dsimp only [T0] at ht;omega
       exact _ak hp4 hpq hs2 hd_eq hcard hL_card_ge hF_card_ge
         hv_odd hv3 hL' hF' hLsum hFsum rfl hL_sp hF'_rep hL_sum_sp hL_card_sp hF_card_sp hFsum_2
         hl2_ge2 hL_ge4_2 h5 h6 hw_fmem hw_mem hw4 hw_ev rfl hM_card hM_sum hM_ev4 hM_le_w
         hL_ge4_4 hstep_ev hstep_odd (w1:=3) (w2:=1) (T:=T0)
         (by omega) (by omega) ⟨0,rfl⟩ (Or.inl rfl)
         (by omega) (Or.inr ⟨x0,hx0,by rw [hx0_eq4];exact ⟨1,rfl⟩,by rw [hx0_eq4];omega⟩)

private lemma _bN {p q s d v l2 f2 Lc Fc Ls Fs Lg_c Lg_s Fg_c Fg_s w w1 T W s_wt m2 kb kc Sc Ss dM dL : ℕ}
   (hp4 : 4≤ p) (hpq : p≤ q) (_hs2 : 2≤ s) (hd_eq : p+q+s=d)
   (hcard : (Lc+1)+(Fc+1)=p+q)
   (hL_card_ge : s+2≤ Lc+1) (_hF_card_ge : s+2≤ Fc+1)
   (hv3 : 3≤ v) (hLsum : 1+Ls=d) (hFsum : v+Fs=d)
   (hL_sum_sp : 2 * l2+Lg_s=Ls) (hF_sum_sp : 2 * f2+Fg_s=Fs)
   (hL_card_sp : l2+Lg_c=Lc) (hF_card_sp : f2+Fg_c=Fc)
   (hlowL : 2 * l2≤ p - 2) (_hl2_ge2 : 2≤ l2) (_hf2_ge2 : 2≤ f2)
   (_hL_ge4_2 : 2≤ Lg_c) (_hF_ge4_1 : 1≤ Fg_c)
   (_hL_ge4_4 : Lg_c * 4≤ Lg_s) (hF_ge4_4 : Fg_c * 4≤ Fg_s)
   (hw4 : 4≤ w) (hw1_le : w1≤ w - 1) (_hw1_3 : 3≤ w1)
   (hT_eq : 2 * T+w1+1=2 * (q - 1))
   (hL_sub4 : dL+4 * Lg_c=Lg_s) (hM_sub_eq : (w - 4)+dM=dL)
   (_hW_le : W≤ 2 * l2+2) (hW_le2 : W≤ 6+dM / 2)
   (hs_le : s_wt≤ T) (hm2_2 : 2 * m2=T - s_wt)
   (hS_wt_eq : 2 * s_wt=Ss+2 * Sc) (hS_exc4 : Ss - 4 * Sc≤ dM)
   (hS_ge4 : 4 * Sc≤ Ss)
   (hkb : kb=Sc+m2) (hkc : kb+kc=q - 1)
   (hs_first : s_wt=0∨(T % 2=1∧w=4∧s_wt=3)∨s_wt+2 * l2+2≤ T+W) :
   kc < f2:=by
 have hp2 : 2 * l2+2≤ p:=by omega
 have hT2 : 2 * T+w1+3=2 * q:=by omega
 have hm2' : 2 * m2+s_wt=T:=by omega
 have hkc' : kb+kc+1=q:=by omega
 have hw_dM : w+dM=dL+4:=by omega
 have hw1' : w1+1≤ w:=by omega
 have hW2 : 2 * W≤ 12+dM:=by omega
 have hSs_le : Ss≤ 4 * Sc+dM:=by omega
 have h12kc : 12 * kc+8 * Sc+3=6 * q+3 * w1+2 * Ss+2 * s_wt:=by linarith
 rcases hs_first with hs0 | ⟨_,hw_eq4,hs3⟩ | hstep
 · have hS0 : Ss=0∧Sc=0:=by omega
   linarith
 · linarith
 · linarith

private lemma _af {d p q s v l2 f2 w w1 w2 T W : ℕ}
   {L' F' L_ge4 F_ge4 M : Multiset ℕ}
   (hp4 : 4≤ p) (hpq : p≤ q) (hs2 : 2≤ s) (hd_eq : p+q+s=d)
   (hcard : (L'.card+1)+(F'.card+1)=p+q)
   (hL_card_ge : s+2≤ L'.card+1) (hF_card_ge : s+2≤ F'.card+1)
   (hv_odd : Odd v) (hv3 : 3≤ v)
   (hL' : ∀ x ∈ L',Even x∧2≤ x) (hF' : ∀ y ∈ F',Even y∧2≤ y)
   (hLsum : 1+L'.sum=d) (hFsum : v+F'.sum=d)
   (hf2_eq : f2=F'.count 2)
   (hL_sp : L'=Multiset.replicate l2 2+L_ge4)
   (hL_sum_sp : 2 * l2+L_ge4.sum=L'.sum) (hF_sum_sp : 2 * f2+F_ge4.sum=F'.sum)
   (hL_card_sp : l2+L_ge4.card=L'.card) (hF_card_sp : f2+F_ge4.card=F'.card)
   (hlowL : 2 * l2≤ p - 2) (hl2_ge2 : 2≤ l2) (hf2_ge2 : 2≤ f2)
   (hL_ge4_2 : 2≤ L_ge4.card) (hF_ge4_1 : 1≤ F_ge4.card)
   (hL_ge4_4 : L_ge4.card * 4≤ L_ge4.sum) (hF_ge4_4 : F_ge4.card * 4≤ F_ge4.sum)
   (hw_fmem : w ∈ L_ge4) (hw_mem : w ∈ L') (hw4 : 4≤ w) (_hw_ev : Even w)
   (hM_eq : M=L_ge4.erase w) (hM_card : M.card+1=L_ge4.card) (hM_sum : w+M.sum=L_ge4.sum)
   (hM_ev4 : ∀ x ∈ M,Even x∧4≤ x) (hM_le_w : ∀ x ∈ M,x≤ w)
   (hL_sub4 : (L_ge4.map (fun x => x - 4)).sum+4 * L_ge4.card=L_ge4.sum)
   (hM_sub4 : (M.map (fun x => x - 4)).sum+4 * M.card=M.sum)
   (hM_sub_eq : (w - 4)+(M.map (fun x => x - 4)).sum=(L_ge4.map (fun x => x - 4)).sum)
   (hW_le : W≤ 2 * l2+2) (hW_le2 : W≤ 6+(M.map (fun x => x - 4)).sum / 2)
   (hstep_ev : ∀ x ∈ M,Even (x / 2+1)→ x / 2+1≤ W)
   (hstep_odd : ∀ x ∈ M,∀ y ∈ M.erase x,Odd (x / 2+1)→ Odd (y / 2+1) →
     (x / 2+1)+(y / 2+1)≤ W)
   (hw12 : w1+w2=w) (hw13 : 3≤ w1) (hw2o : Odd w2)
   (hT_eq : 2 * T+w1+1=2 * (q - 1))
   (hw_or : T % 2=0∨w=4)
   (hT_par : Even T ∨ ∃ a ∈ M,Odd (a / 2+1)∧a / 2+1≤ T) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘL'∧fullCycleType z=v::ₘF' ∧
     x * y * z=1∧Transitive x y z:=by
 have htot_even : ∀ rem : ℕ,(rem=0∨rem ∈ M) →
     T≤ (M.map (fun x => x / 2+1)).sum - (if rem=0 then 0 else rem / 2+1)+2 * l2:=by
   clear hstep_ev hstep_odd hT_par hw_or hW_le hW_le2;intro rem hrem;have hM_wt:=_O (M:=M) (fun x hx => (hM_ev4 x hx).1);rcases hrem with rfl | hrm
   · simp only [↓reduceIte,Nat.sub_zero];omega
   · have hr0 : rem≠ 0:=by have:=(hM_ev4 rem hrm).2;omega
     rw [if_neg hr0];have hr_le_w : rem≤ w:=hM_le_w rem hrm
     have h2rem : (w - 2)+(rem - 2)≤ L_ge4.sum - 2 * L_ge4.card:=by
       have hs2m:=sum_erase hrm
       have hm2:=_a (s:=M.erase rem) (m:=2)
         (fun x hx => by have:=(hM_ev4 x (mem_of_mem_erase hx)).2;omega)
       have hc2:=card_erase_add_one hrm;omega
     omega
 rcases _aq hM_ev4 hW_le hstep_ev hstep_odd hT_par htot_even with
   ⟨S,R,hM_sp,hs_ge,hs_le,hs_ev,hs_first⟩
 clear hT_par htot_even hstep_ev hstep_odd;obtain ⟨s_wt,hs_wt⟩ : ∃ s_wt,s_wt=(S.map (fun x => x / 2+1)).sum:=⟨_,rfl⟩;rw [← hs_wt] at hs_ge hs_le hs_ev hs_first;obtain ⟨m2,hm2⟩ : ∃ m2,m2=(T - s_wt) / 2:=⟨_,rfl⟩
 have hm2_2 : 2 * m2=T - s_wt:=by rcases hs_ev with ⟨t,ht⟩;omega
 clear hs_ev
 have hS_wt_eq : 2 * s_wt=S.sum+2 * S.card:=by
   rw [hs_wt];exact _O (M:=S)
     (fun x hx => (hM_ev4 x (by rw [hM_sp];exact mem_add.mpr (Or.inl hx))).1)
 have hS_sub4:=_V (M:=S) (fun x hx =>
   (hM_ev4 x (by rw [hM_sp];exact mem_add.mpr (Or.inl hx))).2)
 have hR_sub4:=_V (M:=R) (fun x hx =>
   (hM_ev4 x (by rw [hM_sp];exact mem_add.mpr (Or.inr hx))).2)
 have hs_first' : s_wt=0∨(T % 2=1∧w=4∧s_wt=3)∨s_wt+2 * l2+2≤ T+W:=by
   rcases hs_first with ⟨_,hs0⟩ | ⟨a,haM,ha_odd,hsa⟩ | hstep
   · exact Or.inl hs0
   · have ha_le : a≤ w:=hM_le_w a haM;have ha4 : 4≤ a:=(hM_ev4 a haM).2;rcases ha_odd with ⟨k3,hk3⟩;rcases hw_or with hTev | hw_eq4
     · omega
     · exact Or.inr (Or.inl ⟨by omega,hw_eq4,by omega⟩)
   · exact Or.inr (Or.inr hstep)
 clear hs_first hw_or;obtain ⟨kb,hkb⟩ : ∃ kb,kb=S.card+m2:=⟨_,rfl⟩
 have hkb_le : kb≤ q - 1:=by omega
 obtain ⟨kc,hkc⟩ : ∃ kc,kb+kc=q - 1:=⟨q - 1 - kb,Nat.add_sub_of_le hkb_le⟩
 have hS_sum : w1+1+(S+Multiset.replicate m2 2).sum=2 * kc:=by
   simp only [sum_add,sum_replicate,smul_eq_mul];omega
 have hL'_er_sp : L'.erase w=(S+Multiset.replicate m2 2)+(R+Multiset.replicate (l2 - m2) 2):=by
   have h1 : L'.erase w=Multiset.replicate l2 2+M:=by
     have h2:=congrArg (Multiset.erase · w) hL_sp;rw [Multiset.erase_add_right_pos _ hw_fmem,← hM_eq] at h2;exact h2
   rw [h1,hM_sp]
   have hrep : Multiset.replicate l2 2=Multiset.replicate m2 2+Multiset.replicate (l2 - m2) 2:=by
     rw [← replicate_add];congr 1;omega
   rw [hrep];abel
 have hS_exc4 : S.sum - 4 * S.card≤ (M.map (fun x => x - 4)).sum:=by
   have h1:=congrArg (fun m => (m.map (fun x => x - 4)).sum) hM_sp;rw [map_add,sum_add] at h1;exact Nat.sub_le_of_le_add (hS_sub4 ▸ Nat.add_le_add_right (h1 ▸ Nat.le_add_right _ _) _)
 have hS4 : 4 * S.card≤ S.sum:=hS_sub4 ▸ Nat.le_add_left _ _
 have hS2 : 2 * S.card≤ S.sum:=le_trans (Nat.mul_le_mul_right S.card (by decide : 2≤ 4)) hS4
 have hR_sum_eq : S.sum+R.sum=M.sum:=by
   have h1:=congrArg Multiset.sum hM_sp;rw [sum_add] at h1;exact h1.symm
 have hR_card_eq : S.card+R.card=M.card:=by
   have h2:=congrArg Multiset.card hM_sp;rw [card_add] at h2;exact h2.symm
 have hR2 : 2 * R.card≤ R.sum :=
   le_trans (Nat.mul_le_mul_right R.card (by decide : 2≤ 4)) (hR_sub4 ▸ Nat.le_add_left _ _)
 have hkc_lt_f2 : kc < f2:=by
   have hw1_le : w1≤ w - 1:=by rcases hw2o with ⟨b,rfl⟩;omega
   exact _bN hp4 hpq hs2 hd_eq hcard hL_card_ge hF_card_ge hv3 hLsum hFsum
     hL_sum_sp hF_sum_sp hL_card_sp hF_card_sp hlowL hl2_ge2 hf2_ge2 hL_ge4_2 hF_ge4_1
     hL_ge4_4 hF_ge4_4 hw4 hw1_le hw13 hT_eq hL_sub4 hM_sub_eq hW_le hW_le2
     hs_le hm2_2 hS_wt_eq hS_exc4 hS4 hkb hkc hs_first'
 clear hs_first' hL_sub4 hM_sub4 hM_sub_eq hW_le hW_le2 hS_sub4 hR_sub4 hS_exc4
 have hq2 : 2≤ q:=by linarith only [hp4,hpq]
 have hp2 : 2≤ p:=by linarith only [hp4]
 have hd_eq' : q+p+s=d:=by linarith only [hd_eq]
 have hcard' : (L'.card+1)+(F'.card+1)=q+p:=by linarith only [hcard]
 have hS_sum' : w1+1+S.sum+2 * m2=2 * kc:=by
   have h:=hS_sum;simp only [sum_add,sum_replicate,smul_eq_mul] at h;linarith only [h]
 have h2m2 : 2 * m2+s_wt=T:=by rw [hm2_2];exact Nat.sub_add_cancel hs_le
 have hq_sub : q - 1+1=q:=Nat.sub_add_cancel (by linarith only [hp4,hpq])
 have hp_sub : p - 1+1=p:=Nat.sub_add_cancel (by linarith only [hp4])
 have hkc_pos : 1≤ kc:=by linarith only [hS_sum',hw13,Nat.zero_le S.sum,Nat.zero_le m2]
 have hkc_lt_cnt : kc < F'.count 2:=hf2_eq ▸ hkc_lt_f2
 have hd1_ge : q+1≤ 2 * kc:=by
   linarith only [h2m2,hq_sub,hT_eq,hS_wt_eq,hkb,hkc,hS2,hw13]
 have hd1_le : 2 * kc≤ d - (p - 1):=by
   have hw2_ge1 : 1≤ w2:=by rcases hw2o with ⟨b,rfl⟩;omega
   have hm2_le : m2≤ l2:=by linarith only [h2m2,hs_ge]
   have hl2_sub : l2 - m2+m2=l2:=Nat.sub_add_cancel hm2_le
   have hd_ge : 2 * kc+(p - 1)≤ d:=by
     linarith only [hS_sum',hR_sum_eq,hM_sum,hL_sum_sp,hLsum,hw12,hw2_ge1,hR2,
       hR_card_eq,hM_card,hL_card_sp,hFsum,hF_sum_sp,hF_card_sp,hF_ge4_4,hF_ge4_1,hv3,
       hcard,hkb,hkc,hl2_sub,hq_sub,hp_sub]
   exact Nat.le_sub_of_add_le hd_ge
 rcases _ac (f1:=q) (f2:=p) (w:=w) (w1:=w1) (w2:=w2)
     (kb:=kb) (kc:=kc) (S_L:=S+Multiset.replicate m2 2)
     (R_L:=R+Multiset.replicate (l2 - m2) 2)
     hq2 hp2 hd_eq' hcard' hv_odd hv3 hL' hF' hLsum hFsum hw_mem hw12 hw13 hw2o
     hL'_er_sp (by simp [hkb]) hS_sum hkc hkc_pos (Nat.le_of_lt hkc_lt_cnt)
     hd1_ge hd1_le (Or.inr (Or.inr hkc_lt_cnt)) with
   ⟨x,y,z,hx,hy,hz,hxyz,htr⟩
 exact ⟨x,y,z,by rw [hx,cons_swap],hy,hz,hxyz,htr⟩

private lemma _bx {d p q s v : ℕ} {L' F' : Multiset ℕ}
   (hp4 : 4≤ p) (hpq : p≤ q) (hs2 : 2≤ s) (hd_eq : p+q+s=d)
   (hcard : (L'.card+1)+(F'.card+1)=p+q)
   (hL_card_ge : s+2≤ L'.card+1) (hF_card_ge : s+2≤ F'.card+1)
   (hv_odd : Odd v) (hv3 : 3≤ v)
   (hL' : ∀ x ∈ L',Even x∧2≤ x) (hF' : ∀ y ∈ F',Even y∧2≤ y)
   (hLsum : 1+L'.sum=d) (hFsum : v+F'.sum=d)
   (hL_ge4 : ∃ x ∈ L',4≤ x)
   (hf2_ge2 : 2≤ F'.count 2) (hl2_ge1 : 1≤ L'.count 2)
   (hF0 : F'.filter (4≤ ·)≠ 0)
   (hlowL : 2 * L'.count 2≤ p - 2) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘL'∧fullCycleType z=v::ₘF' ∧
     x * y * z=1∧Transitive x y z:=by
 set l2:=L'.count 2;set f2:=F'.count 2;set L_ge4:=L'.filter (4≤ ·);set F_ge4:=F'.filter (4≤ ·);have hL_sp : L'=Multiset.replicate l2 2+L_ge4:=_G hL';have hF_sp : F'=Multiset.replicate f2 2+F_ge4:=_G hF'
 have hL_sum_sp : 2 * l2+L_ge4.sum=L'.sum:=by
   have:=congrArg Multiset.sum hL_sp;simp [Nat.mul_comm] at this;omega
 have hF_sum_sp : 2 * f2+F_ge4.sum=F'.sum:=by
   have:=congrArg Multiset.sum hF_sp;simp [Nat.mul_comm] at this;omega
 have hL_card_sp : l2+L_ge4.card=L'.card:=by
   have:=congrArg Multiset.card hL_sp;simp at this;omega
 have hF_card_sp : f2+F_ge4.card=F'.card:=by
   have:=congrArg Multiset.card hF_sp;simp at this;omega
 have hL_ge4_ne : L_ge4≠ 0:=by
   rcases hL_ge4 with ⟨x,hx,hx4⟩;exact _y (Multiset.mem_filter.mpr ⟨hx,hx4⟩)
 rcases _E hL_ge4_ne with ⟨w,hw_fmem,hw_max⟩;have hw_mem : w ∈ L':=(Multiset.mem_filter.mp hw_fmem).1;have hw4 : 4≤ w:=(Multiset.mem_filter.mp hw_fmem).2;have hw_ev : Even w:=(hL' w hw_mem).1
 have hL_ge4_4 : L_ge4.card * 4≤ L_ge4.sum :=
   _a (fun x hx => (Multiset.mem_filter.mp hx).2)
 have hF_ge4_4 : F_ge4.card * 4≤ F_ge4.sum :=
   _a (fun y hy => (Multiset.mem_filter.mp hy).2)
 have hF_ge4_1 : 1≤ F_ge4.card:=Multiset.card_pos.mpr hF0
 have hl2_ge2 : 2≤ l2:=by
   by_contra hl1
   change 1≤ l2 at hl2_ge1;omega
 have hL_ge4_2 : 2≤ L_ge4.card:=by
   by_contra hlt2
   have hcard1 : L_ge4.card=1:=by have:=Multiset.card_pos.mpr hL_ge4_ne;omega
   have hL_sing : L_ge4={w}:=by
     have her:=card_erase_add_one hw_fmem
     have h0 : L_ge4.erase w=0:=Multiset.card_eq_zero.mp (by omega)
     rw [← cons_erase hw_fmem,h0];rfl
   rw [hL_sing,Multiset.sum_singleton] at hL_sum_sp;omega
 set M:=L_ge4.erase w;have hM_card : M.card+1=L_ge4.card:=card_erase_add_one hw_fmem;have hM_sum : w+M.sum=L_ge4.sum:=sum_erase hw_fmem
 have hM_ne : M≠ 0:=Multiset.card_pos.mp (by omega)
 have hM_ev4 : ∀ x ∈ M,Even x∧4≤ x:=fun x hx =>
   ⟨(hL' x (Multiset.mem_filter.mp (mem_of_mem_erase hx)).1).1,
    (Multiset.mem_filter.mp (mem_of_mem_erase hx)).2⟩
 have hM_le_w : ∀ x ∈ M,x≤ w:=fun x hx => hw_max x (mem_of_mem_erase hx);have hL_sub4:=_V (M:=L_ge4) (fun x hx => (Multiset.mem_filter.mp hx).2);have hM_sub4:=_V (M:=M) (fun x hx => (hM_ev4 x hx).2)
 have hM_sub_eq : (w - 4)+(M.map (fun x => x - 4)).sum=(L_ge4.map (fun x => x - 4)).sum:=by
   have:=congrArg (fun m => (m.map (fun x => x - 4)).sum) (cons_erase hw_fmem);simpa [M] using this
 have h2l2_ge : 4+(w - 4)+(M.map (fun x => x - 4)).sum≤ 2 * l2+2:=by omega
 obtain ⟨W,hW_eq⟩ : ∃ W,W=min (2 * l2+2) (6+(M.map (fun x => x - 4)).sum / 2):=⟨_,rfl⟩;have hW_le : W≤ 2 * l2+2:=hW_eq ▸ min_le_left _ _;have hW_le2 : W≤ 6+(M.map (fun x => x - 4)).sum / 2:=hW_eq ▸ min_le_right _ _
 have hstep_ev : ∀ x ∈ M,Even (x / 2+1)→ x / 2+1≤ W:=by
   intro x hx _
   have h1 : x - 4≤ (M.map (fun y => y - 4)).sum :=
     Multiset.le_sum_of_mem (mem_map_of_mem (fun y => y - 4) hx)
   have hx4:=(hM_ev4 x hx).2
   rw [hW_eq];exact le_min (by omega) (by omega)
 have hstep_odd : ∀ x ∈ M,∀ y ∈ M.erase x,Odd (x / 2+1)→ Odd (y / 2+1) →
     (x / 2+1)+(y / 2+1)≤ W:=by
   intro x hx y hy hox hoy;have hx4:=(hM_ev4 x hx).2;have hy4:=(hM_ev4 y (mem_of_mem_erase hy)).2
   have h1 : (x - 4)+(y - 4)≤ (M.map (fun z => z - 4)).sum:=by
     have hsp : M=x::ₘy::ₘ(M.erase x).erase y:=by
       rw [cons_erase hy,cons_erase hx]
     rw [hsp];simp only [Multiset.map_cons,Multiset.sum_cons];omega
   rcases (hM_ev4 x hx).1 with ⟨a,rfl⟩;rcases (hM_ev4 y (mem_of_mem_erase hy)).1 with ⟨b,rfl⟩;rcases hox with ⟨c,hc⟩;rcases hoy with ⟨e,he⟩
   rw [hW_eq];exact le_min (by omega) (by omega)
 set T0:=q - 1 - w / 2
 by_cases hT0_ev : Even T0
 · exact _af hp4 hpq hs2 hd_eq hcard hL_card_ge hF_card_ge
     hv_odd hv3 hL' hF' hLsum hFsum rfl hL_sp hL_sum_sp hF_sum_sp hL_card_sp hF_card_sp
     hlowL hl2_ge2 hf2_ge2 hL_ge4_2 hF_ge4_1 hL_ge4_4 hF_ge4_4 hw_fmem hw_mem hw4 hw_ev
     rfl hM_card hM_sum hM_ev4 hM_le_w hL_sub4 hM_sub4 hM_sub_eq hW_le hW_le2 hstep_ev hstep_odd
     (w1:=w - 1) (w2:=1) (T:=T0)
     (by omega) (by omega) ⟨0,rfl⟩
     (by rcases hw_ev with ⟨a,rfl⟩;omega) (Or.inl (by rcases hT0_ev with ⟨t,ht⟩;omega)) (Or.inl hT0_ev)
 · by_cases hw6 : 6≤ w
   · have hT1_ev : Even (T0+1):=by
       rcases Nat.not_even_iff_odd.mp hT0_ev with ⟨t,ht⟩;exact ⟨t+1,by omega⟩
     exact _af hp4 hpq hs2 hd_eq hcard hL_card_ge hF_card_ge
       hv_odd hv3 hL' hF' hLsum hFsum rfl hL_sp hL_sum_sp hF_sum_sp hL_card_sp hF_card_sp
       hlowL hl2_ge2 hf2_ge2 hL_ge4_2 hF_ge4_1 hL_ge4_4 hF_ge4_4 hw_fmem hw_mem hw4 hw_ev
       rfl hM_card hM_sum hM_ev4 hM_le_w hL_sub4 hM_sub4 hM_sub_eq hW_le hW_le2 hstep_ev hstep_odd
       (w1:=w - 3) (w2:=3) (T:=T0+1)
       (by omega) (by omega) ⟨1,rfl⟩
       (by rcases hw_ev with ⟨a,rfl⟩;omega) (Or.inl (by rcases hT1_ev with ⟨t,ht⟩;omega)) (Or.inl hT1_ev)
   · have hw_eq4 : w=4:=by rcases hw_ev with ⟨a,rfl⟩;omega
     rcases exists_mem_of_ne_zero hM_ne with ⟨x0,hx0⟩
     have hx0_eq4 : x0=4:=by have:=hM_le_w x0 hx0;have:=(hM_ev4 x0 hx0).2;omega
     exact _af hp4 hpq hs2 hd_eq hcard hL_card_ge hF_card_ge
       hv_odd hv3 hL' hF' hLsum hFsum rfl hL_sp hL_sum_sp hF_sum_sp hL_card_sp hF_card_sp
       hlowL hl2_ge2 hf2_ge2 hL_ge4_2 hF_ge4_1 hL_ge4_4 hF_ge4_4 hw_fmem hw_mem hw4 hw_ev
       rfl hM_card hM_sum hM_ev4 hM_le_w hL_sub4 hM_sub4 hM_sub_eq hW_le hW_le2 hstep_ev hstep_odd
       (w1:=3) (w2:=1) (T:=T0)
       (by omega) (by omega) ⟨0,rfl⟩
       (by omega) (Or.inr hw_eq4)
       (Or.inr ⟨x0,hx0,by rw [hx0_eq4];exact ⟨1,rfl⟩,by rw [hx0_eq4];omega⟩)

private lemma _bO {p q s d v l2 f2 Lc Fc Ls Fs Lg_c Lg_s Fg_c Fg_s u u1 T W s_wt m2 kb kc Sc Ss dM dF : ℕ}
   (hp4 : 4≤ p) (hpq : p≤ q) (_hs2 : 2≤ s) (hd_eq : p+q+s=d)
   (hcard : (Lc+1)+(Fc+1)=p+q)
   (_hL_card_ge : s+2≤ Lc+1) (hF_card_ge : s+2≤ Fc+1)
   (hv3 : 3≤ v) (hLsum : 1+Ls=d) (hFsum : v+Fs=d)
   (hL_sum_sp : 2 * l2+Lg_s=Ls) (hF_sum_sp : 2 * f2+Fg_s=Fs)
   (hL_card_sp : l2+Lg_c=Lc) (hF_card_sp : f2+Fg_c=Fc)
   (hlowF : 2 * f2≤ p - 3) (_hl2_ge1 : 1≤ l2) (_hf2_ge2 : 2≤ f2)
   (_hL_ge4_1 : 1≤ Lg_c) (_hF_ge4_1 : 1≤ Fg_c)
   (hL_ge4_4 : Lg_c * 4≤ Lg_s) (_hF_ge4_4 : Fg_c * 4≤ Fg_s)
   (hu4 : 4≤ u) (hu1_le : u1≤ u - 1) (_hu1_3 : 3≤ u1)
   (hT_eq : 2 * T+(u1 - 1)=2 * (q - 1))
   (hF_sub4 : dF+4 * Fg_c=Fg_s) (hM_sub_eq : (u - 4)+dM=dF)
   (_hW_le : W≤ 2 * f2+2) (hW_le2 : W≤ 6+dM / 2)
   (hs_le : s_wt≤ T) (hm2_2 : 2 * m2=T - s_wt)
   (hS_wt_eq : 2 * s_wt=Ss+2 * Sc) (hS_exc4 : Ss - 4 * Sc≤ dM)
   (hS_ge4 : 4 * Sc≤ Ss)
   (hkb : kb=Sc+m2) (hkc : kb+kc=q - 1)
   (hs_first : s_wt=0∨(T % 2=1∧u=4∧s_wt=3)∨s_wt+2 * f2+2≤ T+W) :
   kc < l2:=by
 have hp3 : 2 * f2+3≤ p:=by omega
 have hT2 : 2 * T+u1+1=2 * q:=by omega
 have hm2' : 2 * m2+s_wt=T:=by omega
 have hkc' : kb+kc+1=q:=by omega
 have hu_dM : u+dM=dF+4:=by omega
 have hu1' : u1+1≤ u:=by omega
 have hW2 : 2 * W≤ 12+dM:=by omega
 have hSs_le : Ss≤ 4 * Sc+dM:=by omega
 have h12kc : 12 * kc+8 * Sc+9=6 * q+3 * u1+2 * Ss+2 * s_wt:=by linarith
 rcases hs_first with hs0 | ⟨_,hu_eq4,hs3⟩ | hstep
 · have hS0 : Ss=0∧Sc=0:=by omega
   linarith
 · linarith
 · linarith

private lemma _ag {d p q s v l2 f2 u u1 u2 T W : ℕ}
   {L' F' L_ge4 F_ge4 M : Multiset ℕ}
   (hp4 : 4≤ p) (hpq : p≤ q) (hs2 : 2≤ s) (hd_eq : p+q+s=d)
   (hcard : (L'.card+1)+(F'.card+1)=p+q)
   (hL_card_ge : s+2≤ L'.card+1) (hF_card_ge : s+2≤ F'.card+1)
   (hv_odd : Odd v) (hv3 : 3≤ v)
   (hL' : ∀ x ∈ L',Even x∧2≤ x) (hF' : ∀ y ∈ F',Even y∧2≤ y)
   (hLsum : 1+L'.sum=d) (hFsum : v+F'.sum=d)
   (hl2_eq : l2=L'.count 2)
   (hF_sp : F'=Multiset.replicate f2 2+F_ge4)
   (hL_sum_sp : 2 * l2+L_ge4.sum=L'.sum) (hF_sum_sp : 2 * f2+F_ge4.sum=F'.sum)
   (hL_card_sp : l2+L_ge4.card=L'.card) (hF_card_sp : f2+F_ge4.card=F'.card)
   (hlowF : 2 * f2≤ p - 3) (hl2_ge1 : 1≤ l2) (hf2_ge2 : 2≤ f2)
   (hL_ge4_1 : 1≤ L_ge4.card) (hF_ge4_1 : 1≤ F_ge4.card)
   (hL_ge4_4 : L_ge4.card * 4≤ L_ge4.sum) (hF_ge4_4 : F_ge4.card * 4≤ F_ge4.sum)
   (hu_fmem : u ∈ F_ge4) (hu_mem : u ∈ F') (hu4 : 4≤ u) (_hu_ev : Even u)
   (hM_eq : M=F_ge4.erase u) (hM_card : M.card+1=F_ge4.card) (hM_sum : u+M.sum=F_ge4.sum)
   (hM_ev4 : ∀ y ∈ M,Even y∧4≤ y) (hM_le_u : ∀ y ∈ M,y≤ u)
   (hF_sub4 : (F_ge4.map (fun y => y - 4)).sum+4 * F_ge4.card=F_ge4.sum)
   (hM_sub4 : (M.map (fun y => y - 4)).sum+4 * M.card=M.sum)
   (hM_sub_eq : (u - 4)+(M.map (fun y => y - 4)).sum=(F_ge4.map (fun y => y - 4)).sum)
   (hW_le : W≤ 2 * f2+2) (hW_le2 : W≤ 6+(M.map (fun y => y - 4)).sum / 2)
   (hstep_ev : ∀ y ∈ M,Even (y / 2+1)→ y / 2+1≤ W)
   (hstep_odd : ∀ x ∈ M,∀ y ∈ M.erase x,Odd (x / 2+1)→ Odd (y / 2+1) →
     (x / 2+1)+(y / 2+1)≤ W)
   (hu12 : u1+u2=u) (hu13 : 3≤ u1) (hu2o : Odd u2)
   (hT_eq : 2 * T+(u1 - 1)=2 * (q - 1))
   (hu_or : T % 2=0∨u=4)
   (hT_par : Even T ∨ ∃ a ∈ M,Odd (a / 2+1)∧a / 2+1≤ T) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘL'∧fullCycleType z=v::ₘF' ∧
     x * y * z=1∧Transitive x y z:=by
 have htot_even : ∀ rem : ℕ,(rem=0∨rem ∈ M) →
     T≤ (M.map (fun y => y / 2+1)).sum - (if rem=0 then 0 else rem / 2+1)+2 * f2:=by
   clear hstep_ev hstep_odd hT_par hu_or hW_le hW_le2;intro rem hrem;have hM_wt:=_O (M:=M) (fun y hy => (hM_ev4 y hy).1);rcases hrem with rfl | hrm
   · simp only [↓reduceIte,Nat.sub_zero];omega
   · have hr0 : rem≠ 0:=by have:=(hM_ev4 rem hrm).2;omega
     rw [if_neg hr0];have hr_le_u : rem≤ u:=hM_le_u rem hrm
     have h2rem : (u - 2)+(rem - 2)≤ F_ge4.sum - 2 * F_ge4.card:=by
       have hs2m:=sum_erase hrm
       have hm2:=_a (s:=M.erase rem) (m:=2)
         (fun y hy => by have:=(hM_ev4 y (mem_of_mem_erase hy)).2;omega)
       have hc2:=card_erase_add_one hrm;omega
     omega
 rcases _aq hM_ev4 hW_le hstep_ev hstep_odd hT_par htot_even with
   ⟨S,R,hM_sp,hs_ge,hs_le,hs_ev,hs_first⟩
 clear hT_par htot_even hstep_ev hstep_odd;obtain ⟨s_wt,hs_wt⟩ : ∃ s_wt,s_wt=(S.map (fun y => y / 2+1)).sum:=⟨_,rfl⟩;rw [← hs_wt] at hs_ge hs_le hs_ev hs_first;obtain ⟨m2,hm2⟩ : ∃ m2,m2=(T - s_wt) / 2:=⟨_,rfl⟩
 have hm2_2 : 2 * m2=T - s_wt:=by rcases hs_ev with ⟨t,ht⟩;omega
 clear hs_ev
 have hS_wt_eq : 2 * s_wt=S.sum+2 * S.card:=by
   rw [hs_wt];exact _O (M:=S)
     (fun y hy => (hM_ev4 y (by rw [hM_sp];exact mem_add.mpr (Or.inl hy))).1)
 have hS_sub4:=_V (M:=S) (fun y hy =>
   (hM_ev4 y (by rw [hM_sp];exact mem_add.mpr (Or.inl hy))).2)
 have hR_sub4:=_V (M:=R) (fun y hy =>
   (hM_ev4 y (by rw [hM_sp];exact mem_add.mpr (Or.inr hy))).2)
 have hs_first' : s_wt=0∨(T % 2=1∧u=4∧s_wt=3)∨s_wt+2 * f2+2≤ T+W:=by
   rcases hs_first with ⟨_,hs0⟩ | ⟨a,haM,ha_odd,hsa⟩ | hstep
   · exact Or.inl hs0
   · have ha_le : a≤ u:=hM_le_u a haM;have ha4 : 4≤ a:=(hM_ev4 a haM).2;rcases ha_odd with ⟨k3,hk3⟩;rcases hu_or with hTev | hu_eq4
     · omega
     · exact Or.inr (Or.inl ⟨by omega,hu_eq4,by omega⟩)
   · exact Or.inr (Or.inr hstep)
 clear hs_first hu_or;obtain ⟨kb,hkb⟩ : ∃ kb,kb=S.card+m2:=⟨_,rfl⟩
 have hkb_le : kb≤ q - 1:=by omega
 obtain ⟨kc,hkc⟩ : ∃ kc,kb+kc=q - 1:=⟨q - 1 - kb,Nat.add_sub_of_le hkb_le⟩
 have hS_sum : u1+(S+Multiset.replicate m2 2).sum=1+2 * kc:=by
   simp only [sum_add,sum_replicate,smul_eq_mul];omega
 have hF'_er_sp : F'.erase u=(S+Multiset.replicate m2 2)+(R+Multiset.replicate (f2 - m2) 2):=by
   have h1 : F'.erase u=Multiset.replicate f2 2+M:=by
     have h2:=congrArg (Multiset.erase · u) hF_sp;rw [Multiset.erase_add_right_pos _ hu_fmem,← hM_eq] at h2;exact h2
   rw [h1,hM_sp]
   have hrep : Multiset.replicate f2 2=Multiset.replicate m2 2+Multiset.replicate (f2 - m2) 2:=by
     rw [← replicate_add];congr 1;omega
   rw [hrep];abel
 have hS_exc4 : S.sum - 4 * S.card≤ (M.map (fun y => y - 4)).sum:=by
   have h1:=congrArg (fun m => (m.map (fun y => y - 4)).sum) hM_sp;rw [map_add,sum_add] at h1;exact Nat.sub_le_of_le_add (hS_sub4 ▸ Nat.add_le_add_right (h1 ▸ Nat.le_add_right _ _) _)
 have hS4 : 4 * S.card≤ S.sum:=hS_sub4 ▸ Nat.le_add_left _ _
 have hS2 : 2 * S.card≤ S.sum:=le_trans (Nat.mul_le_mul_right S.card (by decide : 2≤ 4)) hS4
 have hR_sum_eq : S.sum+R.sum=M.sum:=by
   have h1:=congrArg Multiset.sum hM_sp;rw [sum_add] at h1;exact h1.symm
 have hR_card_eq : S.card+R.card=M.card:=by
   have h2:=congrArg Multiset.card hM_sp;rw [card_add] at h2;exact h2.symm
 have hR2 : 2 * R.card≤ R.sum :=
   le_trans (Nat.mul_le_mul_right R.card (by decide : 2≤ 4)) (hR_sub4 ▸ Nat.le_add_left _ _)
 have hkc_lt_l2 : kc < l2:=by
   have hu1_le : u1≤ u - 1:=by rcases hu2o with ⟨b,rfl⟩;omega
   exact _bO hp4 hpq hs2 hd_eq hcard hL_card_ge hF_card_ge hv3 hLsum hFsum
     hL_sum_sp hF_sum_sp hL_card_sp hF_card_sp hlowF hl2_ge1 hf2_ge2 hL_ge4_1 hF_ge4_1
     hL_ge4_4 hF_ge4_4 hu4 hu1_le hu13 hT_eq hF_sub4 hM_sub_eq hW_le hW_le2
     hs_le hm2_2 hS_wt_eq hS_exc4 hS4 hkb hkc hs_first'
 clear hs_first' hF_sub4 hM_sub4 hM_sub_eq hW_le hW_le2 hS_sub4 hR_sub4 hS_exc4
 have hq2 : 2≤ q:=by linarith only [hp4,hpq]
 have hp2 : 2≤ p:=by linarith only [hp4]
 have hd_eq' : q+p+s=d:=by linarith only [hd_eq]
 have hcard' : (L'.card+1)+(F'.card+1)=q+p:=by linarith only [hcard]
 have hkc_lt_cnt : kc < L'.count 2:=hl2_eq ▸ hkc_lt_l2
 have hL_rem_pos : kc < L'.card:=by linarith only [hkc_lt_l2,hL_card_sp,hL_ge4_1]
 have hS_sum' : u1+S.sum+2 * m2=1+2 * kc:=by
   have h:=hS_sum;simp only [sum_add,sum_replicate,smul_eq_mul] at h;linarith only [h]
 have h2m2 : 2 * m2+s_wt=T:=by rw [hm2_2];exact Nat.sub_add_cancel hs_le
 have hq_sub : q - 1+1=q:=Nat.sub_add_cancel (by linarith only [hp4,hpq])
 have hp_sub : p - 1+1=p:=Nat.sub_add_cancel (by linarith only [hp4])
 have hu1_sub : u1 - 1+1=u1:=Nat.sub_add_cancel (by linarith only [hu13])
 have hd1_ge : q+1≤ 1+2 * kc:=by
   linarith only [h2m2,hq_sub,hu1_sub,hT_eq,hS_wt_eq,hkb,hkc,hS2,hu13]
 have hd1_le : 1+2 * kc≤ d - (p - 1):=by
   have hu2_ge1 : 1≤ u2:=by rcases hu2o with ⟨b,rfl⟩;omega
   have hm2_le : m2≤ f2:=by linarith only [h2m2,hs_ge]
   have hf2_sub : f2 - m2+m2=f2:=Nat.sub_add_cancel hm2_le
   have hd_ge : (1+2 * kc)+(p - 1)≤ d:=by
     linarith only [hS_sum',hR_sum_eq,hM_sum,hF_sum_sp,hFsum,hu12,hu2_ge1,hR2,
       hR_card_eq,hM_card,hF_card_sp,hLsum,hL_sum_sp,hL_card_sp,hL_ge4_4,hL_ge4_1,hv3,
       hcard,hkb,hkc,hf2_sub,hq_sub,hp_sub]
   exact Nat.le_sub_of_add_le hd_ge
 rcases _bH (f1:=q) (f2:=p) (u:=u) (u1:=u1) (u2:=u2)
     (kb:=kb) (kc:=kc) (S_F:=S+Multiset.replicate m2 2)
     (R_F:=R+Multiset.replicate (f2 - m2) 2)
     hq2 hp2 hd_eq' hcard' hv_odd hv3 hL' hF' hLsum hFsum hu_mem hu12 hu13 hu2o
     hF'_er_sp (by simp [hkb]) hS_sum hkc (Nat.le_of_lt hkc_lt_cnt) hL_rem_pos
     hd1_ge hd1_le (Or.inr (Or.inr hkc_lt_cnt)) with
   ⟨x,y,z,hx,hy,hz,hxyz,htr⟩
 exact ⟨x,y,z,by rw [hx,cons_swap],hy,hz,hxyz,htr⟩

private lemma _by {d p q s v : ℕ} {L' F' : Multiset ℕ}
   (hp4 : 4≤ p) (hpq : p≤ q) (hs2 : 2≤ s) (hd_eq : p+q+s=d)
   (hcard : (L'.card+1)+(F'.card+1)=p+q)
   (hL_card_ge : s+2≤ L'.card+1) (hF_card_ge : s+2≤ F'.card+1)
   (hv_odd : Odd v) (hv3 : 3≤ v)
   (hL' : ∀ x ∈ L',Even x∧2≤ x) (hF' : ∀ y ∈ F',Even y∧2≤ y)
   (hLsum : 1+L'.sum=d) (hFsum : v+F'.sum=d)
   (hL_ge4 : ∃ x ∈ L',4≤ x)
   (hf2_ge2 : 2≤ F'.count 2) (hl2_ge1 : 1≤ L'.count 2)
   (hF0 : F'.filter (4≤ ·)≠ 0)
   (hlowF : 2 * F'.count 2≤ p - 3) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘL'∧fullCycleType z=v::ₘF' ∧
     x * y * z=1∧Transitive x y z:=by
 set l2:=L'.count 2;set f2:=F'.count 2;set L_ge4:=L'.filter (4≤ ·);set F_ge4:=F'.filter (4≤ ·);have hL_sp : L'=Multiset.replicate l2 2+L_ge4:=_G hL';have hF_sp : F'=Multiset.replicate f2 2+F_ge4:=_G hF'
 have hL_sum_sp : 2 * l2+L_ge4.sum=L'.sum:=by
   have:=congrArg Multiset.sum hL_sp;simp [Nat.mul_comm] at this;omega
 have hF_sum_sp : 2 * f2+F_ge4.sum=F'.sum:=by
   have:=congrArg Multiset.sum hF_sp;simp [Nat.mul_comm] at this;omega
 have hL_card_sp : l2+L_ge4.card=L'.card:=by
   have:=congrArg Multiset.card hL_sp;simp at this;omega
 have hF_card_sp : f2+F_ge4.card=F'.card:=by
   have:=congrArg Multiset.card hF_sp;simp at this;omega
 rcases _E hF0 with ⟨u,hu_fmem,hu_max⟩;have hu_mem : u ∈ F':=(Multiset.mem_filter.mp hu_fmem).1;have hu4 : 4≤ u:=(Multiset.mem_filter.mp hu_fmem).2;have hu_ev : Even u:=(hF' u hu_mem).1
 have hL_ge4_1 : 1≤ L_ge4.card:=by
   rcases hL_ge4 with ⟨x0,hx0,hx04⟩;exact Multiset.card_pos.mpr (_y (Multiset.mem_filter.mpr ⟨hx0,hx04⟩))
 have hF_ge4_1 : 1≤ F_ge4.card:=Multiset.card_pos.mpr hF0
 have hL_ge4_4 : L_ge4.card * 4≤ L_ge4.sum :=
   _a (fun x hx => (Multiset.mem_filter.mp hx).2)
 have hF_ge4_4 : F_ge4.card * 4≤ F_ge4.sum :=
   _a (fun y hy => (Multiset.mem_filter.mp hy).2)
 set M:=F_ge4.erase u;have hM_card : M.card+1=F_ge4.card:=card_erase_add_one hu_fmem;have hM_sum : u+M.sum=F_ge4.sum:=sum_erase hu_fmem
 have hM_ev4 : ∀ y ∈ M,Even y∧4≤ y:=fun y hy =>
   ⟨(hF' y (Multiset.mem_filter.mp (mem_of_mem_erase hy)).1).1,
    (Multiset.mem_filter.mp (mem_of_mem_erase hy)).2⟩
 have hM_le_u : ∀ y ∈ M,y≤ u:=fun y hy => hu_max y (mem_of_mem_erase hy);have hF_sub4:=_V (M:=F_ge4) (fun y hy => (Multiset.mem_filter.mp hy).2);have hM_sub4:=_V (M:=M) (fun y hy => (hM_ev4 y hy).2)
 have hM_sub_eq : (u - 4)+(M.map (fun y => y - 4)).sum=(F_ge4.map (fun y => y - 4)).sum:=by
   have:=congrArg (fun m => (m.map (fun y => y - 4)).sum) (cons_erase hu_fmem);simpa [M] using this
 have h2f2_ge : 6+(u - 4)+(M.map (fun y => y - 4)).sum≤ 2 * f2+2:=by omega
 obtain ⟨W,hW_eq⟩ : ∃ W,W=min (2 * f2+2) (6+(M.map (fun y => y - 4)).sum / 2):=⟨_,rfl⟩;have hW_le : W≤ 2 * f2+2:=hW_eq ▸ min_le_left _ _;have hW_le2 : W≤ 6+(M.map (fun y => y - 4)).sum / 2:=hW_eq ▸ min_le_right _ _
 have hstep_ev : ∀ y ∈ M,Even (y / 2+1)→ y / 2+1≤ W:=by
   intro y hy _
   have h1 : y - 4≤ (M.map (fun z => z - 4)).sum :=
     Multiset.le_sum_of_mem (mem_map_of_mem (fun z => z - 4) hy)
   have hy4:=(hM_ev4 y hy).2
   rw [hW_eq];exact le_min (by omega) (by omega)
 have hstep_odd : ∀ x ∈ M,∀ y ∈ M.erase x,Odd (x / 2+1)→ Odd (y / 2+1) →
     (x / 2+1)+(y / 2+1)≤ W:=by
   intro x hx y hy hox hoy;have hx4:=(hM_ev4 x hx).2;have hy4:=(hM_ev4 y (mem_of_mem_erase hy)).2
   have h1 : (x - 4)+(y - 4)≤ (M.map (fun z => z - 4)).sum:=by
     have hsp : M=x::ₘy::ₘ(M.erase x).erase y:=by
       rw [cons_erase hy,cons_erase hx]
     rw [hsp];simp only [Multiset.map_cons,Multiset.sum_cons];omega
   rcases (hM_ev4 x hx).1 with ⟨a,rfl⟩;rcases (hM_ev4 y (mem_of_mem_erase hy)).1 with ⟨b,rfl⟩;rcases hox with ⟨c,hc⟩;rcases hoy with ⟨e,he⟩
   rw [hW_eq];exact le_min (by omega) (by omega)
 set T0:=q - 1 - (u - 2) / 2
 by_cases hT0_ev : Even T0
 · exact _ag hp4 hpq hs2 hd_eq hcard hL_card_ge hF_card_ge
     hv_odd hv3 hL' hF' hLsum hFsum rfl hF_sp hL_sum_sp hF_sum_sp hL_card_sp hF_card_sp
     hlowF hl2_ge1 hf2_ge2 hL_ge4_1 hF_ge4_1 hL_ge4_4 hF_ge4_4 hu_fmem hu_mem hu4 hu_ev
     rfl hM_card hM_sum hM_ev4 hM_le_u hF_sub4 hM_sub4 hM_sub_eq hW_le hW_le2 hstep_ev hstep_odd
     (u1:=u - 1) (u2:=1) (T:=T0)
     (by omega) (by omega) ⟨0,rfl⟩
     (by rcases hu_ev with ⟨a,rfl⟩;omega) (Or.inl (by rcases hT0_ev with ⟨t,ht⟩;omega)) (Or.inl hT0_ev)
 · by_cases hu6 : 6≤ u
   · have hT1_ev : Even (T0+1):=by
       rcases Nat.not_even_iff_odd.mp hT0_ev with ⟨t,ht⟩;exact ⟨t+1,by omega⟩
     exact _ag hp4 hpq hs2 hd_eq hcard hL_card_ge hF_card_ge
       hv_odd hv3 hL' hF' hLsum hFsum rfl hF_sp hL_sum_sp hF_sum_sp hL_card_sp hF_card_sp
       hlowF hl2_ge1 hf2_ge2 hL_ge4_1 hF_ge4_1 hL_ge4_4 hF_ge4_4 hu_fmem hu_mem hu4 hu_ev
       rfl hM_card hM_sum hM_ev4 hM_le_u hF_sub4 hM_sub4 hM_sub_eq hW_le hW_le2 hstep_ev hstep_odd
       (u1:=u - 3) (u2:=3) (T:=T0+1)
       (by omega) (by omega) ⟨1,rfl⟩
       (by rcases hu_ev with ⟨a,rfl⟩;omega) (Or.inl (by rcases hT1_ev with ⟨t,ht⟩;omega)) (Or.inl hT1_ev)
   · have hu_eq4 : u=4:=by rcases hu_ev with ⟨a,rfl⟩;omega
     have hM_ne : M≠ 0:=by
       intro hM0
       have hF_sing : F_ge4={4}:=by
         rw [← cons_erase hu_fmem,show F_ge4.erase u=M from rfl,hM0,hu_eq4];rfl
       rw [hF_sing,Multiset.sum_singleton] at hF_sum_sp;rw [hF_sing,Multiset.card_singleton] at hF_card_sp;omega
     rcases exists_mem_of_ne_zero hM_ne with ⟨y0,hy0⟩
     have hy0_eq4 : y0=4:=by have:=hM_le_u y0 hy0;have:=(hM_ev4 y0 hy0).2;omega
     exact _ag hp4 hpq hs2 hd_eq hcard hL_card_ge hF_card_ge
       hv_odd hv3 hL' hF' hLsum hFsum rfl hF_sp hL_sum_sp hF_sum_sp hL_card_sp hF_card_sp
       hlowF hl2_ge1 hf2_ge2 hL_ge4_1 hF_ge4_1 hL_ge4_4 hF_ge4_4 hu_fmem hu_mem hu4 hu_ev
       rfl hM_card hM_sum hM_ev4 hM_le_u hF_sub4 hM_sub4 hM_sub_eq hW_le hW_le2 hstep_ev hstep_odd
       (u1:=3) (u2:=1) (T:=T0)
       (by omega) (by omega) ⟨0,rfl⟩
       (by omega) (Or.inr hu_eq4)
       (Or.inr ⟨y0,hy0,by rw [hy0_eq4];exact ⟨1,rfl⟩,by rw [hy0_eq4];omega⟩)

private lemma _bU {d p q s v : ℕ} {L' F' : Multiset ℕ}
   (hp3 : 3≤ p) (hpq : p≤ q) (hs2 : 2≤ s) (hd_eq : p+q+s=d)
   (hcard : (L'.card+1)+(F'.card+1)=p+q)
   (hL_card_ge : s+2≤ L'.card+1) (hF_card_ge : s+2≤ F'.card+1)
   (hv_odd : Odd v) (hv3 : 3≤ v)
   (hL' : ∀ x ∈ L',Even x∧2≤ x) (hF' : ∀ y ∈ F',Even y∧2≤ y)
   (hLsum : 1+L'.sum=d) (hFsum : v+F'.sum=d)
   (hL_ge4 : ∃ x ∈ L',4≤ x) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘL'∧fullCycleType z=v::ₘF' ∧
     x * y * z=1∧Transitive x y z:=by
 set l2:=L'.count 2;set f2:=F'.count 2;set L_ge4:=L'.filter (4≤ ·);set F_ge4:=F'.filter (4≤ ·);have hL_sp : L'=Multiset.replicate l2 2+L_ge4:=_G hL';have hF_sp : F'=Multiset.replicate f2 2+F_ge4:=_G hF'
 have hL_sum_sp : 2 * l2+L_ge4.sum=L'.sum:=by
   have:=congrArg Multiset.sum hL_sp;simp [Nat.mul_comm] at this;omega
 have hF_sum_sp : 2 * f2+F_ge4.sum=F'.sum:=by
   have:=congrArg Multiset.sum hF_sp;simp [Nat.mul_comm] at this;omega
 have hL_card_sp : l2+L_ge4.card=L'.card:=by
   have:=congrArg Multiset.card hL_sp;simp at this;omega
 have hF_card_sp : f2+F_ge4.card=F'.card:=by
   have:=congrArg Multiset.card hF_sp;simp at this;omega
 have hd_odd : Odd d:=by
   have hL'_ev : Even L'.sum:=by
     clear hLsum hFsum hL_sp hF_sp hL_sum_sp hF_sum_sp hL_card_sp hF_card_sp hL_ge4 hcard hL_card_ge
     induction L' using Multiset.induction with
     | empty => exact ⟨0,rfl⟩
     | cons a t ih =>
       rw [Multiset.sum_cons]
       exact (hL' a (mem_cons_self a t)).1.add
         (ih (fun x hx => hL' x (Multiset.mem_cons_of_mem hx)))
   rcases hL'_ev with ⟨m,hm⟩;exact ⟨m,by omega⟩
 have hf2_ge2 : 2≤ f2:=by
   have h1 : F_ge4.card * 4≤ F_ge4.sum :=
     _a (fun y hy => (Multiset.mem_filter.mp hy).2)
   have h2 : L_ge4.card * 2+2≤ L_ge4.sum:=by
     rcases hL_ge4 with ⟨x0,hx0,hx04⟩;have hx0_in : x0 ∈ L_ge4:=Multiset.mem_filter.mpr ⟨hx0,hx04⟩
     have hge:=_a (s:=L_ge4.erase x0) (m:=4)
       (fun x hx => (Multiset.mem_filter.mp (mem_of_mem_erase hx)).2)
     have hc:=card_erase_add_one hx0_in;have hs:=sum_erase hx0_in;omega
   omega
 have hl2_ge1 : 1≤ l2:=by
   have h1 : L_ge4.card * 4≤ L_ge4.sum :=
     _a (fun x hx => (Multiset.mem_filter.mp hx).2)
   have h2 : F_ge4.card * 2≤ F_ge4.sum :=
     _a (fun y hy => by have:=(Multiset.mem_filter.mp hy).2;omega)
   omega
 by_cases h1 : Odd p∧(p - 3) / 2≤ l2∧(p - 1) / 2≤ f2
 · rcases h1 with ⟨hp_odd,hl,hf⟩
   exact _aO (k:=(p - 3) / 2)
     (by rcases hp_odd with ⟨m,rfl⟩;omega) hs2 hd_eq hcard hv_odd hv3 hL' hF' hLsum hFsum hL_ge4 hl (by omega)
 by_cases h2 : Odd q∧(q - 3) / 2≤ l2∧(q - 1) / 2≤ f2
 · rcases h2 with ⟨hq_odd,hl,hf⟩
   rcases _aO (f:=q) (f_other:=p) (k:=(q - 3) / 2)
       (by rcases hq_odd with ⟨m,rfl⟩;omega) hs2 (by omega) (by omega) hv_odd hv3 hL' hF' hLsum hFsum hL_ge4 hl (by omega) with
     ⟨x,y,z,hx,hy,hz,hxyz,htr⟩
   exact ⟨x,y,z,by rw [hx,cons_swap],hy,hz,hxyz,htr⟩
 by_cases h3 : Even p∧(∃ u ∈ F',4≤ u)∧(p - 2) / 2≤ l2∧(p - 2) / 2≤ f2
 · rcases h3 with ⟨hp_ev,hu_ex,hl,hf⟩
   exact _bb (k:=(p - 2) / 2)
     (by rcases hp_ev with ⟨m,rfl⟩;omega) (by rcases hp_ev with ⟨m,rfl⟩;omega)
     hs2 hd_eq hcard hv_odd hv3 hL' hF' hLsum hFsum hu_ex hl hf
 by_cases h4 : Even q∧(∃ u ∈ F',4≤ u)∧(q - 2) / 2≤ l2∧(q - 2) / 2≤ f2
 · rcases h4 with ⟨hq_ev,hu_ex,hl,hf⟩
   rcases _bb (f:=q) (f_other:=p) (k:=(q - 2) / 2)
       (by rcases hq_ev with ⟨m,rfl⟩;omega) (by rcases hq_ev with ⟨m,rfl⟩;omega)
       hs2 (by omega) (by omega) hv_odd hv3 hL' hF' hLsum hFsum hu_ex hl hf with
     ⟨x,y,z,hx,hy,hz,hxyz,htr⟩
   exact ⟨x,y,z,by rw [hx,cons_swap],hy,hz,hxyz,htr⟩
 have hp4 : 4≤ p:=by
   by_contra hp3'
   have hpeq : p=3:=by omega
   exact h1 ⟨hpeq ▸ ⟨1,rfl⟩,by omega,by omega⟩
 by_cases h5 : p - 1 < L'.card∧_aN (L'.sort (· ≤ ·)) (p - 1)+3≤ v ∧
     _aN (L'.sort (· ≤ ·)) (p - 1)+q+1≤ d
 · exact _bY hp3 hs2 hd_eq hcard hL' hF' hLsum hFsum h5.1 h5.2.1 h5.2.2
 by_cases hF0 : F_ge4=0
 · exact _bz hp4 hpq hs2 hd_eq hd_odd hcard hL_card_ge hF_card_ge
     hv_odd hv3 hL' hF' hLsum hFsum hL_ge4 hf2_ge2 hl2_ge1 h5 hF0
 · have hu_ex : ∃ u ∈ F',4≤ u:=by
     rcases exists_mem_of_ne_zero hF0 with ⟨u,hu⟩;exact ⟨u,(Multiset.mem_filter.mp hu).1,(Multiset.mem_filter.mp hu).2⟩
   have hlow : 2 * l2≤ p - 2∨2 * f2≤ p - 3:=by
     by_cases hp_ev : Even p
     · by_contra hboth;push Not at hboth
       rcases hp_ev with ⟨m,hm⟩
       exact h3 ⟨⟨m,hm⟩,hu_ex,by omega,by omega⟩
     · by_contra hboth;push Not at hboth
       rcases Nat.not_even_iff_odd.mp hp_ev with ⟨m,hm⟩
       exact h1 ⟨⟨m,hm⟩,by omega,by omega⟩
   by_cases hlowL : 2 * l2≤ p - 2
   · exact _bx hp4 hpq hs2 hd_eq hcard hL_card_ge hF_card_ge
       hv_odd hv3 hL' hF' hLsum hFsum hL_ge4 hf2_ge2 hl2_ge1 hF0 hlowL
   · exact _by hp4 hpq hs2 hd_eq hcard hL_card_ge hF_card_ge
       hv_odd hv3 hL' hF' hLsum hFsum hL_ge4 hf2_ge2 hl2_ge1 hF0 (by omega)

private theorem h1_main :
   OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1:=by
 intro d _ a b c ha hb hc ha4 hab hbc hsum _ hr2 h2a hone hcase1 _ _ _ _;rcases _c2 ha hr2 with ⟨p,q,hp2,hpq,ha_eq⟩;set s:=a.count 1
 have ha_card : a.card=2+s:=by
   have:=congrArg Multiset.card ha_eq;simp at this;omega
 have hd_eq : p+q+s=d:=by
   have:=congrArg Multiset.sum ha_eq;rw [ha.2.1] at this;simp at this;omega
 have hs2 : 2≤ s:=by omega
 have hp3 : 3≤ p:=by
   have hpm : p ∈ a:=by rw [ha_eq];simp
   have : p≠ 2:=fun h => h2a (h ▸ hpm);omega
 have hbc_card : b.card+c.card=p+q:=by omega
 rw [ha_eq]
 have hnorm : ∀ {L F : Multiset ℕ},
     Branch d L→ Branch d F →
     s+2≤ L.card→ s+2≤ F.card→ L.card+F.card=p+q →
     1 ∈ L→ L.count 1=1→ 1 ∉ F →
     ((∀ x ∈ L,x≤ 2)∨(∀ y ∈ F,y≤ 2)∨(L.filter Odd).card+(F.filter Odd).card≤ 2) →
     ∃ x y z : Perm (Fin d),
       fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
       fullCycleType y=L∧fullCycleType z=F ∧
       x * y * z=1∧Transitive x y z:=by
   intro L F hL hF hL_ge hF_ge hLF_card h1L hL1 h1nF hcase
   have hF2 : ∀ y ∈ F,2≤ y:=by
     intro y hy;have hpos:=hF.1 y hy;have hne1 : y≠ 1:=fun h => h1nF (h ▸ hy);omega
   have hF_not_le2 : ¬ ∀ y ∈ F,y≤ 2:=by
     intro hle2
     have h2dvd : ∀ y ∈ F,2 ∣ y:=fun y hy => by
       have:=hF2 y hy;have:=hle2 y hy;rw [show y=2 by omega]
     have hg2 : 2 ∣ F.gcd:=dvd_gcd.mpr h2dvd;rw [hF.2.2.2] at hg2;omega
   rcases hcase with hL_le2 | hF_le2 | hodd2
   · set L':=L.erase 1
     have hL'_all2 : ∀ x ∈ L',x=2:=by
       intro x hx;have hxL : x ∈ L:=mem_of_mem_erase hx;have hpos:=hL.1 x hxL;have hle:=hL_le2 x hxL
       have hne1 : x≠ 1:=by
         intro hx1;subst hx1;have hc : L'.count 1=L.count 1 - 1:=count_erase_self (a:=1) (s:=L);have hpos':=count_pos.mpr hx;omega
       omega
     set k:=L'.card
     have hL'_rep : L'=Multiset.replicate k 2 :=
       eq_replicate.mpr ⟨rfl,hL'_all2⟩
     have hL_eq : L=1::ₘMultiset.replicate k 2:=by
       rw [← hL'_rep,cons_erase h1L]
     have hd_k : d=2 * k+1:=by
       have:=congrArg Multiset.sum hL_eq;rw [hL.2.1] at this;simp at this;omega
     have hFk_card : F.card+(k+1)=p+q:=by
       have:=congrArg Multiset.card hL_eq;simp at this;omega
     apply _Y;rw [hL_eq]
     exact _bk hd_k hF hp3 hpq hs2 hd_eq hFk_card (by omega) hF2
   · exact absurd hF_le2 hF_not_le2
   · set L':=L.erase 1;have hL_eq : L=1::ₘL':=(cons_erase h1L).symm
     have hL_odd1 : 1≤ (L.filter Odd).card :=
       Multiset.card_pos.mpr (_y (Multiset.mem_filter.mpr ⟨h1L,(⟨0,rfl⟩ : Odd 1)⟩))
     have hF_odd1 : 1≤ (F.filter Odd).card:=by
       by_contra h0
       have hF_ev : ∀ y ∈ F,2 ∣ y:=by
         intro y hy
         have hno : ¬ Odd y:=fun ho =>
           h0 (Multiset.card_pos.mpr (_y (Multiset.mem_filter.mpr ⟨hy,ho⟩)))
         exact even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hno)
       have hg2 : 2 ∣ F.gcd:=dvd_gcd.mpr hF_ev;rw [hF.2.2.2] at hg2;omega
     have hLo_eq1 : (L.filter Odd).card=1:=by omega
     have hFo_eq1 : (F.filter Odd).card=1:=by omega
     have hL'_ev : ∀ x ∈ L',Even x∧2≤ x:=by
       intro x hx;have hxL : x ∈ L:=mem_of_mem_erase hx;have hpos:=hL.1 x hxL
       have hne1 : x≠ 1:=by
         intro hx1;subst hx1;have hc : L'.count 1=L.count 1 - 1:=count_erase_self (a:=1) (s:=L);have hpos':=count_pos.mpr hx;omega
       have hxe : Even x:=by
         by_contra hno
         have hxo:=Nat.not_even_iff_odd.mp hno
         have hmem : x ∈ (L.filter Odd).erase 1 :=
           (mem_erase_of_ne hne1).mpr (Multiset.mem_filter.mpr ⟨hxL,hxo⟩)
         have h1_in : 1 ∈ L.filter Odd:=Multiset.mem_filter.mpr ⟨h1L,⟨0,rfl⟩⟩;have h1:=card_erase_add_one h1_in;have h2 : 1≤ ((L.filter Odd).erase 1).card:=Multiset.card_pos.mpr (_y hmem);omega
       exact ⟨hxe,by omega⟩
     rcases exists_mem_of_ne_zero (Multiset.card_pos.mp (by omega : 0 < (F.filter Odd).card)) with
       ⟨v,hv_fmem⟩
     have hv_mem : v ∈ F:=(Multiset.mem_filter.mp hv_fmem).1;have hv_odd : Odd v:=(Multiset.mem_filter.mp hv_fmem).2
     have hv3 : 3≤ v:=by have:=hF2 v hv_mem;rcases hv_odd with ⟨m,rfl⟩;omega
     set F':=F.erase v;have hF_eq : F=v::ₘF':=(cons_erase hv_mem).symm
     have hF'_ev : ∀ y ∈ F',Even y∧2≤ y:=by
       intro y hy;have hyF : y ∈ F:=mem_of_mem_erase hy
       have hye : Even y:=by
         by_contra hno
         have hyo:=Nat.not_even_iff_odd.mp hno
         have hne : y≠ v:=by
           intro hyv;subst hyv
           have hcnt1 : F.count y=1:=by
             have hsub : Multiset.replicate (F.count y) y≤ F.filter Odd:=by
               rw [Multiset.le_iff_count];intro z
               by_cases hz : y=z
               · subst hz;simp [hv_odd]
               · simp [count_replicate,hz]
             have hle:=Multiset.card_le_card hsub;simp at hle;have:=count_pos.mpr hv_mem;omega
           have hc : F'.count y=F.count y - 1:=count_erase_self (a:=y) (s:=F);have hp:=count_pos.mpr hy;omega
         have hmem : y ∈ (F.filter Odd).erase v :=
           (mem_erase_of_ne hne).mpr (Multiset.mem_filter.mpr ⟨hyF,hyo⟩)
         have h1:=card_erase_add_one hv_fmem;have h2 : 1≤ ((F.filter Odd).erase v).card:=Multiset.card_pos.mpr (_y hmem);omega
       exact ⟨hye,hF2 y hyF⟩
     by_cases hL_ge4 : ∃ x ∈ L',4≤ x
     · rw [hL_eq,hF_eq]
       exact _bU hp3 hpq hs2 hd_eq
         (by have c1:=congrArg Multiset.card hL_eq;have c2:=congrArg Multiset.card hF_eq;simp at c1 c2;omega)
         (by have c1:=congrArg Multiset.card hL_eq;simp at c1;omega)
         (by have c2:=congrArg Multiset.card hF_eq;simp at c2;omega)
         hv_odd hv3 hL'_ev hF'_ev
         (by have s1:=congrArg Multiset.sum hL_eq;rw [hL.2.1] at s1;simp at s1;omega)
         (by have s2:=congrArg Multiset.sum hF_eq;rw [hF.2.1] at s2;simp at s2;omega)
         hL_ge4
     · push Not at hL_ge4
       have hL'_all2 : ∀ x ∈ L',x=2:=fun x hx => by
         rcases (hL'_ev x hx).1 with ⟨m,hm⟩;have:=(hL'_ev x hx).2;have:=hL_ge4 x hx;omega
       set k:=L'.card;have hL'_rep : L'=Multiset.replicate k 2:=eq_replicate.mpr ⟨rfl,hL'_all2⟩
       have hL_eq2 : L=1::ₘMultiset.replicate k 2:=by rw [hL_eq,hL'_rep]
       have hd_k : d=2 * k+1:=by
         have:=congrArg Multiset.sum hL_eq2;rw [hL.2.1] at this;simp at this;omega
       have hFk_card : F.card+(k+1)=p+q:=by
         have:=congrArg Multiset.card hL_eq2;simp at this;omega
       apply _Y;rw [hL_eq2]
       exact _bk hd_k hF hp3 hpq hs2 hd_eq hFk_card (by omega) hF2
 rcases hone with ⟨h1b,h1nc,hb1⟩ | ⟨h1nb,h1c,hc1⟩
 · exact hnorm hb hc (by omega) (by omega) hbc_card h1b hb1 h1nc hcase1
 · apply _Y
   exact hnorm hc hb (by omega) (by omega) (by omega) h1c hc1 h1nb
     (by rcases hcase1 with h | h | h;exact Or.inr (Or.inl h);exact Or.inl h;exact Or.inr (Or.inr (by omega)))

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1

theorem OMA.solution :
   OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 :=
 OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1.h1_main
