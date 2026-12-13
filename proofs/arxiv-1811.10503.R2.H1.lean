import OMAReductions.R_arxiv_1811_10503_R2
section RedScope
namespace OMA.SunPowerPermutation
open Finset Subgroup
theorem zpowers_pow_eq_of_coprime {G:Type*} [Group G] (a:G) (i:ℕ)
    (hi:(orderOf a).Coprime i):zpowers (a^i)=zpowers a:=by
  apply le_antisymm
  · exact zpowers_le.mpr (npow_mem_zpowers a i)
  · exact zpowers_le.mpr (mem_zpowers_pow_iff.mpr hi.symm.gcd_eq_one)
theorem zpowers_eq_of_power_collision {G:Type*} [Group G] {a b:G} {i j:ℕ}
    (ha:(orderOf a).Coprime i) (hb:(orderOf b).Coprime j) (h:a^i=b^j) :
    zpowers a=zpowers b:=by
  rw [← zpowers_pow_eq_of_coprime a i ha,← zpowers_pow_eq_of_coprime b j hb,h]
theorem power_order_coprime_of_no_small {G:Type*} [Group G] [Finite G]
    {n:ℕ} (hsmall:∀ x:G,orderOf x∉Icc 2 (n+1))
    (x:G) {i:ℕ} (hi:0 < i) (hin:i ≤ n):(orderOf x).Coprime i:=by
  by_contra hn
  obtain ⟨p,hp,hpd,hpi⟩:=Nat.Prime.not_coprime_iff_dvd.mp hn
  have hpos:orderOf x≠0:=(isOfFinOrder_of_finite x).orderOf_pos.ne'
  apply hsmall (x^(orderOf x / p))
  rw [orderOf_pow_orderOf_div hpos hpd]
  exact mem_Icc.mpr ⟨hp.two_le,(Nat.le_of_dvd hi hpi).trans (hin.trans (Nat.le_succ _))⟩
theorem zpowers_eq_of_small_power_collision {G:Type*} [Group G] [Finite G]
    {n:ℕ} (hsmall:∀ x:G,orderOf x∉Icc 2 (n+1))
    {a b:G} {i j:ℕ} (hi:0 < i) (hin:i ≤ n) (hj:0 < j) (hjn:j ≤ n)
    (h:a^i=b^j):zpowers a=zpowers b :=
  zpowers_eq_of_power_collision (power_order_coprime_of_no_small hsmall a hi hin)
    (power_order_coprime_of_no_small hsmall b hj hjn) h
open Finset Subgroup
private theorem order_coprime_of_le_successor {G:Type*} [Group G] [Finite G]
    {n:ℕ} (hsmall:∀ x:G,orderOf x∉Icc 2 (n+1))
    (x:G) {u:ℕ} (hu:0 < u) (hun:u ≤ n+1):(orderOf x).Coprime u:=by
  by_contra hn
  obtain ⟨p,hp,hpd,hpu⟩:=Nat.Prime.not_coprime_iff_dvd.mp hn
  have hx0:orderOf x≠0:=(isOfFinOrder_of_finite x).orderOf_pos.ne'
  apply hsmall (x^(orderOf x / p))
  rw [orderOf_pow_orderOf_div hx0 hpd]
  exact mem_Icc.mpr ⟨hp.two_le,(Nat.le_of_dvd hu hpu).trans hun⟩
theorem pair_collision_order_dvd {G:Type*} [Group G] {x y:G} {r s:ℕ}
    (hrs:r ≤ s) (h₁:x^r=y^s) (h₂:y^r=x^s) :
    orderOf x ∣ (s - r) * (r+s):=by
  have heq:x^(r * r)=x^(s * s):=by
    calc
      x^(r * r)=(x^r)^r:=pow_mul ..
      _=(y^s)^r:=congrArg (·^r) h₁
      _=(y^r)^s:=pow_right_comm ..
      _=(x^s)^s:=congrArg (·^s) h₂
      _=x^(s * s):=(pow_mul ..).symm
  have hfactor:s * s - r * r=(s - r) * (r+s):=by
    rw [Nat.sub_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm s r]
    omega
  rw [← hfactor]
  exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul hrs hrs)).mp (pow_eq_pow_iff_modEq.mp heq)
theorem either_pair_orientation_of_coprime {G:Type*} [Group G] {x y:G}
    (hxy:x≠y) {r s:ℕ} (hrs:r ≤ s)
    (hdiff:(orderOf x).Coprime (s - r)) (hsum:(orderOf x).Coprime (r+s))
    (hy:(orderOf y).Coprime s):x^r≠y^s∨y^r≠x^s:=by
  by_cases h₁:x^r=y^s
  · right
    intro h₂
    have hxord:orderOf x=1:=by
      rw [← Nat.gcd_eq_left (pair_collision_order_dvd hrs h₁ h₂)]
      exact (hdiff.mul_right hsum).gcd_eq_one
    have hx1:x=1:=orderOf_eq_one_iff.mp hxord
    have hydvd:orderOf y ∣ s:=orderOf_dvd_of_pow_eq_one (by simpa [hx1] using h₁.symm)
    have hy1:y=1:=orderOf_eq_one_iff.mp ((Nat.gcd_eq_left hydvd).symm.trans hy.gcd_eq_one)
    exact hxy (hx1.trans hy1.symm)
  · exact Or.inl h₁
theorem either_pair_orientation {G:Type*} [Group G] [Finite G]
    {n:ℕ} (hsmall:∀ x:G,orderOf x∉Icc 2 (n+1)) {x y:G}
    (hxy:x≠y) {r s:ℕ} (hrs:r < s) (hsum:r+s ≤ n+1) :
    x^r≠y^s∨y^r≠x^s :=
  either_pair_orientation_of_coprime hxy hrs.le
    (order_coprime_of_le_successor hsmall x (by omega) (by omega))
    (order_coprime_of_le_successor hsmall x (by omega) hsum)
    (order_coprime_of_le_successor hsmall y (by omega) (by omega))
theorem exists_distinct_powers_of_pairs {G:Type*} [Group G] [Finite G]
    (m:ℕ) (hsmall:∀ g:G,orderOf g∉Icc 2 (2 * m+1))
    (x y:Fin m → G) (hp:∀ j,x j≠y j)
    (hclass:∀ j,zpowers (x j)=zpowers (y j))
    (hsep:∀ i j,i≠j → zpowers (x i)≠zpowers (x j)) :
    ∃ a:Fin (2 * m) → G,Function.Injective a ∧
      Set.range a=Set.range x ∪ Set.range y ∧
      Function.Injective (fun i=>a i^(i.val+1)):=by
  classical
  let slots:Fin m × Bool → Fin (2 * m):=fun p =>
    ⟨if p.2 then 2 * m - 1 - p.1.val else p.1.val,by
      have h:=p.1.isLt
      split <;> omega⟩
  have hsInj:Function.Injective slots:=by
    rintro ⟨i,bi⟩ ⟨j,bj⟩ h
    have h:=congrArg Fin.val h
    have hi:=i.isLt
    have hj:=j.isLt
    cases bi <;> cases bj <;> simp [slots] at h ⊢ <;> omega
  let e:(Fin m × Bool) ≃ Fin (2 * m):=Equiv.ofBijective slots
    ((Fintype.bijective_iff_injective_and_card slots).mpr ⟨hsInj,by
      simp [Fintype.card_prod,mul_comm]⟩)
  let pairs:Fin m → G × G:=fun j =>
    if x j^(j.val+1)≠y j^(2 * m - j.val) then (x j,y j) else (y j,x j)
  have hpairs (j:Fin m):pairs j=(x j,y j)∨pairs j=(y j,x j):=by
    unfold pairs
    split <;> simp
  have hpowers (j:Fin m):(pairs j).1^(j.val+1)≠(pairs j).2^(2 * m - j.val):=by
    have hj:=j.isLt
    have hor:=either_pair_orientation hsmall (hp j)
      (show j.val+1 < 2 * m - j.val by omega)
      (show j.val+1+(2 * m - j.val) ≤ 2 * m+1 by omega)
    unfold pairs
    split
    · assumption
    · exact hor.resolve_left ‹¬ _›
  let a₀:Fin m × Bool → G:=fun p=>if p.2 then (pairs p.1).2 else (pairs p.1).1
  have hcyclic (p:Fin m × Bool):zpowers (a₀ p)=zpowers (x p.1):=by
    obtain ⟨j,b⟩:=p
    rcases hpairs j with h | h <;> cases b <;> simp [a₀,h,← hclass j]
  have hpairInj (f:Fin m × Bool → G)
      (hf:∀ p,zpowers (f p)=zpowers (x p.1))
      (hne:∀ j,f (j,false)≠f (j,true)):Function.Injective f:=by
    rintro ⟨i,bi⟩ ⟨j,bj⟩ h
    have hij:i=j:=by
      by_contra hij
      exact hsep i j hij ((hf (i,bi)).symm.trans ((congrArg zpowers h).trans (hf (j,bj))))
    subst j
    cases bi <;> cases bj
    · rfl
    · exact (hne i h).elim
    · exact (hne i h.symm).elim
    · rfl
  have hOrdInj:Function.Injective a₀:=hpairInj a₀ hcyclic fun j=>by
    rcases hpairs j with h | h
    · simpa [a₀,h] using hp j
    · simpa [a₀,h] using (hp j).symm
  have hrange:Set.range a₀=Set.range x ∪ Set.range y:=by
    ext z
    constructor
    · rintro ⟨⟨j,b⟩,rfl⟩
      rcases hpairs j with h | h <;> cases b
      · left;exact ⟨j,by simp [a₀,h]⟩
      · right;exact ⟨j,by simp [a₀,h]⟩
      · right;exact ⟨j,by simp [a₀,h]⟩
      · left;exact ⟨j,by simp [a₀,h]⟩
    · rintro (⟨j,rfl⟩ | ⟨j,rfl⟩) <;> rcases hpairs j with h | h
      · exact ⟨(j,false),by simp [a₀,h]⟩
      · exact ⟨(j,true),by simp [a₀,h]⟩
      · exact ⟨(j,true),by simp [a₀,h]⟩
      · exact ⟨(j,false),by simp [a₀,h]⟩
  let raised:Fin m × Bool → G:=fun p=>a₀ p^((slots p).val+1)
  have hRaisedInj:Function.Injective raised:=by
    apply hpairInj
    · intro p
      have hlt:=(slots p).isLt
      dsimp [raised]
      rw [zpowers_pow_eq_of_coprime _ _
        (power_order_coprime_of_no_small hsmall _ (by omega) (by omega)),hcyclic]
    · intro j
      have hj:=j.isLt
      have heq:2 * m - 1 - j.val+1=2 * m - j.val:=by omega
      simpa [raised,a₀,slots,heq] using hpowers j
  refine ⟨a₀ ∘ e.symm,hOrdInj.comp e.symm.injective,?_,?_⟩
  · rw [Set.range_comp,e.symm.surjective.range_eq,Set.image_univ]
    exact hrange
  · have heSlot (i:Fin (2 * m)):slots (e.symm i)=i:=e.apply_symm_apply i
    intro i j hij
    apply e.symm.injective
    apply hRaisedInj
    simpa only [raised,heSlot,Function.comp_apply] using hij
open Finset
private theorem ratioSlots_card_le :
    let ratioSlots:=fun p:Fin 4 × Fin 4 =>
      (univ:Finset (Fin 4 × Fin 4)).filter fun q =>
        q.1≠q.2∧(p.1.val+1) * (q.2.val+1)=(q.1.val+1) * (p.2.val+1)
    ∀ p:(Fin 4 × Fin 4),p.1≠p.2 → (ratioSlots p).card ≤ 2:=by
  dsimp only
  decide +kernel
private theorem ratioSlots_double :
    let ratioSlots:=fun p:Fin 4 × Fin 4 =>
      (univ:Finset (Fin 4 × Fin 4)).filter fun q =>
        q.1≠q.2∧(p.1.val+1) * (q.2.val+1)=(q.1.val+1) * (p.2.val+1)
    ∀ p:(Fin 4 × Fin 4),p.1≠p.2 → 2 ≤ (ratioSlots p).card →
    ((0,1):(Fin 4 × Fin 4))∈ratioSlots p∨((1,0):(Fin 4 × Fin 4))∈ratioSlots p:=by
  dsimp only
  decide +kernel
private theorem slot_product_bounds (r s:Fin 4):1 ≤ (r.val+1) * (s.val+1) ∧
    (r.val+1) * (s.val+1) ≤ 16:=by
  constructor
  · exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  · exact Nat.mul_le_mul (by exact Nat.succ_le_iff.mpr r.isLt) (by exact Nat.succ_le_iff.mpr s.isLt)
private theorem eq_slot_ratio_of_collisions {G:Type*} [Group G] {x y:G}
    (hx:15 < orderOf x) {p q:(Fin 4 × Fin 4)}
    (hp:x^(p.1.val+1)=y^(p.2.val+1))
    (hq:x^(q.1.val+1)=y^(q.2.val+1)) :
    (p.1.val+1) * (q.2.val+1)=(q.1.val+1) * (p.2.val+1):=by
  have h:x^((p.1.val+1) * (q.2.val+1))=x^((q.1.val+1) * (p.2.val+1)):=by
    calc
      _=(x^(p.1.val+1))^(q.2.val+1):=pow_mul ..
      _=(y^(p.2.val+1))^(q.2.val+1):=congrArg (·^(q.2.val+1)) hp
      _=(y^(q.2.val+1))^(p.2.val+1):=pow_right_comm ..
      _=(x^(q.1.val+1))^(p.2.val+1):=congrArg (·^(p.2.val+1)) hq.symm
      _=_:=(pow_mul ..).symm
  have hm:=pow_eq_pow_iff_modEq.mp h
  have hL:=slot_product_bounds p.1 q.2
  have hR:=slot_product_bounds q.1 p.2
  rcases lt_trichotomy ((p.1.val+1) * (q.2.val+1)) ((q.1.val+1) * (p.2.val+1)) with hlt | heq | hgt
  · have hle:=Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hm.dvd'
    omega
  · exact heq
  · have hle:=Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hm.symm.dvd'
    omega
private theorem collisionSlots_bound {G:Type*} [Group G] {x y:G} (hx:15 < orderOf x)
    (collisions:Finset (Fin 4 × Fin 4))
    (hmem:∀ p:Fin 4 × Fin 4,p∈collisions ↔
      p.1≠p.2∧x^(p.1.val+1)=y^(p.2.val+1)) :
    collisions.card ≤ 2 ∧
    (2 ≤ collisions.card → x=y^2∨y=x^2):=by
  let ratioSlots:=fun p:Fin 4 × Fin 4 =>
    (univ:Finset (Fin 4 × Fin 4)).filter fun q =>
      q.1≠q.2∧(p.1.val+1) * (q.2.val+1)=(q.1.val+1) * (p.2.val+1)
  by_cases hc:(collisions).Nonempty
  · obtain ⟨p,hp⟩:=hc
    have hp':=(hmem _).mp hp
    have hsub:collisions⊆ratioSlots p:=by
      intro q hq
      have hq':=(hmem _).mp hq
      exact mem_filter.mpr ⟨mem_univ q,hq'.1,eq_slot_ratio_of_collisions hx hp'.2 hq'.2⟩
    have hratio:=ratioSlots_card_le p hp'.1
    refine ⟨(card_le_card hsub).trans hratio,?_⟩
    intro hdouble
    have heq:=eq_of_subset_of_card_le hsub (hratio.trans hdouble)
    rcases ratioSlots_double p hp'.1 (hdouble.trans (card_le_card hsub)) with h | h
    · change ((0,1):Fin 4 × Fin 4)∈ratioSlots p at h
      rw [← heq] at h
      exact Or.inl (by simpa using ((hmem _).mp h).2)
    · change ((1,0):Fin 4 × Fin 4)∈ratioSlots p at h
      rw [← heq] at h
      exact Or.inr (by simpa using ((hmem _).mp h).2.symm)
  · rw [not_nonempty_iff_eq_empty.mp hc]
    simp
theorem order_eq_exception_or_gt_fifteen {G:Type*} [Group G] [Finite G]
    (hsmall:∀ g:G,orderOf g∉Icc 2 5) {x:G} (hx:x≠1) :
    orderOf x=7∨orderOf x=11∨orderOf x=13∨15 < orderOf x:=by
  let d:=orderOf x
  have hpos:0 < d:=(isOfFinOrder_of_finite x).orderOf_pos
  have hne:d≠1:=fun h=>hx (orderOf_eq_one_iff.mp h)
  have hgt:5 < d:=by
    by_contra! h
    exact hsmall x (mem_Icc.mpr ⟨by omega,h⟩)
  have h₂:d.Coprime 2:=power_order_coprime_of_no_small (n:=4) hsmall x (by decide) (by decide)
  have h₃:d.Coprime 3:=power_order_coprime_of_no_small (n:=4) hsmall x (by decide) (by decide)
  by_cases hl:15 < d
  · exact Or.inr (Or.inr (Or.inr hl))
  have hfinite:∀ u:Fin 16,5 < u.val → u.val.Coprime 2 → u.val.Coprime 3 →
      u.val=7∨u.val=11∨u.val=13:=by decide +kernel
  rcases hfinite ⟨d,by omega⟩ hgt h₂ h₃ with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
private theorem iterate_triangle {X:Type*} (f:X → X) (hf:Function.Injective f)
    {x y z:X} (hxy:x≠y) (hxz:x≠z) (hyz:y≠z)
    (a:f x=y∨f y=x) (b:f y=z∨f z=y) (c:f x=z∨f z=x) :
    f (f (f x))=x:=by
  rcases a with a | a
  · rcases b with b | b
    · rcases c with c | c
      · exact (hyz (a.symm.trans c)).elim
      · rw [a,b,c]
    · exact (hxz (hf (a.trans b.symm))).elim
  · rcases b with b | b
    · exact (hxz (a.symm.trans b)).elim
    · rcases c with c | c
      · rw [c,b,a]
      · exact (hxy (c.symm.trans b)).elim
private theorem square_injective_of_no_small {G:Type*} [CommGroup G] [Finite G]
    (hsmall:∀ g:G,orderOf g∉Icc 2 5):Function.Injective (fun g:G=>g^2):=by
  intro x y h
  change x^(2:ℕ)=y^(2:ℕ) at h
  have hdvd:orderOf (x / y) ∣ 2:=orderOf_dvd_of_pow_eq_one (by rw [div_pow,h,div_self'])
  have hcop:=power_order_coprime_of_no_small (n:=4) hsmall (x / y)
    (i:=2) (by decide) (by decide)
  have hord:=(Nat.gcd_eq_left hdvd).symm.trans hcop.gcd_eq_one
  exact div_eq_one.mp (orderOf_eq_one_iff.mp hord)
private theorem fixedSlots_card :
    let fixedSlots:=fun (p q:Fin 4 × Fin 4) =>
      (univ:Finset (Equiv.Perm (Fin 4))).filter fun σ=>σ p.1=q.1∧σ p.2=q.2
    ∀ p q:Fin 4 × Fin 4,p.1≠p.2 → q.1≠q.2 → (fixedSlots p q).card=2:=by
  dsimp only
  decide +kernel
theorem exists_permutation_four_of_large_order {G:Type*} [CommGroup G] [Finite G]
    (hsmall:∀ x:G,orderOf x∉Icc 2 5)
    (a:Fin 4 → G) (ha:Function.Injective a) (hlarge:∀ i,15 < orderOf (a i)) :
    ∃ σ:Equiv.Perm (Fin 4),Function.Injective (fun i:Fin 4=>a (σ i)^(i.val+1)):=by
  classical
  let slots:=fun p:Fin 4 × Fin 4 =>
    (univ:Finset (Fin 4 × Fin 4)).filter fun q =>
      q.1≠q.2∧a p.1^(q.1.val+1)=a p.2^(q.2.val+1)
  let fixedSlots:=fun (p q:Fin 4 × Fin 4) =>
    (univ:Finset (Equiv.Perm (Fin 4))).filter fun σ=>σ p.1=q.1∧σ p.2=q.2
  let increasingPairs:=(univ:Finset (Fin 4 × Fin 4)).filter fun p=>p.1 < p.2
  have hmem (p q:Fin 4 × Fin 4):q∈slots p ↔
      q.1≠q.2∧a p.1^(q.1.val+1)=a p.2^(q.2.val+1):=by
    rw [show slots p=univ.filter (fun q=>q.1≠q.2 ∧
      a p.1^(q.1.val+1)=a p.2^(q.2.val+1)) from rfl,mem_filter]
    simp only [mem_univ,true_and]
  have hupper (p:Fin 4 × Fin 4):(slots p).card ≤ 2 :=
    (collisionSlots_bound (hlarge p.1) (slots p) (hmem p)).1
  have hpair:∃ p∈increasingPairs,(slots p).card ≤ 1:=by
    by_contra! h
    have hsquare (i j:Fin 4) (hij:i < j):a i^2=a j∨a j^2=a i:=by
      rcases (collisionSlots_bound (hlarge i) (slots (i,j)) (hmem (i,j))).2
        (h (i,j) (mem_filter.mpr ⟨mem_univ _,hij⟩)) with h₁ | h₂
      · exact Or.inr h₁.symm
      · exact Or.inl h₂.symm
    have ht:=iterate_triangle (fun x:G=>x^2) (square_injective_of_no_small hsmall)
      (ha.ne (show (0:Fin 4)≠1 by decide)) (ha.ne (show (0:Fin 4)≠2 by decide))
      (ha.ne (show (1:Fin 4)≠2 by decide)) (hsquare 0 1 (by decide))
      (hsquare 1 2 (by decide)) (hsquare 0 2 (by decide))
    have hp:a 0^(1:ℕ)=a 0^8:=by
      simpa only [pow_one,← pow_mul] using ht.symm
    have hdiv:orderOf (a 0) ∣ (8:ℕ) - 1:=(pow_eq_pow_iff_modEq.mp hp).dvd'
    exact (not_le_of_gt (hlarge 0)) ((Nat.le_of_dvd (by decide) hdiv).trans (by decide))
  obtain ⟨p₀,hp₀,hlow⟩:=hpair
  have hcount:∑ p∈increasingPairs,(slots p).card ≤ 11:=by
    have hrest:∑ p∈increasingPairs.erase p₀,(slots p).card ≤
        (increasingPairs.erase p₀).card * 2:=by
      simpa using (sum_le_sum (fun p (_:p∈increasingPairs.erase p₀)=>hupper p) :
        ∑ p∈increasingPairs.erase p₀,(slots p).card ≤ ∑ _p∈increasingPairs.erase p₀,2)
    have hc:(increasingPairs.erase p₀).card=5:=by
      rw [card_erase_of_mem hp₀,show increasingPairs.card=6 by decide +kernel]
    rw [hc] at hrest
    rw [← sum_erase_add _ _ hp₀]
    omega
  let badPair:=fun p:(Fin 4 × Fin 4)=>(slots p).biUnion (fixedSlots p)
  have hbadPair (p:(Fin 4 × Fin 4)) (hp:p∈increasingPairs):(badPair p).card ≤ 2 * (slots p).card:=by
    have hp':p.1 < p.2:=(mem_filter.mp hp).2
    calc
      _ ≤ ∑ q∈slots p,(fixedSlots p q).card:=card_biUnion_le
      _=∑ _q∈slots p,2:=sum_congr rfl fun q hq =>
        fixedSlots_card p q hp'.ne ((hmem p q).mp hq).1
      _=_:=by simp [Nat.mul_comm]
  let bad:=increasingPairs.biUnion badPair
  have hbad:bad.card ≤ 22:=by
    calc
      _ ≤ ∑ p∈increasingPairs,(badPair p).card:=card_biUnion_le
      _ ≤ ∑ p∈increasingPairs,2 * (slots p).card:=sum_le_sum hbadPair
      _=2 * ∑ p∈increasingPairs,(slots p).card:=by
        simp only [two_mul,sum_add_distrib]
      _ ≤ 22:=by omega
  have hall:(univ:Finset (Equiv.Perm (Fin 4))).card=24:=by
    rw [card_univ,Fintype.card_perm,Fintype.card_fin]
    decide
  have hsome:∃ σ,σ∉bad:=by
    by_contra! hf
    have hs:(univ:Finset (Equiv.Perm (Fin 4)))⊆bad:=fun σ _=>hf σ
    have h:=card_le_card hs
    omega
  obtain ⟨σ,hσ⟩:=hsome
  have hgood (i j:Fin 4) (hij:i < j) :
      a i^((σ i).val+1)≠a j^((σ j).val+1):=by
    intro h
    apply hσ
    apply mem_biUnion.mpr
    refine ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hij⟩,mem_biUnion.mpr ?_⟩
    exact ⟨(σ i,σ j),(hmem (i,j) (σ i,σ j)).mpr ⟨σ.injective.ne hij.ne,h⟩,
      mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩⟩
  refine ⟨σ.symm,?_⟩
  intro i j h
  rcases lt_trichotomy (σ.symm i) (σ.symm j) with hij | hij | hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h)).elim
  · exact σ.symm.injective hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h.symm)).elim
open Finset Subgroup
set_option maxHeartbeats 1600000 in
private theorem four_residue_certificate :
    ∀ d:Fin 14,d.val=7∨d.val=11∨d.val=13 →
    ∀ x y z:Fin d.val,
      let r:Fin 4 → ℕ:=fun i=>if i=0 then 1 else if i=1 then x.val else if i=2 then y.val else z.val
      (∀ i j,r i=r j → i=j) →
      ∃ σ∈(List.finRange 4).flatMap (fun i=>(List.finRange 3).flatMap (fun j =>
        (List.finRange 2).map fun k =>
          (Equiv.swap 0 i).trans ((Equiv.swap 1 j.succ).trans (Equiv.swap 2 k.succ.succ)))),
        ∀ i j:Fin 4,(r (σ i) * (i.val+1)) % d.val=(r (σ j) * (j.val+1)) % d.val → i=j:=by
  decide +kernel
private theorem exists_perm_four_of_certificate {G:Type*} [Group G] [Finite G]
    (a:Fin 4 → G) (ha:Function.Injective a) (hmem:∀ i,a i∈zpowers (a 0))
    {d:ℕ} (hd:orderOf (a 0)=d) (hd1:1 < d)
    (hde:d=7∨d=11∨d=13) :
    ∃ σ:Equiv.Perm (Fin 4),Function.Injective (fun i:Fin 4=>a (σ i)^(i.val+1)):=by
  let e:Fin d ≃ zpowers (a 0):=(finCongr hd.symm).trans (finEquivZPowers (isOfFinOrder_of_finite _))
  let r:Fin 4 → Fin d:=fun i=>e.symm ⟨a i,hmem i⟩
  have hrep (i:Fin 4):a 0^(r i).val=a i :=
    congrArg Subtype.val (e.apply_symm_apply ⟨a i,hmem i⟩)
  have hbase:r 0=(⟨1,hd1⟩:Fin d):=by
    apply e.injective
    apply Subtype.ext
    change a 0^(r 0).val=a 0^(1:ℕ)
    rw [hrep,pow_one]
  let input:Fin 4 → ℕ:=fun i =>
    if i=0 then 1 else if i=1 then (r 1).val else if i=2 then (r 2).val else (r 3).val
  have hin:input=fun i=>(r i).val:=by
    funext i
    fin_cases i
    · exact (congrArg Fin.val hbase).symm
    · rfl
    · rfl
    · rfl
  have hr (i j:Fin 4) (hij:(r i).val=(r j).val):i=j:=by
    apply ha
    rw [← hrep i,← hrep j,hij]
  have hinput (i j:Fin 4) (heq:input i=input j):i=j:=by
    rw [hin] at heq
    exact hr i j heq
  obtain ⟨σ,_,hσ⟩:=four_residue_certificate ⟨d,by omega⟩ hde (r 1) (r 2) (r 3) hinput
  refine ⟨σ,?_⟩
  intro i j h
  apply hσ i j
  change (input (σ i) * (i.val+1)) % d=(input (σ j) * (j.val+1)) % d
  rw [hin]
  change a (σ i)^(i.val+1)=a (σ j)^(j.val+1) at h
  rw [← hrep (σ i),← hrep (σ j),← pow_mul,← pow_mul] at h
  have hmod:=pow_eq_pow_iff_modEq.mp h
  change ((r (σ i)).val * (i.val+1)) % orderOf (a 0) =
    ((r (σ j)).val * (j.val+1)) % orderOf (a 0) at hmod
  rwa [hd] at hmod
theorem exists_permutation_four_single_class {G:Type*} [CommGroup G] [Finite G]
    (hsmall:∀ x:G,orderOf x∉Icc 2 5) (a:Fin 4 → G) (ha:Function.Injective a)
    (hclass:∀ i,zpowers (a i)=zpowers (a 0)) :
    ∃ σ:Equiv.Perm (Fin 4),Function.Injective (fun i:Fin 4=>a (σ i)^(i.val+1)):=by
  have hmem (i:Fin 4):a i∈zpowers (a 0):=(hclass i) ▸ mem_zpowers (a i)
  have hbase:a 0≠1:=by
    intro hx
    have h:=hmem 1
    rw [hx,zpowers_one_eq_bot,mem_bot] at h
    exact ha.ne (show (0:Fin 4)≠1 by decide) (hx.trans h.symm)
  rcases order_eq_exception_or_gt_fifteen hsmall hbase with h | h | h | h
  · exact exists_perm_four_of_certificate a ha hmem h (by decide) (Or.inl rfl)
  · exact exists_perm_four_of_certificate a ha hmem h (by decide) (Or.inr (Or.inl rfl))
  · exact exists_perm_four_of_certificate a ha hmem h (by decide) (Or.inr (Or.inr rfl))
  · apply exists_permutation_four_of_large_order hsmall a ha
    intro i
    have horders:orderOf (a i)=orderOf (a 0):=Nat.dvd_antisymm
      (orderOf_dvd_of_mem_zpowers (hmem i))
      (orderOf_dvd_of_mem_zpowers ((hclass i).symm ▸ mem_zpowers (a 0)))
    exact horders.symm ▸ h
open Finset Subgroup
private theorem two_classes_four {X:Type*} (c:Fin 4 → X)
    (hcompanion:∀ i,∃ j,i≠j∧c i=c j) (hnonconstant:¬ ∀ i,c i=c 0) :
    ∃ σ:Equiv.Perm (Fin 4),c (σ 0)=c (σ 1)∧c (σ 2)=c (σ 3) ∧
      c (σ 0)≠c (σ 2):=by
  obtain ⟨j,hj,hclass⟩:=hcompanion 0
  let σ:=Equiv.swap (1:Fin 4) j
  have hzero:σ 0=0:=Equiv.swap_apply_of_ne_of_ne (by decide) hj
  have hone:σ 1=j:=Equiv.swap_apply_left _ _
  have hfirst:c (σ 0)=c (σ 1):=by simpa only [hzero,hone] using hclass
  have hnot:¬ ∀ i,c (σ i)=c (σ 0):=by
    intro h
    apply hnonconstant
    intro i
    obtain ⟨k,rfl⟩:=σ.surjective i
    simpa only [hzero] using h k
  have hcomp (i:Fin 4):∃ j,i≠j∧c (σ i)=c (σ j):=by
    obtain ⟨k,hik,he⟩:=hcompanion (σ i)
    refine ⟨σ.symm k,?_,by simpa only [Equiv.apply_symm_apply] using he⟩
    intro h
    exact hik (by simpa only [Equiv.apply_symm_apply] using congrArg σ h)
  have hsep:c (σ 2)≠c (σ 0):=by
    intro htwo
    have hthree:c (σ 3)≠c (σ 0):=by
      intro hthree
      apply hnot
      intro i
      fin_cases i
      · rfl
      · exact hfirst.symm
      · exact htwo
      · exact hthree
    obtain ⟨k,hk,he⟩:=hcomp 3
    fin_cases k
    · exact hthree he
    · exact hthree (he.trans hfirst.symm)
    · exact hthree (he.trans htwo)
    · exact hk rfl
  refine ⟨σ,hfirst,?_,hsep.symm⟩
  obtain ⟨k,hk,he⟩:=hcomp 2
  fin_cases k
  · exact (hsep he).elim
  · exact (hsep (he.trans hfirst.symm)).elim
  · exact (hk rfl).elim
  · exact he
theorem sun_four_blocked (G:Type) [CommGroup G] [Finite G]
    (hsmall:∀ g:G,orderOf g∉Icc 2 (4+1)) (A:Finset G) (hA:A.card=4)
    (hblocked:∀ b∈A,∃ a∈A,a≠b∧∃ k:ℕ,1 ≤ k∧k < 4∧b^4=a^k) :
    ∃ a:Fin 4 → G,Function.Injective a∧Set.range a=(A:Set G) ∧
      Function.Injective (fun i:Fin 4=>a i^(i.val+1)):=by
  classical
  let e:A ≃ Fin 4:=Fintype.equivFinOfCardEq (by simpa using hA)
  let a:Fin 4 → G:=fun i=>(e.symm i).val
  have ha:Function.Injective a:=fun _ _ h=>e.symm.injective (Subtype.ext h)
  have harange:Set.range a=(A:Set G):=by
    ext g
    constructor
    · rintro ⟨i,rfl⟩
      exact (e.symm i).property
    · intro hg
      exact ⟨e ⟨g,hg⟩,by simp [a]⟩
  have hcompanion (i:Fin 4):∃ j,i≠j∧zpowers (a i)=zpowers (a j):=by
    obtain ⟨g,hg,hgi,k,hk,hk4,he⟩:=hblocked (a i) (e.symm i).property
    have hg':g∈Set.range a:=harange ▸ hg
    obtain ⟨j,hj⟩:=hg'
    refine ⟨j,?_,?_⟩
    · rintro rfl
      exact hgi hj.symm
    · apply zpowers_eq_of_small_power_collision (n:=4) hsmall
        (i:=4) (j:=k) (by decide) (by decide) (by omega) (by omega)
      rwa [hj]
  by_cases hclass:∀ i,zpowers (a i)=zpowers (a 0)
  · obtain ⟨σ,hσ⟩:=exists_permutation_four_single_class hsmall a ha hclass
    refine ⟨a ∘ σ,ha.comp σ.injective,?_,hσ⟩
    rw [Set.range_comp,σ.surjective.range_eq,Set.image_univ,harange]
  · obtain ⟨σ,hfirst,hsecond,hsep⟩:=two_classes_four (fun i=>zpowers (a i)) hcompanion hclass
    let lo:Fin 2 → Fin 4:=fun j=>⟨2 * j.val,by have:=j.isLt;omega⟩
    let hi:Fin 2 → Fin 4:=fun j=>⟨2 * j.val+1,by have:=j.isLt;omega⟩
    let x:Fin 2 → G:=a ∘ σ ∘ lo
    let y:Fin 2 → G:=a ∘ σ ∘ hi
    have hne (j:Fin 2):x j≠y j:=by
      apply (ha.comp σ.injective).ne
      intro h
      have he:=congrArg Fin.val h
      dsimp [lo,hi] at he
      omega
    have hsame (j:Fin 2):zpowers (x j)=zpowers (y j):=by
      fin_cases j
      · exact hfirst
      · exact hsecond
    have hdistinct (i j:Fin 2) (hij:i≠j):zpowers (x i)≠zpowers (x j):=by
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hsep
      · exact hsep.symm
      · exact (hij rfl).elim
    have hr:Set.range x ∪ Set.range y=Set.range (a ∘ σ):=by
      ext g
      constructor
      · rintro (⟨j,rfl⟩ | ⟨j,rfl⟩)
        · exact ⟨lo j,rfl⟩
        · exact ⟨hi j,rfl⟩
      · rintro ⟨i,rfl⟩
        fin_cases i
        · exact Or.inl ⟨0,rfl⟩
        · exact Or.inr ⟨0,rfl⟩
        · exact Or.inl ⟨1,rfl⟩
        · exact Or.inr ⟨1,rfl⟩
    rw [Set.range_comp a (σ:Fin 4 → Fin 4),σ.surjective.range_eq,Set.image_univ,harange] at hr
    obtain ⟨b,hb,hbr,hpow⟩:=exists_distinct_powers_of_pairs 2 hsmall x y hne hsame hdistinct
    exact ⟨b,hb,hbr.trans hr,hpow⟩
end OMA.SunPowerPermutation
namespace OMA.R_arxiv_1811_10503_R2_H1_R1
def H1:Prop:=∀ (G:Type) [CommGroup G] [Finite G],
  (∀ g:G,orderOf g∉Finset.Icc 2 (5+1)) → ∀ A:Finset G,A.card=5 →
  (∀ b∈A,∃ a∈A,a≠b∧∃ k:ℕ,1 ≤ k∧k < 5∧b^5=a^k) →
  ∃ a:Fin 5 → G,Function.Injective a∧Set.range a=(A:Set G) ∧
    Function.Injective (fun i:Fin 5=>a i^(i.val+1))
def H2:Prop:=∀ (G:Type) [CommGroup G] [Finite G],
  (∀ g:G,orderOf g∉Finset.Icc 2 (6+1)) → ∀ A:Finset G,A.card=6 →
  (∀ b∈A,∃ a∈A,a≠b∧∃ k:ℕ,1 ≤ k∧k < 6∧b^6=a^k) →
  ∃ a:Fin 6 → G,Function.Injective a∧Set.range a=(A:Set G) ∧
    Function.Injective (fun i:Fin 6=>a i^(i.val+1))
def H3:Prop:=∀ (G:Type) [CommGroup G] [Finite G],
  (∀ g:G,orderOf g∉Finset.Icc 2 (7+1)) → ∀ A:Finset G,A.card=7 →
  (∀ b∈A,∃ a∈A,a≠b∧∃ k:ℕ,1 ≤ k∧k < 7∧b^7=a^k) →
  ∃ a:Fin 7 → G,Function.Injective a∧Set.range a=(A:Set G) ∧
    Function.Injective (fun i:Fin 7=>a i^(i.val+1))
theorem main:H1 → H2 → H3 → OMA.R_arxiv_1811_10503_R2.H1:=by
  intro five six seven n hn hn'
  interval_cases n
  · exact OMA.SunPowerPermutation.sun_four_blocked
  · exact five
  · exact six
  · exact seven
end OMA.R_arxiv_1811_10503_R2_H1_R1
end RedScope
namespace ChildH1
namespace OMA.SunFive
open Finset Subgroup OMA.SunPowerPermutation
private def fn5 (p0 p1 p2 p3 p4:Fin 5):Fin 5 → Fin 5
  | ⟨0,_⟩=>p0
  | ⟨1,_⟩=>p1
  | ⟨2,_⟩=>p2
  | ⟨3,_⟩=>p3
  | ⟨4,_⟩=>p4
private def perm5OfPair (f finv:Fin 5 → Fin 5)
    (h1:∀ i,finv (f i)=i) (h2:∀ i,f (finv i)=i):Equiv.Perm (Fin 5) :=
  ⟨f,finv,h1,h2⟩
private def permList5:List (Equiv.Perm (Fin 5)) :=
  [perm5OfPair (fn5 2 0 4 1 3) (fn5 1 3 0 4 2) (by decide) (by decide),
    perm5OfPair (fn5 4 3 1 0 2) (fn5 3 2 4 1 0) (by decide) (by decide),
    perm5OfPair (fn5 2 0 3 1 4) (fn5 1 3 0 2 4) (by decide) (by decide),
    perm5OfPair (fn5 3 0 4 1 2) (fn5 1 3 4 0 2) (by decide) (by decide),
    perm5OfPair (fn5 1 4 0 2 3) (fn5 2 0 3 4 1) (by decide) (by decide),
    perm5OfPair (fn5 1 3 2 0 4) (fn5 3 0 2 1 4) (by decide) (by decide),
    perm5OfPair (fn5 1 0 2 4 3) (fn5 1 0 2 4 3) (by decide) (by decide),
    perm5OfPair (fn5 0 1 2 4 3) (fn5 0 1 2 4 3) (by decide) (by decide),
    perm5OfPair (fn5 0 3 1 2 4) (fn5 0 2 3 1 4) (by decide) (by decide)]
private def fn3 (p0 p1 p2:Fin 3):Fin 3 → Fin 3
  | ⟨0,_⟩=>p0
  | ⟨1,_⟩=>p1
  | ⟨2,_⟩=>p2
private def perm3OfPair (f finv:Fin 3 → Fin 3)
    (h1:∀ i,finv (f i)=i) (h2:∀ i,f (finv i)=i):Equiv.Perm (Fin 3) :=
  ⟨f,finv,h1,h2⟩
private def permList3:List (Equiv.Perm (Fin 3)) :=
  [perm3OfPair (fn3 2 1 0) (fn3 2 1 0) (by decide) (by decide),
    perm3OfPair (fn3 0 1 2) (fn3 0 1 2) (by decide) (by decide),
    perm3OfPair (fn3 0 2 1) (fn3 0 2 1) (by decide) (by decide)]
private theorem order_cases_five {G:Type*} [Group G] [Finite G]
    (hsmall:∀ g:G,orderOf g∉Icc 2 6) {x:G} (hx:x≠1) :
    orderOf x=7∨orderOf x=11∨orderOf x=13∨orderOf x=17 ∨
      orderOf x=19∨orderOf x=23∨24 < orderOf x:=by
  let d:=orderOf x
  have hpos:0 < d:=(isOfFinOrder_of_finite x).orderOf_pos
  have hne:d≠1:=fun h=>hx (orderOf_eq_one_iff.mp h)
  have hgt:6 < d:=by
    by_contra! h
    exact hsmall x (mem_Icc.mpr ⟨by omega,h⟩)
  have h2:d.Coprime 2:=power_order_coprime_of_no_small (n:=5) hsmall x (by decide) (by decide)
  have h3:d.Coprime 3:=power_order_coprime_of_no_small (n:=5) hsmall x (by decide) (by decide)
  have h5:d.Coprime 5:=power_order_coprime_of_no_small (n:=5) hsmall x (by decide) (by decide)
  by_cases hl:24 < d
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hl)))))
  have hfin:∀ u:Fin 25,6 < u.val → u.val.Coprime 2 → u.val.Coprime 3 → u.val.Coprime 5 →
      u.val=7∨u.val=11∨u.val=13∨u.val=17∨u.val=19∨u.val=23:=by
    decide +kernel
  rcases hfin ⟨d,by omega⟩ hgt h2 h3 h5 with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
private theorem partition_five {X:Type*} [DecidableEq X] (c:Fin 5 → X)
    (hcomp:∀ i,∃ j,i≠j∧c i=c j) (hnonconst:¬ ∀ i,c i=c 0) :
    ∃ σ:Equiv.Perm (Fin 5),
      c (σ 0)=c (σ 1)∧c (σ 2)=c (σ 3)∧c (σ 3)=c (σ 4)∧c (σ 0)≠c (σ 2):=by
  let S₀:Finset (Fin 5):=univ.filter fun i=>c i=c 0
  let S₁:Finset (Fin 5):=univ.filter fun i=>c i≠c 0
  have hdisj:Disjoint S₀ S₁:=by
    rw [Finset.disjoint_left]
    intro i hi0 hi1
    exact (mem_filter.mp hi1).2 (mem_filter.mp hi0).2
  have hunion:S₀ ∪ S₁=univ:=by
    ext i;simp only [S₀,S₁,mem_union,mem_filter,mem_univ,true_and,iff_true];exact em _
  have hsum_card:S₀.card+S₁.card=5:=by
    rw [← card_union_of_disjoint hdisj,hunion,card_univ,Fintype.card_fin]
  have hS0_ge2:2 ≤ S₀.card:=by
    obtain ⟨j,hj0,hcj⟩:=hcomp 0
    have hsub:({0,j}:Finset (Fin 5))⊆S₀:=by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨mem_univ _,rfl⟩
      · rw [mem_singleton.mp hx];exact mem_filter.mpr ⟨mem_univ _,hcj.symm⟩
    have h2:({0,j}:Finset (Fin 5)).card=2:=card_pair hj0
    exact h2 ▸ card_le_card hsub
  have hS1_ge2:2 ≤ S₁.card:=by
    have hex:∃ i,c i≠c 0:=by
      by_contra! h;exact hnonconst h
    obtain ⟨i,hi⟩:=hex
    obtain ⟨j,hij,hcij⟩:=hcomp i
    have hsub:({i,j}:Finset (Fin 5))⊆S₁:=by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨mem_univ _,hi⟩
      · rw [mem_singleton.mp hx];exact mem_filter.mpr ⟨mem_univ _,hcij ▸ hi⟩
    have h2:({i,j}:Finset (Fin 5)).card=2:=card_pair hij
    exact h2 ▸ card_le_card hsub
  have hconst_of_card_le_3:∀ T:Finset (Fin 5),T.card ≤ 3 →
      (∀ i∈T,∃ j∈T,i≠j∧c i=c j) → ∀ i∈T,∀ j∈T,c i=c j:=by
    intro T hT hTc i hi j hj
    by_contra hne
    obtain ⟨i',hi',hii',hcii'⟩:=hTc i hi
    obtain ⟨j',hj',hjj',hcjj'⟩:=hTc j hj
    have hij:i≠j:=fun h=>hne (h ▸ rfl)
    have hij':i≠j':=fun h=>hne (h ▸ hcjj'.symm)
    have hi'j:i'≠j:=fun h=>hne (hcii'.trans (h ▸ rfl))
    have hi'j':i'≠j':=fun h=>hne (hcii'.trans ((congrArg c h).trans hcjj'.symm))
    have h4:({i,i',j,j'}:Finset (Fin 5)).card=4:=by
      rw [card_insert_of_notMem,card_insert_of_notMem,card_pair hjj']
      · simp [hi'j,hi'j']
      · simp [hii',hij,hij']
    have hsub:({i,i',j,j'}:Finset (Fin 5))⊆T:=by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have:=card_le_card hsub
    omega
  have hS1_comp:∀ i∈S₁,∃ j∈S₁,i≠j∧c i=c j:=by
    intro i hi
    obtain ⟨j,hij,hcij⟩:=hcomp i
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hcij ▸ (mem_filter.mp hi).2⟩,hij,hcij⟩
  have hS1_const:∀ i∈S₁,∀ j∈S₁,c i=c j :=
    hconst_of_card_le_3 S₁ (by omega) hS1_comp
  have build_perm:∀ (A B:Finset (Fin 5)),Disjoint A B → A.card=2 → B.card=3 →
      (∀ i∈A,∀ j∈A,c i=c j) → (∀ i∈B,∀ j∈B,c i=c j) →
      (∀ i∈A,∀ j∈B,c i≠c j) →
      ∃ σ:Equiv.Perm (Fin 5),
        c (σ 0)=c (σ 1)∧c (σ 2)=c (σ 3)∧c (σ 3)=c (σ 4)∧c (σ 0)≠c (σ 2):=by
    intro A B hAB hA hB hcA hcB hcAB
    let eA:Fin 2 ≃ A:=(Fintype.equivFinOfCardEq (by simpa using hA)).symm
    let eB:Fin 3 ≃ B:=(Fintype.equivFinOfCardEq (by simpa using hB)).symm
    let f:Fin 5 → Fin 5:=fun i =>
      if hi:i.val < 2 then (eA ⟨i.val,hi⟩).val else (eB ⟨i.val - 2,by omega⟩).val
    have hf_inj:Function.Injective f:=by
      intro i j hij
      dsimp [f] at hij
      split_ifs at hij with hi hj hj
      · have hsub:eA ⟨i.val,hi⟩=eA ⟨j.val,hj⟩:=Subtype.ext hij
        have hfin:=eA.injective hsub
        have hv:i.val=j.val:=congrArg (Fin.val:Fin 2 → ℕ) hfin
        exact Fin.ext hv
      · exfalso
        exact (Finset.disjoint_left.mp hAB (eA ⟨i.val,hi⟩).property)
          (hij ▸ (eB ⟨j.val - 2,by omega⟩).property)
      · exfalso
        exact (Finset.disjoint_left.mp hAB (eA ⟨j.val,hj⟩).property)
          (hij.symm ▸ (eB ⟨i.val - 2,by omega⟩).property)
      · have hsub:eB ⟨i.val - 2,by omega⟩=eB ⟨j.val - 2,by omega⟩:=Subtype.ext hij
        have hfin:=eB.injective hsub
        have hval:=congrArg Fin.val hfin
        dsimp at hval
        exact Fin.ext (by omega)
    let σ:Equiv.Perm (Fin 5) :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj,rfl⟩)
    refine ⟨σ,?_,?_,?_,?_⟩
    · exact hcA _ (eA 0).property _ (eA 1).property
    · exact hcB _ (eB 0).property _ (eB 1).property
    · exact hcB _ (eB 1).property _ (eB 2).property
    · exact hcAB _ (eA 0).property _ (eB 0).property
  have hS0_const:∀ i∈S₀,∀ j∈S₀,c i=c j:=fun i hi j hj =>
    (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have hS0_S1_ne:∀ i∈S₀,∀ j∈S₁,c i≠c j:=fun i hi j hj h =>
    (mem_filter.mp hj).2 (h.symm.trans (mem_filter.mp hi).2)
  rcases (show S₀.card=2∨S₀.card=3 by omega) with h2 | h3
  · exact build_perm S₀ S₁ hdisj h2 (by omega) hS0_const hS1_const hS0_S1_ne
  · exact build_perm S₁ S₀ hdisj.symm (by omega) h3 hS1_const hS0_const
      (fun i hi j hj=>(hS0_S1_ne j hj i hi).symm)
private theorem ratioSlots3_unique :
    ∀ p q:Fin 3 × Fin 3,p.1≠p.2 → q.1≠q.2 →
      (p.1.val+2) * (q.2.val+2)=(q.1.val+2) * (p.2.val+2) → p=q:=by
  decide +kernel
private theorem triple_slots234_certificate :
    ∀ d:Fin 12,(d.val=7∨d.val=11) →
    ∀ x y:Fin d.val,1 < x.val → x.val < y.val →
      let r:Fin 3 → ℕ:=fun i=>if i=0 then 1 else if i=1 then x.val else y.val
      ∃ σ∈permList3,
        ∀ i j:Fin 3,(r (σ i) * (i.val+2)) % d.val=(r (σ j) * (j.val+2)) % d.val → i=j:=by
  decide +kernel
private theorem exists_perm_three_slots234 {G:Type*} [CommGroup G] [Finite G]
    (hsmall:∀ g:G,orderOf g∉Icc 2 6) (a:Fin 3 → G) (ha:Function.Injective a)
    (hclass:∀ i,zpowers (a i)=zpowers (a 0)) :
    ∃ σ:Equiv.Perm (Fin 3),Function.Injective (fun i:Fin 3=>a (σ i)^(i.val+2)):=by
  classical
  have hmem (i:Fin 3):a i∈zpowers (a 0):=(hclass i) ▸ mem_zpowers (a i)
  have hbase:a 0≠1:=by
    intro hx
    have h:=hmem 1
    rw [hx,zpowers_one_eq_bot,mem_bot] at h
    exact ha.ne (show (0:Fin 3)≠1 by decide) (hx.trans h.symm)
  have hord_eq (i:Fin 3):orderOf (a i)=orderOf (a 0):=Nat.dvd_antisymm
    (orderOf_dvd_of_mem_zpowers (hmem i))
    (orderOf_dvd_of_mem_zpowers ((hclass i).symm ▸ mem_zpowers (a 0)))
  by_cases hbig:12 < orderOf (a 0)
  · let slots (p:Fin 3 × Fin 3):Finset (Fin 3 × Fin 3) :=
      univ.filter fun q=>q.1≠q.2∧a p.1^(q.1.val+2)=a p.2^(q.2.val+2)
    have hcard_le_one (p:Fin 3 × Fin 3):(slots p).card ≤ 1:=by
      rw [Finset.card_le_one]
      intro q₁ hq₁ q₂ hq₂
      have hq₁':=(mem_filter.mp hq₁).2
      have hq₂':=(mem_filter.mp hq₂).2
      have hpow:a p.1^((q₁.1.val+2) * (q₂.2.val+2)) =
          a p.1^((q₂.1.val+2) * (q₁.2.val+2)):=by
        calc
          _=(a p.1^(q₁.1.val+2))^(q₂.2.val+2):=pow_mul ..
          _=(a p.2^(q₁.2.val+2))^(q₂.2.val+2):=congrArg (·^_) hq₁'.2
          _=(a p.2^(q₂.2.val+2))^(q₁.2.val+2):=pow_right_comm ..
          _=(a p.1^(q₂.1.val+2))^(q₁.2.val+2):=congrArg (·^_) hq₂'.2.symm
          _=_:=(pow_mul ..).symm
      have hm:=pow_eq_pow_iff_modEq.mp hpow
      have hL:4 ≤ (q₁.1.val+2) * (q₂.2.val+2)∧(q₁.1.val+2) * (q₂.2.val+2) ≤ 16:=by
        have:=q₁.1.isLt;have:=q₂.2.isLt;constructor <;> nlinarith
      have hR:4 ≤ (q₂.1.val+2) * (q₁.2.val+2)∧(q₂.1.val+2) * (q₁.2.val+2) ≤ 16:=by
        have:=q₂.1.isLt;have:=q₁.2.isLt;constructor <;> nlinarith
      have hord:12 < orderOf (a p.1):=(hord_eq p.1).symm ▸ hbig
      have hratio:(q₁.1.val+2) * (q₂.2.val+2)=(q₂.1.val+2) * (q₁.2.val+2):=by
        rcases lt_trichotomy ((q₁.1.val+2) * (q₂.2.val+2)) ((q₂.1.val+2) * (q₁.2.val+2)) with
          hlt | heq | hgt
        · have hle:=Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hm.dvd'
          omega
        · exact heq
        · have hle:=Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hm.symm.dvd'
          omega
      exact ratioSlots3_unique q₁ q₂ hq₁'.1 hq₂'.1 hratio
    let incPairs:Finset (Fin 3 × Fin 3):=univ.filter fun p=>p.1 < p.2
    let fixed3 (p q:Fin 3 × Fin 3):Finset (Equiv.Perm (Fin 3)) :=
      univ.filter fun σ=>σ p.1=q.1∧σ p.2=q.2
    have hfix3:∀ p q:Fin 3 × Fin 3,p.1≠p.2 → q.1≠q.2 → (fixed3 p q).card=1:=by
      decide +kernel
    let bad:Finset (Equiv.Perm (Fin 3)) :=
      incPairs.biUnion fun p=>(slots p).biUnion (fixed3 p)
    have hbad_le:bad.card ≤ 3:=by
      calc
        bad.card ≤ ∑ p∈incPairs,((slots p).biUnion (fixed3 p)).card:=card_biUnion_le
        _ ≤ ∑ p∈incPairs,∑ q∈slots p,(fixed3 p q).card :=
            sum_le_sum fun p _=>card_biUnion_le
        _=∑ p∈incPairs,(slots p).card:=by
            refine sum_congr rfl fun p hp=>?_
            have hp':p.1 < p.2:=(mem_filter.mp hp).2
            rw [sum_congr rfl fun q hq=>hfix3 p q hp'.ne (mem_filter.mp hq).2.1,
              sum_const,smul_eq_mul,mul_one]
        _ ≤ ∑ _p∈incPairs,1:=sum_le_sum fun p _=>hcard_le_one p
        _=3:=by simp [incPairs];decide +kernel
    have hall:(univ:Finset (Equiv.Perm (Fin 3))).card=6:=by
      rw [card_univ,Fintype.card_perm,Fintype.card_fin];decide
    have hsome:∃ σ:Equiv.Perm (Fin 3),σ∉bad:=by
      by_contra! hf
      have:=card_le_card (show (univ:Finset (Equiv.Perm (Fin 3)))⊆bad from fun σ _=>hf σ)
      omega
    obtain ⟨σ,hσ⟩:=hsome
    refine ⟨σ.symm,?_⟩
    intro i j h
    have hgood (u v:Fin 3) (huv:u < v):a u^((σ u).val+2)≠a v^((σ v).val+2):=by
      intro hcol
      apply hσ
      refine mem_biUnion.mpr ⟨(u,v),mem_filter.mpr ⟨mem_univ _,huv⟩,mem_biUnion.mpr ?_⟩
      exact ⟨(σ u,σ v),mem_filter.mpr ⟨mem_univ _,σ.injective.ne huv.ne,hcol⟩,
        mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩⟩
    rcases lt_trichotomy (σ.symm i) (σ.symm j) with hij | hij | hij
    · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h)).elim
    · exact σ.symm.injective hij
    · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h.symm)).elim
  · set d:=orderOf (a 0)
    have hde:d=7∨d=11:=by
      rcases order_cases_five hsmall hbase with h | h | h | h | h | h | h <;> omega
    have hd1:1 < d:=by omega
    let e:Fin d ≃ zpowers (a 0) :=
      (finCongr rfl).trans (finEquivZPowers (isOfFinOrder_of_finite (a 0)))
    let r:Fin 3 → Fin d:=fun i=>e.symm ⟨a i,hmem i⟩
    have hrep (i:Fin 3):a 0^(r i).val=a i :=
      congrArg Subtype.val (e.apply_symm_apply ⟨a i,hmem i⟩)
    have hbase_r:(r 0).val=1:=by
      have:r 0=⟨1,hd1⟩:=by
        apply e.injective;apply Subtype.ext
        change a 0^(r 0).val=a 0^(1:ℕ)
        rw [hrep,pow_one]
      exact congrArg Fin.val this
    have hr_inj:Function.Injective (fun i:Fin 3=>(r i).val):=fun i j h=>by
      dsimp only at h
      apply ha;rw [← hrep i,← hrep j,h]
    have hr_pos (i:Fin 3):0 < (r i).val:=by
      by_contra h0
      have hv:(r i).val=0:=by omega
      have ha1:a i=1:=by rw [← hrep i,hv,pow_zero]
      have h0mem:a 0∈zpowers (a i):=(hclass i).symm ▸ mem_zpowers (a 0)
      rw [ha1,zpowers_one_eq_bot,mem_bot] at h0mem
      exact hbase h0mem
    have hne1:(r 1).val≠(r 2).val:=hr_inj.ne (by decide)
    have hgt1 (i:Fin 3) (hi:i≠0):1 < (r i).val:=by
      have hne:(r i).val≠1:=by rw [← hbase_r];exact hr_inj.ne hi
      have:=hr_pos i
      omega
    let τ:Equiv.Perm (Fin 3):=if (r 1).val < (r 2).val then Equiv.refl _ else Equiv.swap 1 2
    have hτ0:τ 0=0:=by dsimp [τ];split_ifs <;> decide
    have hτ_lt:(r (τ 1)).val < (r (τ 2)).val:=by
      dsimp [τ];split_ifs with h
      · exact h
      · simp only [Equiv.swap_apply_left,Equiv.swap_apply_right];omega
    have hτ_gt1:1 < (r (τ 1)).val:=hgt1 (τ 1) (by
      intro h;exact (by decide:(1:Fin 3)≠0) (τ.injective (h.trans hτ0.symm)))
    obtain ⟨σ,_,hσ⟩:=triple_slots234_certificate ⟨d,by omega⟩ hde (r (τ 1)) (r (τ 2))
      hτ_gt1 hτ_lt
    refine ⟨σ.trans τ,?_⟩
    intro i j h
    apply hσ i j
    have hin (k:Fin 3) :
        (if k=0 then 1 else if k=1 then (r (τ 1)).val else (r (τ 2)).val)=(r (τ k)).val:=by
      fin_cases k
      · simp [hτ0,hbase_r]
      · simp
      · simp
    change (if σ i=0 then 1 else if σ i=1 then (r (τ 1)).val else (r (τ 2)).val) *
        (i.val+2) % d =
      (if σ j=0 then 1 else if σ j=1 then (r (τ 1)).val else (r (τ 2)).val) *
        (j.val+2) % d
    rw [hin (σ i),hin (σ j)]
    change a (τ (σ i))^(i.val+2)=a (τ (σ j))^(j.val+2) at h
    rw [← hrep (τ (σ i)),← hrep (τ (σ j)),← pow_mul,← pow_mul] at h
    exact pow_eq_pow_iff_modEq.mp h
private theorem ratioSlots5_card_le :
    let ratioSlots:=fun p:Fin 5 × Fin 5 =>
      (univ:Finset (Fin 5 × Fin 5)).filter fun q =>
        q.1≠q.2∧(p.1.val+1) * (q.2.val+1)=(q.1.val+1) * (p.2.val+1)
    ∀ p:Fin 5 × Fin 5,p.1≠p.2 → (ratioSlots p).card ≤ 2:=by
  dsimp only
  decide +kernel
private theorem ratioSlots5_double :
    let ratioSlots:=fun p:Fin 5 × Fin 5 =>
      (univ:Finset (Fin 5 × Fin 5)).filter fun q =>
        q.1≠q.2∧(p.1.val+1) * (q.2.val+1)=(q.1.val+1) * (p.2.val+1)
    ∀ p:Fin 5 × Fin 5,p.1≠p.2 → 2 ≤ (ratioSlots p).card →
      ((0,1):Fin 5 × Fin 5)∈ratioSlots p∨((1,0):Fin 5 × Fin 5)∈ratioSlots p:=by
  dsimp only
  decide +kernel
private theorem fixedSlots5_card :
    let fixedSlots:=fun (p q:Fin 5 × Fin 5) =>
      (univ:Finset (Equiv.Perm (Fin 5))).filter fun σ=>σ p.1=q.1∧σ p.2=q.2
    ∀ p q:Fin 5 × Fin 5,p.1≠p.2 → q.1≠q.2 → (fixedSlots p q).card=6:=by
  dsimp only
  decide +kernel
private theorem exists_perm_five_of_low_pair {G:Type*} [CommGroup G] [Finite G] [DecidableEq G]
    (a:Fin 5 → G)
    (hupper:∀ p:Fin 5 × Fin 5,p.1 < p.2 →
      ((univ:Finset (Fin 5 × Fin 5)).filter fun q =>
        q.1≠q.2∧a p.1^(q.1.val+1)=a p.2^(q.2.val+1)).card ≤ 2)
    (hlow:∃ p:Fin 5 × Fin 5,p.1 < p.2 ∧
      ((univ:Finset (Fin 5 × Fin 5)).filter fun q =>
        q.1≠q.2∧a p.1^(q.1.val+1)=a p.2^(q.2.val+1)).card ≤ 1) :
    ∃ σ:Equiv.Perm (Fin 5),Function.Injective (fun i:Fin 5=>a (σ i)^(i.val+1)):=by
  classical
  let slots (p:Fin 5 × Fin 5):Finset (Fin 5 × Fin 5) :=
    univ.filter fun q=>q.1≠q.2∧a p.1^(q.1.val+1)=a p.2^(q.2.val+1)
  let fixedSlots (p q:Fin 5 × Fin 5):Finset (Equiv.Perm (Fin 5)) :=
    univ.filter fun σ=>σ p.1=q.1∧σ p.2=q.2
  let incPairs:Finset (Fin 5 × Fin 5):=univ.filter fun p=>p.1 < p.2
  obtain ⟨p₀,hp₀_lt,hp₀_le⟩:=hlow
  have hp₀:p₀∈incPairs:=mem_filter.mpr ⟨mem_univ _,hp₀_lt⟩
  have hcount:∑ p∈incPairs,(slots p).card ≤ 19:=by
    have hrest:∑ p∈incPairs.erase p₀,(slots p).card ≤ (incPairs.erase p₀).card * 2:=by
      simpa using (sum_le_sum fun p hp =>
        hupper p (mem_filter.mp (mem_of_mem_erase hp)).2 :
          ∑ p∈incPairs.erase p₀,(slots p).card ≤ ∑ _p∈incPairs.erase p₀,2)
    have hc:(incPairs.erase p₀).card=9:=by
      rw [card_erase_of_mem hp₀,show incPairs.card=10 by decide +kernel]
    rw [hc] at hrest
    rw [← sum_erase_add _ _ hp₀]
    have hp₀_slots:(slots p₀).card ≤ 1:=hp₀_le
    omega
  let bad:Finset (Equiv.Perm (Fin 5)) :=
    incPairs.biUnion fun p=>(slots p).biUnion (fixedSlots p)
  have hbad:bad.card ≤ 114:=by
    calc
      bad.card ≤ ∑ p∈incPairs,((slots p).biUnion (fixedSlots p)).card:=card_biUnion_le
      _ ≤ ∑ p∈incPairs,∑ q∈slots p,(fixedSlots p q).card :=
          sum_le_sum fun p _=>card_biUnion_le
      _=∑ p∈incPairs,6 * (slots p).card:=by
          refine sum_congr rfl fun p hp=>?_
          have hp':p.1 < p.2:=(mem_filter.mp hp).2
          rw [sum_congr rfl fun q hq=>fixedSlots5_card p q hp'.ne (mem_filter.mp hq).2.1,
            sum_const,smul_eq_mul,mul_comm]
      _=6 * ∑ p∈incPairs,(slots p).card:=(mul_sum ..).symm
      _ ≤ 114:=by omega
  have hall:(univ:Finset (Equiv.Perm (Fin 5))).card=120:=by
    rw [card_univ,Fintype.card_perm,Fintype.card_fin];decide
  have hsome:∃ σ:Equiv.Perm (Fin 5),σ∉bad:=by
    by_contra! hf
    have:=card_le_card (show (univ:Finset (Equiv.Perm (Fin 5)))⊆bad from fun σ _=>hf σ)
    omega
  obtain ⟨σ,hσ⟩:=hsome
  refine ⟨σ.symm,?_⟩
  intro i j h
  have hgood (u v:Fin 5) (huv:u < v):a u^((σ u).val+1)≠a v^((σ v).val+1):=by
    intro hcol
    apply hσ
    refine mem_biUnion.mpr ⟨(u,v),mem_filter.mpr ⟨mem_univ _,huv⟩,mem_biUnion.mpr ?_⟩
    exact ⟨(σ u,σ v),mem_filter.mpr ⟨mem_univ _,σ.injective.ne huv.ne,hcol⟩,
      mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩⟩
  rcases lt_trichotomy (σ.symm i) (σ.symm j) with hij | hij | hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h)).elim
  · exact σ.symm.injective hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h.symm)).elim
private theorem iterate_triangle5 {X:Type*} (f:X → X) (hf:Function.Injective f)
    {x y z:X} (hxy:x≠y) (hxz:x≠z) (hyz:y≠z)
    (a:f x=y∨f y=x) (b:f y=z∨f z=y) (c:f x=z∨f z=x) :
    f (f (f x))=x:=by
  rcases a with a | a
  · rcases b with b | b
    · rcases c with c | c
      · exact (hyz (a.symm.trans c)).elim
      · rw [a,b,c]
    · exact (hxz (hf (a.trans b.symm))).elim
  · rcases b with b | b
    · exact (hxz (a.symm.trans b)).elim
    · rcases c with c | c
      · rw [c,b,a]
      · exact (hxy (c.symm.trans b)).elim
private theorem exists_perm_five_large {G:Type*} [CommGroup G] [Finite G]
    (hsmall:∀ g:G,orderOf g∉Icc 2 6) (a:Fin 5 → G) (ha:Function.Injective a)
    (hlarge:∀ i,24 < orderOf (a i)) :
    ∃ σ:Equiv.Perm (Fin 5),Function.Injective (fun i:Fin 5=>a (σ i)^(i.val+1)):=by
  classical
  let slots (p:Fin 5 × Fin 5):Finset (Fin 5 × Fin 5) :=
    univ.filter fun q=>q.1≠q.2∧a p.1^(q.1.val+1)=a p.2^(q.2.val+1)
  have hbound (p:Fin 5 × Fin 5) :
      (slots p).card ≤ 2∧(2 ≤ (slots p).card → a p.1=a p.2^2∨a p.2=a p.1^2):=by
    let ratioSlots (q₀:Fin 5 × Fin 5):Finset (Fin 5 × Fin 5) :=
      univ.filter fun q =>
        q.1≠q.2∧(q₀.1.val+1) * (q.2.val+1)=(q.1.val+1) * (q₀.2.val+1)
    by_cases hne:(slots p).Nonempty
    · obtain ⟨q₀,hq₀⟩:=hne
      have hq₀':=(mem_filter.mp hq₀).2
      have hsub:slots p⊆ratioSlots q₀:=by
        intro q hq
        have hq':=(mem_filter.mp hq).2
        refine mem_filter.mpr ⟨mem_univ _,hq'.1,?_⟩
        have hpow:a p.1^((q₀.1.val+1) * (q.2.val+1)) =
            a p.1^((q.1.val+1) * (q₀.2.val+1)):=by
          calc
            _=(a p.1^(q₀.1.val+1))^(q.2.val+1):=pow_mul ..
            _=(a p.2^(q₀.2.val+1))^(q.2.val+1):=congrArg (·^_) hq₀'.2
            _=(a p.2^(q.2.val+1))^(q₀.2.val+1):=pow_right_comm ..
            _=(a p.1^(q.1.val+1))^(q₀.2.val+1):=congrArg (·^_) hq'.2.symm
            _=_:=(pow_mul ..).symm
        have hm:=pow_eq_pow_iff_modEq.mp hpow
        have hL:1 ≤ (q₀.1.val+1) * (q.2.val+1)∧(q₀.1.val+1) * (q.2.val+1) ≤ 25:=by
          have:=q₀.1.isLt;have:=q.2.isLt;constructor <;> nlinarith
        have hR:1 ≤ (q.1.val+1) * (q₀.2.val+1)∧(q.1.val+1) * (q₀.2.val+1) ≤ 25:=by
          have:=q.1.isLt;have:=q₀.2.isLt;constructor <;> nlinarith
        have hord:=hlarge p.1
        rcases lt_trichotomy ((q₀.1.val+1) * (q.2.val+1)) ((q.1.val+1) * (q₀.2.val+1)) with
          hlt | heq | hgt
        · have:=Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hm.dvd';omega
        · exact heq
        · have:=Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hm.symm.dvd';omega
      have hrat:=ratioSlots5_card_le q₀ hq₀'.1
      refine ⟨(card_le_card hsub).trans hrat,?_⟩
      intro h2
      have heq:=eq_of_subset_of_card_le hsub (hrat.trans h2)
      rcases ratioSlots5_double q₀ hq₀'.1 (h2.trans (card_le_card hsub)) with h | h
      · change ((0,1):Fin 5 × Fin 5)∈ratioSlots q₀ at h
        rw [← heq] at h
        exact Or.inl (by simpa using (mem_filter.mp h).2.2)
      · change ((1,0):Fin 5 × Fin 5)∈ratioSlots q₀ at h
        rw [← heq] at h
        exact Or.inr (by simpa using (mem_filter.mp h).2.2.symm)
    · rw [not_nonempty_iff_eq_empty.mp hne];simp
  apply exists_perm_five_of_low_pair a (fun p _=>(hbound p).1)
  by_contra! hall2
  have hsq (i j:Fin 5) (hij:i < j):a i^2=a j∨a j^2=a i:=by
    rcases (hbound (i,j)).2 (hall2 (i,j) hij) with h₁ | h₂
    · exact Or.inr h₁.symm
    · exact Or.inl h₂.symm
  have hsq_inj:Function.Injective (fun x:G=>x^2):=by
    intro x y h
    dsimp only at h
    have hdvd:orderOf (x / y) ∣ 2:=orderOf_dvd_of_pow_eq_one (by rw [div_pow,h,div_self'])
    have hcop:=power_order_coprime_of_no_small (n:=5) hsmall (x / y) (i:=2) (by decide) (by decide)
    exact div_eq_one.mp (orderOf_eq_one_iff.mp ((Nat.gcd_eq_left hdvd).symm.trans hcop.gcd_eq_one))
  have ht:=iterate_triangle5 (fun x:G=>x^2) hsq_inj
    (ha.ne (show (0:Fin 5)≠1 by decide)) (ha.ne (show (0:Fin 5)≠2 by decide))
    (ha.ne (show (1:Fin 5)≠2 by decide)) (hsq 0 1 (by decide))
    (hsq 1 2 (by decide)) (hsq 0 2 (by decide))
  have hp:a 0^(1:ℕ)=a 0^8:=by simpa only [pow_one,← pow_mul] using ht.symm
  have hdiv:orderOf (a 0) ∣ 7:=(pow_eq_pow_iff_modEq.mp hp).dvd'
  exact (not_le_of_gt (hlarge 0)) ((Nat.le_of_dvd (by decide) hdiv).trans (by decide))
private def sorted5 (x y z w:ℕ):Fin 5 → ℕ
  | ⟨0,_⟩=>1
  | ⟨1,_⟩=>x
  | ⟨2,_⟩=>y
  | ⟨3,_⟩=>z
  | ⟨4,_⟩=>w
set_option maxHeartbeats 1600000 in
private theorem five_small_certificate :
    ∀ d:Fin 14,(d.val=7∨d.val=11∨d.val=13) →
    ∀ x y z w:Fin d.val,1 < x.val → x.val < y.val → y.val < z.val → z.val < w.val →
      ∃ σ∈permList5,
        ∀ i j:Fin 5,
          (sorted5 x.val y.val z.val w.val (σ i) * (i.val+1)) % d.val =
          (sorted5 x.val y.val z.val w.val (σ j) * (j.val+1)) % d.val → i=j:=by
  decide +kernel
private def colCountMod (d u v:ℕ):ℕ :=
  ((univ:Finset (Fin 5 × Fin 5)).filter fun q =>
    q.1≠q.2∧(u * (q.1.val+1)) % d=(v * (q.2.val+1)) % d).card
set_option maxHeartbeats 800000 in
private theorem mid_order_colCount_le_two :
    ∀ d:Fin 24,(d.val=17∨d.val=19∨d.val=23) →
    ∀ u v:Fin d.val,0 < u.val → 0 < v.val → u≠v → colCountMod d.val u.val v.val ≤ 2:=by
  decide +kernel
private def doubles17:List ℕ:=[2,4,5,7,9,11,13,14]
private def doubles19:List ℕ:=[2,4,5,8,10,12]
private def doubles23:List ℕ:=[2,5,12,14]
private theorem mid_doubles_mem :
    ∀ d:Fin 24,(d.val=17∨d.val=19∨d.val=23) →
    ∀ u:Fin d.val,1 < u.val → 2 ≤ colCountMod d.val 1 u.val →
      u.val∈(if d.val=17 then doubles17 else if d.val=19 then doubles19 else doubles23):=by
  decide +kernel
set_option maxHeartbeats 1600000 in
private theorem mid_clique_certificate :
    ∀ d:ℕ,d∈([17,19,23]:List ℕ) →
    let L:=if d=17 then doubles17 else if d=19 then doubles19 else doubles23
    ∀ x∈L,∀ y∈L,∀ z∈L,∀ w∈L,
      x < y → y < z → z < w →
      (∀ i j:Fin 5,i < j →
        2 ≤ colCountMod d (sorted5 x y z w i) (sorted5 x y z w j)) →
      ∃ σ∈permList5,
        ∀ i j:Fin 5,
          (sorted5 x y z w (σ i) * (i.val+1)) % d =
          (sorted5 x y z w (σ j) * (j.val+1)) % d → i=j:=by
  decide +kernel
private theorem sort_four_residues {d:ℕ} (r:Fin 5 → ℕ)
    (hr0:r 0=1) (hr_gt1:∀ i:Fin 5,i≠0 → 1 < r i) (hr_lt:∀ i:Fin 5,r i < d)
    (hr_inj:Function.Injective r) :
    ∃ (τ:Equiv.Perm (Fin 5)) (x y z w:ℕ),
      1 < x∧x < y∧y < z∧z < w∧w < d ∧
      ∀ i:Fin 5,r (τ i)=sorted5 x y z w i:=by
  classical
  let S:Finset ℕ:=(univ.erase (0:Fin 5)).image r
  have hScard:S.card=4:=by
    rw [card_image_of_injective _ hr_inj,card_erase_of_mem (mem_univ _),card_univ,
      Fintype.card_fin]
  let emb:Fin 4 ↪o ℕ:=S.orderEmbOfFin hScard
  have hemb_mem (k:Fin 4):emb k∈S:=Finset.orderEmbOfFin_mem S hScard k
  have hex_pre (k:Fin 4):∃ i:Fin 5,i≠0∧r i=emb k:=by
    obtain ⟨i,hi,hri⟩:=mem_image.mp (hemb_mem k)
    exact ⟨i,(mem_erase.mp hi).1,hri⟩
  let f:Fin 5 → Fin 5:=fun j =>
    match j with
    | ⟨0,_⟩=>0
    | ⟨1,_⟩=>Classical.choose (hex_pre 0)
    | ⟨2,_⟩=>Classical.choose (hex_pre 1)
    | ⟨3,_⟩=>Classical.choose (hex_pre 2)
    | ⟨4,_⟩=>Classical.choose (hex_pre 3)
  have hf_r:∀ j:Fin 5,r (f j)=sorted5 (emb 0) (emb 1) (emb 2) (emb 3) j:=by
    intro j
    fin_cases j
    · exact hr0
    · exact (Classical.choose_spec (hex_pre 0)).2
    · exact (Classical.choose_spec (hex_pre 1)).2
    · exact (Classical.choose_spec (hex_pre 2)).2
    · exact (Classical.choose_spec (hex_pre 3)).2
  have h1x:1 < emb 0:=by
    have hsp:=Classical.choose_spec (hex_pre 0)
    rw [← hsp.2];exact hr_gt1 _ hsp.1
  have hxy:emb 0 < emb 1:=emb.strictMono (by decide)
  have hyz:emb 1 < emb 2:=emb.strictMono (by decide)
  have hzw:emb 2 < emb 3:=emb.strictMono (by decide)
  have hwd:emb 3 < d:=by
    have hsp:=Classical.choose_spec (hex_pre 3)
    rw [← hsp.2];exact hr_lt _
  have hf_inj:Function.Injective f:=by
    intro i j hij
    have hrij:=congrArg r hij
    rw [hf_r i,hf_r j] at hrij
    fin_cases i <;> fin_cases j <;> simp [sorted5] at hrij ⊢ <;> omega
  let τ:Equiv.Perm (Fin 5) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj,rfl⟩)
  exact ⟨τ,emb 0,emb 1,emb 2,emb 3,h1x,hxy,hyz,hzw,hwd,hf_r⟩
private theorem exists_perm_five_single_class {G:Type*} [CommGroup G] [Finite G]
    (hsmall:∀ g:G,orderOf g∉Icc 2 6) (a:Fin 5 → G) (ha:Function.Injective a)
    (hclass:∀ i,zpowers (a i)=zpowers (a 0)) :
    ∃ σ:Equiv.Perm (Fin 5),Function.Injective (fun i:Fin 5=>a (σ i)^(i.val+1)):=by
  classical
  have hmem (i:Fin 5):a i∈zpowers (a 0):=(hclass i) ▸ mem_zpowers (a i)
  have hbase:a 0≠1:=by
    intro hx
    have h:=hmem 1
    rw [hx,zpowers_one_eq_bot,mem_bot] at h
    exact ha.ne (show (0:Fin 5)≠1 by decide) (hx.trans h.symm)
  have hord_eq (i:Fin 5):orderOf (a i)=orderOf (a 0):=Nat.dvd_antisymm
    (orderOf_dvd_of_mem_zpowers (hmem i))
    (orderOf_dvd_of_mem_zpowers ((hclass i).symm ▸ mem_zpowers (a 0)))
  set d:=orderOf (a 0)
  by_cases hbig:24 < d
  · exact exists_perm_five_large hsmall a ha fun i=>(hord_eq i).symm ▸ hbig
  have hd_cases:(d=7∨d=11∨d=13)∨(d=17∨d=19∨d=23):=by
    rcases order_cases_five hsmall hbase with h | h | h | h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact absurd h hbig
  have hd1:1 < d:=by rcases hd_cases with (h | h | h) | (h | h | h) <;> omega
  let e:Fin d ≃ zpowers (a 0) :=
    (finCongr rfl).trans (finEquivZPowers (isOfFinOrder_of_finite (a 0)))
  let r:Fin 5 → Fin d:=fun i=>e.symm ⟨a i,hmem i⟩
  have hrep (i:Fin 5):a 0^(r i).val=a i :=
    congrArg Subtype.val (e.apply_symm_apply ⟨a i,hmem i⟩)
  have hr0:(r 0).val=1:=by
    have:r 0=⟨1,hd1⟩:=by
      apply e.injective;apply Subtype.ext
      change a 0^(r 0).val=a 0^(1:ℕ)
      rw [hrep,pow_one]
    exact congrArg Fin.val this
  have hr_inj:Function.Injective (fun i:Fin 5=>(r i).val):=fun i j h=>by
    dsimp only at h
    apply ha;rw [← hrep i,← hrep j,h]
  have hr_pos (i:Fin 5):0 < (r i).val:=by
    by_contra h0
    have hv:(r i).val=0:=by omega
    have ha1:a i=1:=by rw [← hrep i,hv,pow_zero]
    have h0mem:a 0∈zpowers (a i):=(hclass i).symm ▸ mem_zpowers (a 0)
    rw [ha1,zpowers_one_eq_bot,mem_bot] at h0mem
    exact hbase h0mem
  have hr_gt1 (i:Fin 5) (hi:i≠0):1 < (r i).val:=by
    have hne:(r i).val≠1:=by rw [← hr0];exact hr_inj.ne hi
    have:=hr_pos i
    omega
  obtain ⟨τ,x,y,z,w,h1x,hxy,hyz,hzw,hwd,hτr⟩ :=
    sort_four_residues (fun i=>(r i).val) hr0 hr_gt1 (fun i=>(r i).isLt) hr_inj
  have lift_cert:(∃ σ∈permList5,
      ∀ i j:Fin 5,
        (sorted5 x y z w (σ i) * (i.val+1)) % d =
        (sorted5 x y z w (σ j) * (j.val+1)) % d → i=j) →
      ∃ σ:Equiv.Perm (Fin 5),Function.Injective (fun i:Fin 5=>a (σ i)^(i.val+1)):=by
    rintro ⟨σ,_,hσ⟩
    refine ⟨σ.trans τ,?_⟩
    intro i j h
    apply hσ i j
    rw [← hτr (σ i),← hτr (σ j)]
    change a (τ (σ i))^(i.val+1)=a (τ (σ j))^(j.val+1) at h
    rw [← hrep (τ (σ i)),← hrep (τ (σ j)),← pow_mul,← pow_mul] at h
    exact pow_eq_pow_iff_modEq.mp h
  rcases hd_cases with hsmall_d | hmid_d
  · apply lift_cert
    have hd_lt:d < 14:=by rcases hsmall_d with h | h | h <;> omega
    have hxd:x < d:=by omega
    have hyd:y < d:=by omega
    have hzd:z < d:=by omega
    exact five_small_certificate ⟨d,hd_lt⟩ hsmall_d
      ⟨x,hxd⟩ ⟨y,hyd⟩ ⟨z,hzd⟩ ⟨w,hwd⟩ h1x hxy hyz hzw
  · have hd_lt24:d < 24:=by rcases hmid_d with h | h | h <;> omega
    let a':Fin 5 → G:=a ∘ τ
    have ha'_col (p:Fin 5 × Fin 5) :
        ((univ:Finset (Fin 5 × Fin 5)).filter fun q =>
          q.1≠q.2∧a' p.1^(q.1.val+1)=a' p.2^(q.2.val+1)).card =
        colCountMod d (sorted5 x y z w p.1) (sorted5 x y z w p.2):=by
      dsimp [colCountMod]
      congr 1
      ext q
      simp only [mem_filter,mem_univ,true_and,a',Function.comp_apply]
      apply and_congr_right
      intro _
      rw [← hrep (τ p.1),← hrep (τ p.2),← pow_mul,← pow_mul,pow_eq_pow_iff_modEq,
        hτr p.1,hτr p.2]
      rfl
    have hupper (p:Fin 5 × Fin 5) (hp:p.1 < p.2) :
        ((univ:Finset (Fin 5 × Fin 5)).filter fun q =>
          q.1≠q.2∧a' p.1^(q.1.val+1)=a' p.2^(q.2.val+1)).card ≤ 2:=by
      rw [ha'_col p]
      have hu_lt:sorted5 x y z w p.1 < d:=by rw [← hτr p.1];exact (r (τ p.1)).isLt
      have hv_lt:sorted5 x y z w p.2 < d:=by rw [← hτr p.2];exact (r (τ p.2)).isLt
      have hu_pos:0 < sorted5 x y z w p.1:=by rw [← hτr p.1];exact hr_pos (τ p.1)
      have hv_pos:0 < sorted5 x y z w p.2:=by rw [← hτr p.2];exact hr_pos (τ p.2)
      have huv:(⟨sorted5 x y z w p.1,hu_lt⟩:Fin d)≠⟨sorted5 x y z w p.2,hv_lt⟩:=by
        intro h
        have hv:=congrArg Fin.val h
        dsimp at hv
        rw [← hτr p.1,← hτr p.2] at hv
        exact hp.ne (τ.injective (hr_inj hv))
      exact mid_order_colCount_le_two ⟨d,hd_lt24⟩ hmid_d
        ⟨sorted5 x y z w p.1,hu_lt⟩ ⟨sorted5 x y z w p.2,hv_lt⟩ hu_pos hv_pos huv
    by_cases hlow:∃ p:Fin 5 × Fin 5,p.1 < p.2 ∧
        ((univ:Finset (Fin 5 × Fin 5)).filter fun q =>
          q.1≠q.2∧a' p.1^(q.1.val+1)=a' p.2^(q.2.val+1)).card ≤ 1
    · obtain ⟨σ,hσ⟩:=exists_perm_five_of_low_pair a' hupper hlow
      exact ⟨σ.trans τ,hσ⟩
    · push Not at hlow
      have hall2:∀ i j:Fin 5,i < j →
          2 ≤ colCountMod d (sorted5 x y z w i) (sorted5 x y z w j):=fun i j hij=>by
        have hgt1:=hlow (i,j) hij
        have heq:=ha'_col (i,j)
        dsimp only at heq hgt1
        omega
      have hxd:x < d:=by omega
      have hyd:y < d:=by omega
      have hzd:z < d:=by omega
      have hx_mem:x∈(if d=17 then doubles17 else if d=19 then doubles19 else doubles23) :=
        mid_doubles_mem ⟨d,hd_lt24⟩ hmid_d ⟨x,hxd⟩ (by dsimp;omega) (hall2 0 1 (by decide))
      have hy_mem:y∈(if d=17 then doubles17 else if d=19 then doubles19 else doubles23) :=
        mid_doubles_mem ⟨d,hd_lt24⟩ hmid_d ⟨y,hyd⟩ (by dsimp;omega) (hall2 0 2 (by decide))
      have hz_mem:z∈(if d=17 then doubles17 else if d=19 then doubles19 else doubles23) :=
        mid_doubles_mem ⟨d,hd_lt24⟩ hmid_d ⟨z,hzd⟩ (by dsimp;omega) (hall2 0 3 (by decide))
      have hw_mem:w∈(if d=17 then doubles17 else if d=19 then doubles19 else doubles23) :=
        mid_doubles_mem ⟨d,hd_lt24⟩ hmid_d ⟨w,hwd⟩ (by dsimp;omega) (hall2 0 4 (by decide))
      have hd_mem:d∈([17,19,23]:List ℕ):=by
        rcases hmid_d with h | h | h <;> simp [h]
      exact lift_cert (mid_clique_certificate d hd_mem x hx_mem y hy_mem z hz_mem w hw_mem
        hxy hyz hzw hall2)
private theorem main_H1:OMA.R_arxiv_1811_10503_R2_H1_R1.H1:=by
  intro G _ _ hsmall A hA hblocked
  classical
  let e:A ≃ Fin 5:=Fintype.equivFinOfCardEq (by simpa using hA)
  let a:Fin 5 → G:=fun i=>(e.symm i).val
  have ha:Function.Injective a:=fun _ _ h=>e.symm.injective (Subtype.ext h)
  have harange:Set.range a=(A:Set G):=by
    ext g
    constructor
    · rintro ⟨i,rfl⟩;exact (e.symm i).property
    · intro hg;exact ⟨e ⟨g,hg⟩,by simp [a]⟩
  have hcompanion (i:Fin 5):∃ j,i≠j∧zpowers (a i)=zpowers (a j):=by
    obtain ⟨g,hg,hgi,k,hk,hk5,he⟩:=hblocked (a i) (e.symm i).property
    have hg':g∈Set.range a:=harange.symm ▸ hg
    obtain ⟨j,hj⟩:=hg'
    refine ⟨j,?_,?_⟩
    · rintro rfl;exact hgi hj.symm
    · apply zpowers_eq_of_small_power_collision (n:=5) hsmall
        (i:=5) (j:=k) (by decide) (by decide) (by omega) (by omega)
      rwa [hj]
  by_cases hclass:∀ i,zpowers (a i)=zpowers (a 0)
  · obtain ⟨σ,hσ⟩:=exists_perm_five_single_class hsmall a ha hclass
    refine ⟨a ∘ σ,ha.comp σ.injective,?_,hσ⟩
    rw [Set.range_comp,σ.surjective.range_eq,Set.image_univ,harange]
  · obtain ⟨σ,hpair,htr1,htr2,hsep⟩ :=
      partition_five (fun i=>zpowers (a i)) hcompanion hclass
    let x:G:=a (σ 0)
    let y:G:=a (σ 1)
    have hxy:x≠y:=(ha.comp σ.injective).ne (by decide)
    have hor:=either_pair_orientation (n:=5) hsmall hxy
      (show (1:ℕ) < 5 by decide) (show 1+5 ≤ 5+1 by decide)
    let p0:G:=if x^(1:ℕ)=y^(5:ℕ) then y else x
    let p4:G:=if x^(1:ℕ)=y^(5:ℕ) then x else y
    have hpair_pow:p0^(1:ℕ)≠p4^(5:ℕ):=by
      by_cases h:x^(1:ℕ)=y^(5:ℕ)
      · simp only [p0,p4,h,↓reduceIte]
        exact hor.resolve_left (not_not.mpr h)
      · simp only [p0,p4,h,↓reduceIte]
        exact h
    have hpair_ne:p0≠p4:=by
      by_cases h:x^(1:ℕ)=y^(5:ℕ)
      · simp only [p0,p4,h,↓reduceIte];exact hxy.symm
      · simp only [p0,p4,h,↓reduceIte];exact hxy
    have hpair_zp0:zpowers p0=zpowers (a (σ 0)):=by
      by_cases h:x^(1:ℕ)=y^(5:ℕ)
      · simp only [p0,h,↓reduceIte];exact hpair.symm
      · simp only [p0,h,↓reduceIte];rfl
    have hpair_zp4:zpowers p4=zpowers (a (σ 0)):=by
      by_cases h:x^(1:ℕ)=y^(5:ℕ)
      · simp only [p4,h,↓reduceIte];rfl
      · simp only [p4,h,↓reduceIte];exact hpair.symm
    let tr:Fin 3 → G:=fun k=>a (σ ⟨k.val+2,by omega⟩)
    have htr_inj:Function.Injective tr:=fun i j hij=>by
      have:=(ha.comp σ.injective) hij
      have hv:=congrArg Fin.val this
      dsimp at hv
      exact Fin.ext (by omega)
    have htr_class (k:Fin 3):zpowers (tr k)=zpowers (tr 0):=by
      fin_cases k
      · rfl
      · exact htr1.symm
      · exact htr2.symm.trans htr1.symm
    obtain ⟨ρ,hρ⟩:=exists_perm_three_slots234 hsmall tr htr_inj htr_class
    let b:Fin 5 → G:=fun i =>
      match i with
      | ⟨0,_⟩=>p0
      | ⟨1,_⟩=>tr (ρ 0)
      | ⟨2,_⟩=>tr (ρ 1)
      | ⟨3,_⟩=>tr (ρ 2)
      | ⟨4,_⟩=>p4
    have hb_zp:∀ i:Fin 5,
        zpowers (b i)=if i=0∨i=4 then zpowers (a (σ 0)) else zpowers (a (σ 2)):=by
      intro i
      fin_cases i
      · simp [b,hpair_zp0]
      · simp [b,htr_class (ρ 0),tr]
      · simp [b,htr_class (ρ 1),tr]
      · simp [b,htr_class (ρ 2),tr]
      · simp [b,hpair_zp4]
    have hb_inj:Function.Injective b:=by
      intro i j hij
      have hzp:=congrArg zpowers hij
      rw [hb_zp i,hb_zp j] at hzp
      fin_cases i <;> fin_cases j <;> simp at hzp ⊢
      all_goals try exact absurd hzp hsep
      all_goals try exact absurd hzp.symm hsep
      · exact absurd hij hpair_ne
      · exact absurd (ρ.injective (htr_inj hij)) (by decide)
      · exact absurd (ρ.injective (htr_inj hij)) (by decide)
      · exact absurd (ρ.injective (htr_inj hij)) (by decide)
      · exact absurd (ρ.injective (htr_inj hij)) (by decide)
      · exact absurd (ρ.injective (htr_inj hij)) (by decide)
      · exact absurd (ρ.injective (htr_inj hij)) (by decide)
      · exact absurd hij.symm hpair_ne
    have hb_range:Set.range b=(A:Set G):=by
      have hrange_eq:Set.range (a ∘ σ)=(A:Set G):=by
        rw [Set.range_comp,σ.surjective.range_eq,Set.image_univ,harange]
      rw [← hrange_eq]
      ext g
      constructor
      · rintro ⟨i,rfl⟩
        fin_cases i
        · by_cases h:x^(1:ℕ)=y^(5:ℕ)
          · exact ⟨1,by simp only [b,p0,h,↓reduceIte];rfl⟩
          · exact ⟨0,by simp only [b,p0,h,↓reduceIte];rfl⟩
        · exact ⟨⟨(ρ 0).val+2,by omega⟩,rfl⟩
        · exact ⟨⟨(ρ 1).val+2,by omega⟩,rfl⟩
        · exact ⟨⟨(ρ 2).val+2,by omega⟩,rfl⟩
        · by_cases h:x^(1:ℕ)=y^(5:ℕ)
          · exact ⟨0,by simp only [b,p4,h,↓reduceIte];rfl⟩
          · exact ⟨1,by simp only [b,p4,h,↓reduceIte];rfl⟩
      · rintro ⟨i,rfl⟩
        fin_cases i
        · by_cases h:x^(1:ℕ)=y^(5:ℕ)
          · exact ⟨4,by simp only [b,p4,h,↓reduceIte];rfl⟩
          · exact ⟨0,by simp only [b,p0,h,↓reduceIte];rfl⟩
        · by_cases h:x^(1:ℕ)=y^(5:ℕ)
          · exact ⟨0,by simp only [b,p0,h,↓reduceIte];rfl⟩
          · exact ⟨4,by simp only [b,p4,h,↓reduceIte];rfl⟩
        · obtain ⟨k,hk⟩:=ρ.surjective 0
          fin_cases k
          · exact ⟨1,congrArg tr hk⟩
          · exact ⟨2,congrArg tr hk⟩
          · exact ⟨3,congrArg tr hk⟩
        · obtain ⟨k,hk⟩:=ρ.surjective 1
          fin_cases k
          · exact ⟨1,congrArg tr hk⟩
          · exact ⟨2,congrArg tr hk⟩
          · exact ⟨3,congrArg tr hk⟩
        · obtain ⟨k,hk⟩:=ρ.surjective 2
          fin_cases k
          · exact ⟨1,congrArg tr hk⟩
          · exact ⟨2,congrArg tr hk⟩
          · exact ⟨3,congrArg tr hk⟩
    have hb_pow_inj:Function.Injective (fun i:Fin 5=>b i^(i.val+1)):=by
      intro i j hij
      have hzp_i:zpowers (b i^(i.val+1))=zpowers (b i) :=
        zpowers_pow_eq_of_coprime _ _
          (power_order_coprime_of_no_small (n:=5) hsmall _ (by omega) (by omega))
      have hzp_j:zpowers (b j^(j.val+1))=zpowers (b j) :=
        zpowers_pow_eq_of_coprime _ _
          (power_order_coprime_of_no_small (n:=5) hsmall _ (by omega) (by omega))
      have hzp:zpowers (b i)=zpowers (b j):=hzp_i.symm.trans ((congrArg zpowers hij).trans hzp_j)
      rw [hb_zp i,hb_zp j] at hzp
      fin_cases i <;> fin_cases j <;> simp at hzp ⊢
      all_goals try exact absurd hzp hsep
      all_goals try exact absurd hzp.symm hsep
      · exact absurd hij hpair_pow
      · exact absurd (hρ (show tr (ρ 0)^(0+2)=tr (ρ 1)^(1+2) from hij)) (by decide)
      · exact absurd (hρ (show tr (ρ 0)^(0+2)=tr (ρ 2)^(2+2) from hij)) (by decide)
      · exact absurd (hρ (show tr (ρ 1)^(1+2)=tr (ρ 0)^(0+2) from hij)) (by decide)
      · exact absurd (hρ (show tr (ρ 1)^(1+2)=tr (ρ 2)^(2+2) from hij)) (by decide)
      · exact absurd (hρ (show tr (ρ 2)^(2+2)=tr (ρ 0)^(0+2) from hij)) (by decide)
      · exact absurd (hρ (show tr (ρ 2)^(2+2)=tr (ρ 1)^(1+2) from hij)) (by decide)
      · exact absurd hij.symm hpair_pow
    exact ⟨b,hb_inj,hb_range,hb_pow_inj⟩
end OMA.SunFive
theorem solution:OMA.R_arxiv_1811_10503_R2_H1_R1.H1 :=
  OMA.SunFive.main_H1
end ChildH1
namespace ChildH2
namespace OMA.SunSix
open Finset Subgroup OMA.SunPowerPermutation
private def fn3 (p0 p1 p2:Fin 3):Fin 3 → Fin 3
  | ⟨0,_⟩=>p0
  | ⟨1,_⟩=>p1
  | ⟨2,_⟩=>p2
private def perm3OfPair (f finv:Fin 3 → Fin 3)
    (h1:∀ i,finv (f i)=i) (h2:∀ i,f (finv i)=i):Equiv.Perm (Fin 3) :=
  ⟨f,finv,h1,h2⟩
private def permList3:List (Equiv.Perm (Fin 3)) :=
  [perm3OfPair (fn3 0 1 2) (fn3 0 1 2) (by decide) (by decide),
    perm3OfPair (fn3 1 0 2) (fn3 1 0 2) (by decide) (by decide),
    perm3OfPair (fn3 0 2 1) (fn3 0 2 1) (by decide) (by decide),
    perm3OfPair (fn3 1 2 0) (fn3 2 0 1) (by decide) (by decide)]
private def fn6 (p0 p1 p2 p3 p4 p5:Fin 6):Fin 6 → Fin 6
  | ⟨0,_⟩=>p0
  | ⟨1,_⟩=>p1
  | ⟨2,_⟩=>p2
  | ⟨3,_⟩=>p3
  | ⟨4,_⟩=>p4
  | ⟨5,_⟩=>p5
private def perm6OfPair (f finv:Fin 6 → Fin 6)
    (h1:∀ i,finv (f i)=i) (h2:∀ i,f (finv i)=i):Equiv.Perm (Fin 6) :=
  ⟨f,finv,h1,h2⟩
private def permList6:List (Equiv.Perm (Fin 6)) :=
  [perm6OfPair (fn6 3 5 4 0 2 1) (fn6 3 5 4 0 2 1) (by decide) (by decide),
    perm6OfPair (fn6 5 4 2 1 3 0) (fn6 5 3 2 4 1 0) (by decide) (by decide),
    perm6OfPair (fn6 5 4 1 2 0 3) (fn6 4 2 3 5 1 0) (by decide) (by decide),
    perm6OfPair (fn6 5 1 3 4 0 2) (fn6 4 1 5 2 3 0) (by decide) (by decide),
    perm6OfPair (fn6 3 0 1 4 2 5) (fn6 1 2 4 0 3 5) (by decide) (by decide),
    perm6OfPair (fn6 4 1 0 2 3 5) (fn6 2 1 3 4 0 5) (by decide) (by decide),
    perm6OfPair (fn6 4 2 0 3 1 5) (fn6 2 4 1 3 0 5) (by decide) (by decide),
    perm6OfPair (fn6 1 4 3 0 5 2) (fn6 3 0 5 2 1 4) (by decide) (by decide),
    perm6OfPair (fn6 4 3 1 5 0 2) (fn6 4 2 5 1 0 3) (by decide) (by decide),
    perm6OfPair (fn6 0 1 5 3 4 2) (fn6 0 1 5 3 4 2) (by decide) (by decide),
    perm6OfPair (fn6 5 3 4 2 1 0) (fn6 5 4 3 1 2 0) (by decide) (by decide),
    perm6OfPair (fn6 0 5 4 3 1 2) (fn6 0 4 5 3 2 1) (by decide) (by decide)]
private theorem order_coprime_seven {G:Type*} [Group G] [Finite G]
    (hsmall:∀ g:G,orderOf g∉Icc 2 7) (x:G) {u:ℕ} (hu:0 < u) (hu7:u ≤ 7) :
    (orderOf x).Coprime u:=by
  by_contra hn
  obtain ⟨p,hp,hpd,hpu⟩:=Nat.Prime.not_coprime_iff_dvd.mp hn
  have hx0:orderOf x≠0:=(isOfFinOrder_of_finite x).orderOf_pos.ne'
  apply hsmall (x^(orderOf x / p))
  rw [orderOf_pow_orderOf_div hx0 hpd]
  exact mem_Icc.mpr ⟨hp.two_le,(Nat.le_of_dvd hu hpu).trans hu7⟩
private theorem order_cases_six {G:Type*} [Group G] [Finite G]
    (hsmall:∀ g:G,orderOf g∉Icc 2 7) {x:G} (hx:x≠1) :
    orderOf x=11∨orderOf x=13∨orderOf x=17∨orderOf x=19 ∨
      orderOf x=23∨orderOf x=29∨orderOf x=31∨35 < orderOf x:=by
  let d:=orderOf x
  have hpos:0 < d:=(isOfFinOrder_of_finite x).orderOf_pos
  have hne:d≠1:=fun h=>hx (orderOf_eq_one_iff.mp h)
  have hgt:7 < d:=by
    by_contra! h
    exact hsmall x (mem_Icc.mpr ⟨by omega,h⟩)
  have h2:d.Coprime 2:=order_coprime_seven hsmall x (by decide) (by decide)
  have h3:d.Coprime 3:=order_coprime_seven hsmall x (by decide) (by decide)
  have h5:d.Coprime 5:=order_coprime_seven hsmall x (by decide) (by decide)
  have h7:d.Coprime 7:=order_coprime_seven hsmall x (by decide) (by decide)
  by_cases hl:35 < d
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hl))))))
  have hfin:∀ u:Fin 36,7 < u.val → u.val.Coprime 2 → u.val.Coprime 3 →
      u.val.Coprime 5 → u.val.Coprime 7 →
      u.val=11∨u.val=13∨u.val=17∨u.val=19∨u.val=23∨u.val=29∨u.val=31:=by
    decide +kernel
  rcases hfin ⟨d,by omega⟩ hgt h2 h3 h5 h7 with h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
private theorem order_ge_eleven {G:Type*} [Group G] [Finite G]
    (hsmall:∀ g:G,orderOf g∉Icc 2 7) {x:G} (hx:x≠1):11 ≤ orderOf x:=by
  rcases order_cases_six hsmall hx with h | h | h | h | h | h | h | h <;> omega
private theorem partition_six {X:Type*} [DecidableEq X] (c:Fin 6 → X)
    (hcomp:∀ i,∃ j,i≠j∧c i=c j) :
    (∀ i,c i=c 0) ∨
    (∃ σ:Equiv.Perm (Fin 6),
      c (σ 0)=c (σ 1)∧c (σ 2)=c (σ 3)∧c (σ 3)=c (σ 4)∧c (σ 4)=c (σ 5) ∧
      c (σ 0)≠c (σ 2)) ∨
    (∃ σ:Equiv.Perm (Fin 6),
      c (σ 0)=c (σ 1)∧c (σ 1)=c (σ 2)∧c (σ 3)=c (σ 4)∧c (σ 4)=c (σ 5) ∧
      c (σ 0)≠c (σ 3)) ∨
    (∃ σ:Equiv.Perm (Fin 6),
      c (σ 0)=c (σ 1)∧c (σ 2)=c (σ 3)∧c (σ 4)=c (σ 5) ∧
      c (σ 0)≠c (σ 2)∧c (σ 0)≠c (σ 4)∧c (σ 2)≠c (σ 4)):=by
  have hconst_le3:∀ T:Finset (Fin 6),T.card ≤ 3 →
      (∀ i∈T,∃ j∈T,i≠j∧c i=c j) → ∀ i∈T,∀ j∈T,c i=c j:=by
    intro T hT hTc i hi j hj
    by_contra hne
    obtain ⟨i',hi',hii',hcii'⟩:=hTc i hi
    obtain ⟨j',hj',hjj',hcjj'⟩:=hTc j hj
    have hij:i≠j:=fun h=>hne (h ▸ rfl)
    have hij':i≠j':=fun h=>hne (h ▸ hcjj'.symm)
    have hi'j:i'≠j:=fun h=>hne (hcii'.trans (h ▸ rfl))
    have hi'j':i'≠j':=fun h=>hne (hcii'.trans ((congrArg c h).trans hcjj'.symm))
    have h4:({i,i',j,j'}:Finset (Fin 6)).card=4:=by
      rw [card_insert_of_notMem,card_insert_of_notMem,card_pair hjj']
      · simp [hi'j,hi'j']
      · simp [hii',hij,hij']
    have hsub:({i,i',j,j'}:Finset (Fin 6))⊆T:=by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have:=card_le_card hsub
    omega
  have hge2_of_nonempty:∀ (T:Finset (Fin 6)),T.Nonempty →
      (∀ i∈T,∃ j∈T,i≠j∧c i=c j) → 2 ≤ T.card:=by
    intro T ⟨i,hi⟩ hTc
    obtain ⟨j,hj,hij,_⟩:=hTc i hi
    have hsub:({i,j}:Finset (Fin 6))⊆T:=by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hi
      · rwa [mem_singleton.mp hx]
    have h2:({i,j}:Finset (Fin 6)).card=2:=card_pair hij
    exact h2 ▸ card_le_card hsub
  have build2:∀ (k:ℕ) (hk:k ≤ 6) (A B:Finset (Fin 6)),
      Disjoint A B → A.card=k → B.card=6 - k →
      ∃ σ:Equiv.Perm (Fin 6),
        (∀ i:Fin 6,i.val < k → σ i∈A)∧(∀ i:Fin 6,k ≤ i.val → σ i∈B):=by
    intro k hk A B hAB hA hB
    let eA:Fin k ≃ A:=(Fintype.equivFinOfCardEq (by simpa using hA)).symm
    let eB:Fin (6 - k) ≃ B:=(Fintype.equivFinOfCardEq (by simpa using hB)).symm
    let f:Fin 6 → Fin 6:=fun i =>
      if hi:i.val < k then (eA ⟨i.val,hi⟩).val else (eB ⟨i.val - k,by omega⟩).val
    have hf_inj:Function.Injective f:=by
      intro i j hij
      dsimp [f] at hij
      split_ifs at hij with hi hj hj
      · have hval:=congrArg Fin.val (eA.injective (Subtype.ext hij))
        dsimp at hval;exact Fin.ext hval
      · exact (Finset.disjoint_left.mp hAB (eA ⟨i.val,hi⟩).property
          (hij ▸ (eB ⟨j.val - k,by omega⟩).property)).elim
      · exact (Finset.disjoint_left.mp hAB (eA ⟨j.val,hj⟩).property
          (hij.symm ▸ (eB ⟨i.val - k,by omega⟩).property)).elim
      · have hval:=congrArg Fin.val (eB.injective (Subtype.ext hij))
        dsimp at hval;exact Fin.ext (by omega)
    let σ:Equiv.Perm (Fin 6) :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj,rfl⟩)
    refine ⟨σ,fun i hi=>?_,fun i hi=>?_⟩
    · change f i∈A;dsimp [f];rw [dif_pos hi];exact (eA ⟨i.val,hi⟩).property
    · change f i∈B;dsimp [f];rw [dif_neg (by omega)];exact (eB ⟨i.val - k,by omega⟩).property
  by_cases hall:∀ i,c i=c 0
  · exact Or.inl hall
  let S₀:Finset (Fin 6):=univ.filter fun i=>c i=c 0
  let S₁:Finset (Fin 6):=univ.filter fun i=>c i≠c 0
  have hdisj01:Disjoint S₀ S₁:=by
    rw [Finset.disjoint_left]
    intro i hi0 hi1;exact (mem_filter.mp hi1).2 (mem_filter.mp hi0).2
  have hunion01:S₀ ∪ S₁=univ:=by
    ext i;simp only [S₀,S₁,mem_union,mem_filter,mem_univ,true_and,iff_true];exact em _
  have hsum01:S₀.card+S₁.card=6:=by
    rw [← card_union_of_disjoint hdisj01,hunion01,card_univ,Fintype.card_fin]
  have hS0_comp:∀ i∈S₀,∃ j∈S₀,i≠j∧c i=c j:=fun i hi=>by
    obtain ⟨j,hij,hcij⟩:=hcomp i
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hcij.symm.trans (mem_filter.mp hi).2⟩,hij,hcij⟩
  have hS1_comp:∀ i∈S₁,∃ j∈S₁,i≠j∧c i=c j:=fun i hi=>by
    obtain ⟨j,hij,hcij⟩:=hcomp i
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hcij ▸ (mem_filter.mp hi).2⟩,hij,hcij⟩
  have hS0_ge2:2 ≤ S₀.card:=hge2_of_nonempty S₀ ⟨0,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩ hS0_comp
  have hS1_ne:S₁.Nonempty:=by
    have:∃ i,c i≠c 0:=by by_contra! h;exact hall h
    obtain ⟨i,hi⟩:=this
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hS1_ge2:2 ≤ S₁.card:=hge2_of_nonempty S₁ hS1_ne hS1_comp
  have hS0_const:∀ i∈S₀,∀ j∈S₀,c i=c j:=fun i hi j hj =>
    (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have hS01_ne:∀ i∈S₀,∀ j∈S₁,c i≠c j:=fun i hi j hj h =>
    (mem_filter.mp hj).2 (h.symm.trans (mem_filter.mp hi).2)
  rcases (show S₀.card=4∨S₀.card=3∨S₀.card=2 by omega) with h4 | h3 | h2
  · have hS1_const:=hconst_le3 S₁ (by omega) hS1_comp
    obtain ⟨σ,hA,hB⟩:=build2 2 (by omega) S₁ S₀ hdisj01.symm (by omega) (by omega)
    refine Or.inr (Or.inl ⟨σ,?_,?_,?_,?_,?_⟩)
    · exact hS1_const _ (hA 0 (by decide)) _ (hA 1 (by decide))
    · exact hS0_const _ (hB 2 (by decide)) _ (hB 3 (by decide))
    · exact hS0_const _ (hB 3 (by decide)) _ (hB 4 (by decide))
    · exact hS0_const _ (hB 4 (by decide)) _ (hB 5 (by decide))
    · exact (hS01_ne _ (hB 2 (by decide)) _ (hA 0 (by decide))).symm
  · have hS1_const:=hconst_le3 S₁ (by omega) hS1_comp
    obtain ⟨σ,hA,hB⟩:=build2 3 (by omega) S₀ S₁ hdisj01 h3 (by omega)
    refine Or.inr (Or.inr (Or.inl ⟨σ,?_,?_,?_,?_,?_⟩))
    · exact hS0_const _ (hA 0 (by decide)) _ (hA 1 (by decide))
    · exact hS0_const _ (hA 1 (by decide)) _ (hA 2 (by decide))
    · exact hS1_const _ (hB 3 (by decide)) _ (hB 4 (by decide))
    · exact hS1_const _ (hB 4 (by decide)) _ (hB 5 (by decide))
    · exact hS01_ne _ (hA 0 (by decide)) _ (hB 3 (by decide))
  · obtain ⟨u,hu⟩:=hS1_ne
    let T₀:Finset (Fin 6):=S₁.filter fun i=>c i=c u
    let T₁:Finset (Fin 6):=S₁.filter fun i=>c i≠c u
    have hdisjT:Disjoint T₀ T₁:=by
      rw [Finset.disjoint_left]
      intro i hi0 hi1;exact (mem_filter.mp hi1).2 (mem_filter.mp hi0).2
    have hunionT:T₀ ∪ T₁=S₁:=by
      ext i;simp only [T₀,T₁,mem_union,mem_filter]
      constructor
      · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
      · intro h;by_cases hc:c i=c u
        · exact Or.inl ⟨h,hc⟩
        · exact Or.inr ⟨h,hc⟩
    have hsumT:T₀.card+T₁.card=4:=by
      rw [← card_union_of_disjoint hdisjT,hunionT];omega
    have hT0_comp:∀ i∈T₀,∃ j∈T₀,i≠j∧c i=c j:=fun i hi=>by
      obtain ⟨j,hj1,hij,hcij⟩:=hS1_comp i (mem_filter.mp hi).1
      exact ⟨j,mem_filter.mpr ⟨hj1,hcij.symm.trans (mem_filter.mp hi).2⟩,hij,hcij⟩
    have hT1_comp:∀ i∈T₁,∃ j∈T₁,i≠j∧c i=c j:=fun i hi=>by
      obtain ⟨j,hj1,hij,hcij⟩:=hS1_comp i (mem_filter.mp hi).1
      exact ⟨j,mem_filter.mpr ⟨hj1,hcij ▸ (mem_filter.mp hi).2⟩,hij,hcij⟩
    have hT0_ge2:2 ≤ T₀.card:=hge2_of_nonempty T₀ ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩ hT0_comp
    by_cases hT1e:T₁=∅
    · have hS1_const:∀ i∈S₁,∀ j∈S₁,c i=c j:=by
        intro i hi j hj
        have hT0eq:T₀=S₁:=by rw [← hunionT,hT1e,union_empty]
        rw [← hT0eq] at hi hj
        exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      obtain ⟨σ,hA,hB⟩:=build2 2 (by omega) S₀ S₁ hdisj01 h2 (by omega)
      refine Or.inr (Or.inl ⟨σ,?_,?_,?_,?_,?_⟩)
      · exact hS0_const _ (hA 0 (by decide)) _ (hA 1 (by decide))
      · exact hS1_const _ (hB 2 (by decide)) _ (hB 3 (by decide))
      · exact hS1_const _ (hB 3 (by decide)) _ (hB 4 (by decide))
      · exact hS1_const _ (hB 4 (by decide)) _ (hB 5 (by decide))
      · exact hS01_ne _ (hA 0 (by decide)) _ (hB 2 (by decide))
    · have hT1_ge2:2 ≤ T₁.card:=hge2_of_nonempty T₁ (nonempty_iff_ne_empty.mpr hT1e) hT1_comp
      have hT0_c:T₀.card=2:=by omega
      have hT1_c:T₁.card=2:=by omega
      have hT0_const:∀ i∈T₀,∀ j∈T₀,c i=c j:=fun i hi j hj =>
        (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      have hT1_const:=hconst_le3 T₁ (by omega) hT1_comp
      let e0:Fin 2 ≃ S₀:=(Fintype.equivFinOfCardEq (by simpa using h2)).symm
      let e1:Fin 2 ≃ T₀:=(Fintype.equivFinOfCardEq (by simpa using hT0_c)).symm
      let e2:Fin 2 ≃ T₁:=(Fintype.equivFinOfCardEq (by simpa using hT1_c)).symm
      let f:Fin 6 → Fin 6:=fun i =>
        if h0:i.val < 2 then (e0 ⟨i.val,h0⟩).val
        else if h1:i.val < 4 then (e1 ⟨i.val - 2,by omega⟩).val
        else (e2 ⟨i.val - 4,by omega⟩).val
      have hT0_sub:T₀⊆S₁:=filter_subset _ _
      have hT1_sub:T₁⊆S₁:=filter_subset _ _
      have hf_inj:Function.Injective f:=by
        intro i j hij
        dsimp [f] at hij
        split_ifs at hij with hi0 hj0 hj1 hj0 hi1 hj1 hi1 hj1
        · have hv:=congrArg Fin.val (e0.injective (Subtype.ext hij));dsimp at hv;exact Fin.ext hv
        · exact (Finset.disjoint_left.mp hdisj01 (e0 _).property (hT0_sub (hij ▸ (e1 _).property))).elim
        · exact (Finset.disjoint_left.mp hdisj01 (e0 _).property (hT1_sub (hij ▸ (e2 _).property))).elim
        · exact (Finset.disjoint_left.mp hdisj01 (e0 _).property (hT0_sub (hij.symm ▸ (e1 _).property))).elim
        · have hv:=congrArg Fin.val (e1.injective (Subtype.ext hij));dsimp at hv;exact Fin.ext (by omega)
        · exact (Finset.disjoint_left.mp hdisjT (e1 _).property (hij ▸ (e2 _).property)).elim
        · exact (Finset.disjoint_left.mp hdisj01 (e0 _).property (hT1_sub (hij.symm ▸ (e2 _).property))).elim
        · exact (Finset.disjoint_left.mp hdisjT (e1 _).property (hij.symm ▸ (e2 _).property)).elim
        · have hv:=congrArg Fin.val (e2.injective (Subtype.ext hij));dsimp at hv;exact Fin.ext (by omega)
      let σ:Equiv.Perm (Fin 6) :=
        Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj,rfl⟩)
      have h0m:σ 0∈S₀:=by change f 0∈S₀;simp [f]
      have h1m:σ 1∈S₀:=by change f 1∈S₀;simp [f]
      have h2m:σ 2∈T₀:=by change f 2∈T₀;simp [f]
      have h3m:σ 3∈T₀:=by change f 3∈T₀;simp [f]
      have h4m:σ 4∈T₁:=by change f 4∈T₁;simp [f]
      have h5m:σ 5∈T₁:=by change f 5∈T₁;simp [f]
      refine Or.inr (Or.inr (Or.inr ⟨σ,hS0_const _ h0m _ h1m,hT0_const _ h2m _ h3m,
        hT1_const _ h4m _ h5m,hS01_ne _ h0m _ (hT0_sub h2m),hS01_ne _ h0m _ (hT1_sub h4m),
        fun h=>(mem_filter.mp h4m).2 (h.symm.trans (mem_filter.mp h2m).2)⟩))
private theorem ratioSlots_123_unique :
    ∀ p q:Fin 3 × Fin 3,p.1≠p.2 → q.1≠q.2 →
      (p.1.val+1) * (q.2.val+1)=(q.1.val+1) * (p.2.val+1) → p=q:=by
  decide +kernel
private theorem ratioSlots_456_unique :
    ∀ p q:Fin 3 × Fin 3,p.1≠p.2 → q.1≠q.2 →
      (p.1.val+4) * (q.2.val+4)=(q.1.val+4) * (p.2.val+4) → p=q:=by
  decide +kernel
private theorem exists_perm_three_of_le_one {G:Type*} [Group G] [DecidableEq G] (shift:ℕ)
    (a:Fin 3 → G)
    (hle:∀ p:Fin 3 × Fin 3,p.1 < p.2 →
      ((univ:Finset (Fin 3 × Fin 3)).filter fun q =>
        q.1≠q.2∧a p.1^(q.1.val+shift)=a p.2^(q.2.val+shift)).card ≤ 1) :
    ∃ σ:Equiv.Perm (Fin 3),Function.Injective (fun i:Fin 3=>a (σ i)^(i.val+shift)):=by
  classical
  let slots (p:Fin 3 × Fin 3):Finset (Fin 3 × Fin 3) :=
    univ.filter fun q=>q.1≠q.2∧a p.1^(q.1.val+shift)=a p.2^(q.2.val+shift)
  let incPairs:Finset (Fin 3 × Fin 3):=univ.filter fun p=>p.1 < p.2
  let fixed3 (p q:Fin 3 × Fin 3):Finset (Equiv.Perm (Fin 3)) :=
    univ.filter fun σ=>σ p.1=q.1∧σ p.2=q.2
  have hfix3:∀ p q:Fin 3 × Fin 3,p.1≠p.2 → q.1≠q.2 → (fixed3 p q).card=1:=by
    decide +kernel
  let bad:Finset (Equiv.Perm (Fin 3)) :=
    incPairs.biUnion fun p=>(slots p).biUnion (fixed3 p)
  have hbad_le:bad.card ≤ 3:=by
    calc
      bad.card ≤ ∑ p∈incPairs,((slots p).biUnion (fixed3 p)).card:=card_biUnion_le
      _ ≤ ∑ p∈incPairs,∑ q∈slots p,(fixed3 p q).card :=
          sum_le_sum fun p _=>card_biUnion_le
      _=∑ p∈incPairs,(slots p).card:=by
          refine sum_congr rfl fun p hp=>?_
          have hp':p.1 < p.2:=(mem_filter.mp hp).2
          rw [sum_congr rfl fun q hq=>hfix3 p q hp'.ne (mem_filter.mp hq).2.1,
            sum_const,smul_eq_mul,mul_one]
      _ ≤ ∑ _p∈incPairs,1:=sum_le_sum fun p hp=>hle p (mem_filter.mp hp).2
      _=3:=by simp [incPairs];decide +kernel
  have hall:(univ:Finset (Equiv.Perm (Fin 3))).card=6:=by
    rw [card_univ,Fintype.card_perm,Fintype.card_fin];decide
  have hsome:∃ σ:Equiv.Perm (Fin 3),σ∉bad:=by
    by_contra! hf
    have:=card_le_card (show (univ:Finset (Equiv.Perm (Fin 3)))⊆bad from fun σ _=>hf σ)
    omega
  obtain ⟨σ,hσ⟩:=hsome
  refine ⟨σ.symm,?_⟩
  intro i j h
  have hgood (u v:Fin 3) (huv:u < v) :
      a u^((σ u).val+shift)≠a v^((σ v).val+shift):=by
    intro hcol
    apply hσ
    refine mem_biUnion.mpr ⟨(u,v),mem_filter.mpr ⟨mem_univ _,huv⟩,mem_biUnion.mpr ?_⟩
    exact ⟨(σ u,σ v),mem_filter.mpr ⟨mem_univ _,σ.injective.ne huv.ne,hcol⟩,
      mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩⟩
  rcases lt_trichotomy (σ.symm i) (σ.symm j) with hij | hij | hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h)).elim
  · exact σ.symm.injective hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h.symm)).elim
private theorem exists_perm_three_slots123 {G:Type*} [CommGroup G] [Finite G]
    (hsmall:∀ g:G,orderOf g∉Icc 2 7) (a:Fin 3 → G) (ha:Function.Injective a)
    (hclass:∀ i,zpowers (a i)=zpowers (a 0)) :
    ∃ σ:Equiv.Perm (Fin 3),Function.Injective (fun i:Fin 3=>a (σ i)^(i.val+1)):=by
  classical
  have hmem (i:Fin 3):a i∈zpowers (a 0):=(hclass i) ▸ mem_zpowers (a i)
  have hbase:a 0≠1:=by
    intro hx
    have h:=hmem 1
    rw [hx,zpowers_one_eq_bot,mem_bot] at h
    exact ha.ne (show (0:Fin 3)≠1 by decide) (hx.trans h.symm)
  have hord (i:Fin 3):11 ≤ orderOf (a i):=by
    have heq:orderOf (a i)=orderOf (a 0):=Nat.dvd_antisymm
      (orderOf_dvd_of_mem_zpowers (hmem i))
      (orderOf_dvd_of_mem_zpowers ((hclass i).symm ▸ mem_zpowers (a 0)))
    rw [heq];exact order_ge_eleven hsmall hbase
  apply exists_perm_three_of_le_one 1 a
  intro p _
  rw [Finset.card_le_one]
  intro q₁ hq₁ q₂ hq₂
  have hq₁':=(mem_filter.mp hq₁).2
  have hq₂':=(mem_filter.mp hq₂).2
  have hpow:a p.1^((q₁.1.val+1) * (q₂.2.val+1)) =
      a p.1^((q₂.1.val+1) * (q₁.2.val+1)):=by
    calc
      _=(a p.1^(q₁.1.val+1))^(q₂.2.val+1):=pow_mul ..
      _=(a p.2^(q₁.2.val+1))^(q₂.2.val+1):=congrArg (·^_) hq₁'.2
      _=(a p.2^(q₂.2.val+1))^(q₁.2.val+1):=pow_right_comm ..
      _=(a p.1^(q₂.1.val+1))^(q₁.2.val+1):=congrArg (·^_) hq₂'.2.symm
      _=_:=(pow_mul ..).symm
  have hm:=pow_eq_pow_iff_modEq.mp hpow
  have hL:1 ≤ (q₁.1.val+1) * (q₂.2.val+1)∧(q₁.1.val+1) * (q₂.2.val+1) ≤ 9:=by
    have:=q₁.1.isLt;have:=q₂.2.isLt;constructor <;> nlinarith
  have hR:1 ≤ (q₂.1.val+1) * (q₁.2.val+1)∧(q₂.1.val+1) * (q₁.2.val+1) ≤ 9:=by
    have:=q₂.1.isLt;have:=q₁.2.isLt;constructor <;> nlinarith
  have ho:=hord p.1
  have hrat:(q₁.1.val+1) * (q₂.2.val+1)=(q₂.1.val+1) * (q₁.2.val+1):=by
    rcases lt_trichotomy ((q₁.1.val+1) * (q₂.2.val+1)) ((q₂.1.val+1) * (q₁.2.val+1)) with
      hlt | heq | hgt
    · have:=Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hm.dvd';omega
    · exact heq
    · have:=Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hm.symm.dvd';omega
  exact ratioSlots_123_unique q₁ q₂ hq₁'.1 hq₂'.1 hrat
private theorem triple_slots456_certificate :
    ∀ d:Fin 20,(d.val=11∨d.val=13∨d.val=17∨d.val=19) →
    ∀ x y:Fin d.val,1 < x.val → x.val < y.val →
      let r:Fin 3 → ℕ:=fun i=>if i=0 then 1 else if i=1 then x.val else y.val
      ∃ σ∈permList3,
        ∀ i j:Fin 3,(r (σ i) * (i.val+4)) % d.val=(r (σ j) * (j.val+4)) % d.val → i=j:=by
  decide +kernel
private theorem exists_perm_three_slots456 {G:Type*} [CommGroup G] [Finite G]
    (hsmall:∀ g:G,orderOf g∉Icc 2 7) (a:Fin 3 → G) (ha:Function.Injective a)
    (hclass:∀ i,zpowers (a i)=zpowers (a 0)) :
    ∃ σ:Equiv.Perm (Fin 3),Function.Injective (fun i:Fin 3=>a (σ i)^(i.val+4)):=by
  classical
  have hmem (i:Fin 3):a i∈zpowers (a 0):=(hclass i) ▸ mem_zpowers (a i)
  have hbase:a 0≠1:=by
    intro hx
    have h:=hmem 1
    rw [hx,zpowers_one_eq_bot,mem_bot] at h
    exact ha.ne (show (0:Fin 3)≠1 by decide) (hx.trans h.symm)
  have hord_eq (i:Fin 3):orderOf (a i)=orderOf (a 0):=Nat.dvd_antisymm
    (orderOf_dvd_of_mem_zpowers (hmem i))
    (orderOf_dvd_of_mem_zpowers ((hclass i).symm ▸ mem_zpowers (a 0)))
  by_cases hbig:20 < orderOf (a 0)
  · apply exists_perm_three_of_le_one 4 a
    intro p _
    rw [Finset.card_le_one]
    intro q₁ hq₁ q₂ hq₂
    have hq₁':=(mem_filter.mp hq₁).2
    have hq₂':=(mem_filter.mp hq₂).2
    have hpow:a p.1^((q₁.1.val+4) * (q₂.2.val+4)) =
        a p.1^((q₂.1.val+4) * (q₁.2.val+4)):=by
      calc
        _=(a p.1^(q₁.1.val+4))^(q₂.2.val+4):=pow_mul ..
        _=(a p.2^(q₁.2.val+4))^(q₂.2.val+4):=congrArg (·^_) hq₁'.2
        _=(a p.2^(q₂.2.val+4))^(q₁.2.val+4):=pow_right_comm ..
        _=(a p.1^(q₂.1.val+4))^(q₁.2.val+4):=congrArg (·^_) hq₂'.2.symm
        _=_:=(pow_mul ..).symm
    have hm:=pow_eq_pow_iff_modEq.mp hpow
    have hL:16 ≤ (q₁.1.val+4) * (q₂.2.val+4)∧(q₁.1.val+4) * (q₂.2.val+4) ≤ 36:=by
      have:=q₁.1.isLt;have:=q₂.2.isLt;constructor <;> nlinarith
    have hR:16 ≤ (q₂.1.val+4) * (q₁.2.val+4)∧(q₂.1.val+4) * (q₁.2.val+4) ≤ 36:=by
      have:=q₂.1.isLt;have:=q₁.2.isLt;constructor <;> nlinarith
    have ho:20 < orderOf (a p.1):=(hord_eq p.1).symm ▸ hbig
    have hrat:(q₁.1.val+4) * (q₂.2.val+4)=(q₂.1.val+4) * (q₁.2.val+4):=by
      rcases lt_trichotomy ((q₁.1.val+4) * (q₂.2.val+4)) ((q₂.1.val+4) * (q₁.2.val+4)) with
        hlt | heq | hgt
      · have:=Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hm.dvd';omega
      · exact heq
      · have:=Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hm.symm.dvd';omega
    exact ratioSlots_456_unique q₁ q₂ hq₁'.1 hq₂'.1 hrat
  · set d:=orderOf (a 0)
    have hde:d=11∨d=13∨d=17∨d=19:=by
      rcases order_cases_six hsmall hbase with h | h | h | h | h | h | h | h <;> omega
    have hd1:1 < d:=by omega
    let e:Fin d ≃ zpowers (a 0) :=
      (finCongr rfl).trans (finEquivZPowers (isOfFinOrder_of_finite (a 0)))
    let r:Fin 3 → Fin d:=fun i=>e.symm ⟨a i,hmem i⟩
    have hrep (i:Fin 3):a 0^(r i).val=a i :=
      congrArg Subtype.val (e.apply_symm_apply ⟨a i,hmem i⟩)
    have hbase_r:(r 0).val=1:=by
      have:r 0=⟨1,hd1⟩:=by
        apply e.injective;apply Subtype.ext
        change a 0^(r 0).val=a 0^(1:ℕ);rw [hrep,pow_one]
      exact congrArg Fin.val this
    have hr_inj:Function.Injective (fun i:Fin 3=>(r i).val):=fun i j h=>by
      dsimp only at h;apply ha;rw [← hrep i,← hrep j,h]
    have hr_pos (i:Fin 3):0 < (r i).val:=by
      by_contra h0
      have hv:(r i).val=0:=by omega
      have ha1:a i=1:=by rw [← hrep i,hv,pow_zero]
      have h0m:a 0∈zpowers (a i):=(hclass i).symm ▸ mem_zpowers (a 0)
      rw [ha1,zpowers_one_eq_bot,mem_bot] at h0m
      exact hbase h0m
    have hne12:(r 1).val≠(r 2).val:=hr_inj.ne (by decide)
    have hgt1 (i:Fin 3) (hi:i≠0):1 < (r i).val:=by
      have hne:(r i).val≠1:=by rw [← hbase_r];exact hr_inj.ne hi
      have:=hr_pos i;omega
    let τ:Equiv.Perm (Fin 3):=if (r 1).val < (r 2).val then Equiv.refl _ else Equiv.swap 1 2
    have hτ0:τ 0=0:=by dsimp [τ];split_ifs <;> decide
    have hτ_lt:(r (τ 1)).val < (r (τ 2)).val:=by
      dsimp [τ];split_ifs with h
      · exact h
      · simp only [Equiv.swap_apply_left,Equiv.swap_apply_right];omega
    have hτ_gt1:1 < (r (τ 1)).val:=hgt1 (τ 1) (by
      intro h;exact (by decide:(1:Fin 3)≠0) (τ.injective (h.trans hτ0.symm)))
    obtain ⟨σ,_,hσ⟩:=triple_slots456_certificate ⟨d,by omega⟩ hde (r (τ 1)) (r (τ 2))
      hτ_gt1 hτ_lt
    refine ⟨σ.trans τ,?_⟩
    intro i j h
    apply hσ i j
    have hin (k:Fin 3) :
        (if k=0 then 1 else if k=1 then (r (τ 1)).val else (r (τ 2)).val)=(r (τ k)).val:=by
      fin_cases k
      · simp [hτ0,hbase_r]
      · simp
      · simp
    change (if σ i=0 then 1 else if σ i=1 then (r (τ 1)).val else (r (τ 2)).val) *
        (i.val+4) % d =
      (if σ j=0 then 1 else if σ j=1 then (r (τ 1)).val else (r (τ 2)).val) *
        (j.val+4) % d
    rw [hin (σ i),hin (σ j)]
    change a (τ (σ i))^(i.val+4)=a (τ (σ j))^(j.val+4) at h
    rw [← hrep (τ (σ i)),← hrep (τ (σ j)),← pow_mul,← pow_mul] at h
    exact pow_eq_pow_iff_modEq.mp h
private theorem ratioSlots_2345_unique :
    ∀ p q:Fin 4 × Fin 4,p.1≠p.2 → q.1≠q.2 →
      (p.1.val+2) * (q.2.val+2)=(q.1.val+2) * (p.2.val+2) → p=q:=by
  decide +kernel
private theorem slots2345_small_max_le_two :
    ∀ d:Fin 20,(d.val=11∨d.val=13∨d.val=17∨d.val=19) →
    ∀ a b:Fin d.val,0 < a.val → 0 < b.val → a.val≠b.val →
      ((univ:Finset (Fin 4 × Fin 4)).filter fun q =>
        q.1≠q.2∧(a.val * (q.1.val+2)) % d.val=(b.val * (q.2.val+2)) % d.val).card ≤ 2:=by
  decide +kernel
private def pair2345Double (d a b:ℕ):Bool :=
  2 ≤ ((List.range 4).flatMap fun i=>(List.range 4).filter fun j =>
    i≠j∧(a * (i+2)) % d=(b * (j+2)) % d).length
private theorem slots2345_no_K4 :
    ∀ d:Fin 20,(d.val=11∨d.val=13∨d.val=17∨d.val=19) →
    ∀ x y z:Fin d.val,1 < x.val → x.val < y.val → y.val < z.val →
      ¬ (pair2345Double d.val 1 x.val∧pair2345Double d.val 1 y.val ∧
         pair2345Double d.val 1 z.val∧pair2345Double d.val x.val y.val ∧
         pair2345Double d.val x.val z.val∧pair2345Double d.val y.val z.val):=by
  decide +kernel
private theorem range_filter_length_eq_fin_card (n:ℕ) (P:Fin n → Bool) :
    ((List.range n).filter fun i=>if h:i < n then P ⟨i,h⟩ else false).length =
      ((univ:Finset (Fin n)).filter fun i=>P i=true).card:=by
  have hval:(List.finRange n).map Fin.val=List.range n:=by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2;simp
  have hmap:(List.range n).filter (fun i=>if h:i < n then P ⟨i,h⟩ else false) =
      ((List.finRange n).filter P).map Fin.val:=by
    rw [← hval,List.filter_map]
    congr 1
    apply List.filter_congr
    intro x _
    simp [x.isLt]
  rw [hmap,List.length_map]
  have hnd:((List.finRange n).filter P).Nodup:=(List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext x
  simp
private theorem pair2345Double_iff (d a b:ℕ) :
    pair2345Double d a b=true ↔
      2 ≤ ((univ:Finset (Fin 4 × Fin 4)).filter fun q =>
        q.1≠q.2∧(a * (q.1.val+2)) % d=(b * (q.2.val+2)) % d).card:=by
  have hrow (i:Fin 4) :
      ((List.range 4).filter fun j =>
        decide (i.val≠j∧(a * (i.val+2)) % d=(b * (j+2)) % d)).length =
      ((univ:Finset (Fin 4)).filter fun j =>
        i≠j∧(a * (i.val+2)) % d=(b * (j.val+2)) % d).card:=by
    have h:=range_filter_length_eq_fin_card 4
      (fun j=>decide (i≠j∧(a * (i.val+2)) % d=(b * (j.val+2)) % d))
    have hcongr :
        ((List.range 4).filter fun j =>
          decide (i.val≠j∧(a * (i.val+2)) % d=(b * (j+2)) % d)) =
        ((List.range 4).filter fun j =>
          if hj:j < 4 then decide (i≠⟨j,hj⟩∧(a * (i.val+2)) % d=(b * (j+2)) % d)
          else false):=by
      apply List.filter_congr
      intro j hj
      have hj4:j < 4:=List.mem_range.mp hj
      simp [hj4,Fin.ext_iff]
    rw [hcongr,h]
    simp
  have hcard :
      ((List.range 4).flatMap fun i=>(List.range 4).filter fun j =>
        decide (i≠j∧(a * (i+2)) % d=(b * (j+2)) % d)).length =
      ((univ:Finset (Fin 4 × Fin 4)).filter fun q =>
        q.1≠q.2∧(a * (q.1.val+2)) % d=(b * (q.2.val+2)) % d).card:=by
    rw [Finset.card_filter,Fintype.sum_prod_type]
    have hsum:∑ i:Fin 4,∑ j:Fin 4,
          (if i≠j∧(a * (i.val+2)) % d=(b * (j.val+2)) % d then 1 else 0) =
        ∑ i:Fin 4,((univ:Finset (Fin 4)).filter fun j =>
          i≠j∧(a * (i.val+2)) % d=(b * (j.val+2)) % d).card:=by
      refine Finset.sum_congr rfl fun i _=>?_
      rw [Finset.card_filter]
    rw [hsum,Fin.sum_univ_four,← hrow 0,← hrow 1,← hrow 2,← hrow 3]
    simp [List.range_succ,List.range_zero];omega
  unfold pair2345Double
  rw [decide_eq_true_eq,hcard]
private theorem exists_perm_four_slots2345 {G:Type*} [CommGroup G] [Finite G]
    (hsmall:∀ g:G,orderOf g∉Icc 2 7) (a:Fin 4 → G) (ha:Function.Injective a)
    (hclass:∀ i,zpowers (a i)=zpowers (a 0)) :
    ∃ σ:Equiv.Perm (Fin 4),Function.Injective (fun i:Fin 4=>a (σ i)^(i.val+2)):=by
  classical
  have hmem (i:Fin 4):a i∈zpowers (a 0):=(hclass i) ▸ mem_zpowers (a i)
  have hbase:a 0≠1:=by
    intro hx
    have h:=hmem 1
    rw [hx,zpowers_one_eq_bot,mem_bot] at h
    exact ha.ne (show (0:Fin 4)≠1 by decide) (hx.trans h.symm)
  have hord_eq (i:Fin 4):orderOf (a i)=orderOf (a 0):=Nat.dvd_antisymm
    (orderOf_dvd_of_mem_zpowers (hmem i))
    (orderOf_dvd_of_mem_zpowers ((hclass i).symm ▸ mem_zpowers (a 0)))
  let slots (p:Fin 4 × Fin 4):Finset (Fin 4 × Fin 4) :=
    univ.filter fun q=>q.1≠q.2∧a p.1^(q.1.val+2)=a p.2^(q.2.val+2)
  let incPairs:Finset (Fin 4 × Fin 4):=univ.filter fun p=>p.1 < p.2
  have hsum_le_11:∑ p∈incPairs,(slots p).card ≤ 11:=by
    by_cases hbig:21 < orderOf (a 0)
    · have hle1 (p:Fin 4 × Fin 4):(slots p).card ≤ 1:=by
        rw [Finset.card_le_one]
        intro q₁ hq₁ q₂ hq₂
        have hq₁':=(mem_filter.mp hq₁).2
        have hq₂':=(mem_filter.mp hq₂).2
        have hpow:a p.1^((q₁.1.val+2) * (q₂.2.val+2)) =
            a p.1^((q₂.1.val+2) * (q₁.2.val+2)):=by
          calc
            _=(a p.1^(q₁.1.val+2))^(q₂.2.val+2):=pow_mul ..
            _=(a p.2^(q₁.2.val+2))^(q₂.2.val+2):=congrArg (·^_) hq₁'.2
            _=(a p.2^(q₂.2.val+2))^(q₁.2.val+2):=pow_right_comm ..
            _=(a p.1^(q₂.1.val+2))^(q₁.2.val+2):=congrArg (·^_) hq₂'.2.symm
            _=_:=(pow_mul ..).symm
        have hm:=pow_eq_pow_iff_modEq.mp hpow
        have hL:4 ≤ (q₁.1.val+2) * (q₂.2.val+2)∧(q₁.1.val+2) * (q₂.2.val+2) ≤ 25:=by
          have:=q₁.1.isLt;have:=q₂.2.isLt;constructor <;> nlinarith
        have hR:4 ≤ (q₂.1.val+2) * (q₁.2.val+2)∧(q₂.1.val+2) * (q₁.2.val+2) ≤ 25:=by
          have:=q₂.1.isLt;have:=q₁.2.isLt;constructor <;> nlinarith
        have ho:21 < orderOf (a p.1):=(hord_eq p.1).symm ▸ hbig
        have hrat:(q₁.1.val+2) * (q₂.2.val+2)=(q₂.1.val+2) * (q₁.2.val+2):=by
          rcases lt_trichotomy ((q₁.1.val+2) * (q₂.2.val+2))
              ((q₂.1.val+2) * (q₁.2.val+2)) with hlt | heq | hgt
          · have:=Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hm.dvd';omega
          · exact heq
          · have:=Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hm.symm.dvd';omega
        exact ratioSlots_2345_unique q₁ q₂ hq₁'.1 hq₂'.1 hrat
      calc
        ∑ p∈incPairs,(slots p).card ≤ ∑ _p∈incPairs,1:=sum_le_sum fun p _=>hle1 p
        _=6:=by simp [incPairs];decide +kernel
        _ ≤ 11:=by decide
    · set d:=orderOf (a 0)
      have hde:d=11∨d=13∨d=17∨d=19:=by
        rcases order_cases_six hsmall hbase with h | h | h | h | h | h | h | h <;> omega
      have hd1:1 < d:=by omega
      let e:Fin d ≃ zpowers (a 0) :=
        (finCongr rfl).trans (finEquivZPowers (isOfFinOrder_of_finite (a 0)))
      let r:Fin 4 → Fin d:=fun i=>e.symm ⟨a i,hmem i⟩
      have hrep (i:Fin 4):a 0^(r i).val=a i :=
        congrArg Subtype.val (e.apply_symm_apply ⟨a i,hmem i⟩)
      have hbase_r:(r 0).val=1:=by
        have:r 0=⟨1,hd1⟩:=by
          apply e.injective;apply Subtype.ext
          change a 0^(r 0).val=a 0^(1:ℕ);rw [hrep,pow_one]
        exact congrArg Fin.val this
      have hr_inj:Function.Injective (fun i:Fin 4=>(r i).val):=fun i j h=>by
        dsimp only at h;apply ha;rw [← hrep i,← hrep j,h]
      have hr_pos (i:Fin 4):0 < (r i).val:=by
        by_contra h0
        have hv:(r i).val=0:=by omega
        have ha1:a i=1:=by rw [← hrep i,hv,pow_zero]
        have h0m:a 0∈zpowers (a i):=(hclass i).symm ▸ mem_zpowers (a 0)
        rw [ha1,zpowers_one_eq_bot,mem_bot] at h0m
        exact hbase h0m
      have hslot_eq (i j:Fin 4) :
          slots (i,j)=univ.filter fun q:Fin 4 × Fin 4 =>
            q.1≠q.2∧((r i).val * (q.1.val+2)) % d=((r j).val * (q.2.val+2)) % d:=by
        ext q
        simp only [slots,mem_filter,mem_univ,true_and]
        constructor <;> rintro ⟨hne,heq⟩ <;> refine ⟨hne,?_⟩
        · rw [← hrep i,← hrep j,← pow_mul,← pow_mul] at heq
          exact pow_eq_pow_iff_modEq.mp heq
        · rw [← hrep i,← hrep j,← pow_mul,← pow_mul]
          exact pow_eq_pow_iff_modEq.mpr heq
      have hle2 (p:Fin 4 × Fin 4) (hp:p.1 < p.2):(slots p).card ≤ 2:=by
        rw [hslot_eq p.1 p.2]
        exact slots2345_small_max_le_two ⟨d,by omega⟩ hde (r p.1) (r p.2)
          (hr_pos p.1) (hr_pos p.2) (hr_inj.ne hp.ne)
      have hex_le1:∃ p∈incPairs,(slots p).card ≤ 1:=by
        by_contra! hall2
        have hsymm (i j:Fin 4) (hij:i≠j):2 ≤ (slots (i,j)).card:=by
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact hall2 (i,j) (mem_filter.mpr ⟨mem_univ _,hlt⟩)
          · have h2:=hall2 (j,i) (mem_filter.mpr ⟨mem_univ _,hgt⟩)
            have hcard:(slots (i,j)).card=(slots (j,i)).card:=by
              refine Finset.card_bij (fun q _=>(q.2,q.1)) ?_ ?_ ?_
              · intro q hq
                have hq':=(mem_filter.mp hq).2
                exact mem_filter.mpr ⟨mem_univ _,hq'.1.symm,hq'.2.symm⟩
              · intro q₁ _ q₂ _ h
                exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
              · intro q hq
                have hq':=(mem_filter.mp hq).2
                exact ⟨(q.2,q.1),mem_filter.mpr ⟨mem_univ _,hq'.1.symm,hq'.2.symm⟩,rfl⟩
            omega
        let t1:Equiv.Perm (Fin 4):=if (r 1).val < (r 2).val then 1 else Equiv.swap 1 2
        let r1:Fin 4 → Fin d:=r ∘ t1
        let t2:Equiv.Perm (Fin 4):=if (r1 2).val < (r1 3).val then 1 else Equiv.swap 2 3
        let r2:Fin 4 → Fin d:=r1 ∘ t2
        let t3:Equiv.Perm (Fin 4):=if (r2 1).val < (r2 2).val then 1 else Equiv.swap 1 2
        let τ:Equiv.Perm (Fin 4):=t3.trans (t2.trans t1)
        have hτ0:τ 0=0:=by
          have ht1:t1 0=0:=by dsimp [t1];split_ifs <;> decide
          have ht2:t2 0=0:=by dsimp [t2];split_ifs <;> decide
          have ht3:t3 0=0:=by dsimp [t3];split_ifs <;> decide
          simp [τ,ht3,ht2,ht1]
        have hr1_lt:(r1 1).val < (r1 2).val:=by
          have hne:(r 1).val≠(r 2).val:=hr_inj.ne (by decide)
          dsimp [r1,t1];split_ifs with h
          · exact h
          · simp only [Equiv.swap_apply_left,Equiv.swap_apply_right];omega
        have hr2_13:(r2 1).val < (r2 3).val:=by
          have hne:(r1 2).val≠(r1 3).val:=(hr_inj.comp t1.injective).ne (by decide)
          dsimp [r2,t2];split_ifs with h
          · simp only [Equiv.Perm.one_apply];omega
          · have h1:(Equiv.swap (2:Fin 4) 3) 1=1:=by decide
            rw [h1,Equiv.swap_apply_right];exact hr1_lt
        have hr2_23:(r2 2).val < (r2 3).val:=by
          have hne:(r1 2).val≠(r1 3).val:=(hr_inj.comp t1.injective).ne (by decide)
          dsimp [r2,t2];split_ifs with h
          · exact h
          · simp only [Equiv.swap_apply_left,Equiv.swap_apply_right];omega
        have hτ12:(r (τ 1)).val < (r (τ 2)).val:=by
          have hne:(r2 1).val≠(r2 2).val :=
            ((hr_inj.comp t1.injective).comp t2.injective).ne (by decide)
          change (r2 (t3 1)).val < (r2 (t3 2)).val
          dsimp [t3];split_ifs with h
          · exact h
          · simp only [Equiv.swap_apply_left,Equiv.swap_apply_right];omega
        have hτ23:(r (τ 2)).val < (r (τ 3)).val:=by
          have h3:t3 3=3:=by dsimp [t3];split_ifs <;> decide
          change (r2 (t3 2)).val < (r2 (t3 3)).val
          rw [h3]
          dsimp [t3];split_ifs with h
          · exact hr2_23
          · rw [Equiv.swap_apply_right];exact hr2_13
        have hτ1_gt1:1 < (r (τ 1)).val:=by
          have hne:(r (τ 1)).val≠1:=by
            rw [← hbase_r];exact hr_inj.ne (fun h=>(by decide:(1:Fin 4)≠0) (τ.injective (h.trans hτ0.symm)))
          have:=hr_pos (τ 1);omega
        have hdbl (i j:Fin 4) (hij:i≠j) :
            pair2345Double d (r (τ i)).val (r (τ j)).val=true:=by
          rw [pair2345Double_iff]
          have:=hsymm (τ i) (τ j) (τ.injective.ne hij)
          rwa [hslot_eq] at this
        have hno:=slots2345_no_K4 ⟨d,by omega⟩ hde (r (τ 1)) (r (τ 2)) (r (τ 3))
          hτ1_gt1 hτ12 hτ23
        apply hno
        have h0val:(r (τ 0)).val=1:=by rw [hτ0,hbase_r]
        refine ⟨?_,?_,?_,hdbl 1 2 (by decide),hdbl 1 3 (by decide),hdbl 2 3 (by decide)⟩
        · simpa [h0val] using hdbl 0 1 (by decide)
        · simpa [h0val] using hdbl 0 2 (by decide)
        · simpa [h0val] using hdbl 0 3 (by decide)
      obtain ⟨p₀,hp₀,hlow⟩:=hex_le1
      have hrest:∑ p∈incPairs.erase p₀,(slots p).card ≤ (incPairs.erase p₀).card * 2:=by
        simpa using (sum_le_sum (fun p hp=>hle2 p (mem_filter.mp (mem_of_mem_erase hp)).2) :
          ∑ p∈incPairs.erase p₀,(slots p).card ≤ ∑ _p∈incPairs.erase p₀,2)
      have hc:(incPairs.erase p₀).card=5:=by
        rw [card_erase_of_mem hp₀,show incPairs.card=6 by decide +kernel]
      rw [hc] at hrest
      rw [← sum_erase_add _ _ hp₀]
      omega
  let fixed4 (p q:Fin 4 × Fin 4):Finset (Equiv.Perm (Fin 4)) :=
    univ.filter fun σ=>σ p.1=q.1∧σ p.2=q.2
  have hfix4:∀ p q:Fin 4 × Fin 4,p.1≠p.2 → q.1≠q.2 → (fixed4 p q).card=2:=by
    decide +kernel
  let bad:Finset (Equiv.Perm (Fin 4)) :=
    incPairs.biUnion fun p=>(slots p).biUnion (fixed4 p)
  have hbad_le:bad.card ≤ 22:=by
    calc
      bad.card ≤ ∑ p∈incPairs,((slots p).biUnion (fixed4 p)).card:=card_biUnion_le
      _ ≤ ∑ p∈incPairs,∑ q∈slots p,(fixed4 p q).card :=
          sum_le_sum fun p _=>card_biUnion_le
      _=∑ p∈incPairs,2 * (slots p).card:=by
          refine sum_congr rfl fun p hp=>?_
          have hp':p.1 < p.2:=(mem_filter.mp hp).2
          rw [sum_congr rfl fun q hq=>hfix4 p q hp'.ne (mem_filter.mp hq).2.1,
            sum_const,smul_eq_mul,mul_comm]
      _=2 * ∑ p∈incPairs,(slots p).card:=by rw [← mul_sum]
      _ ≤ 22:=by omega
  have hall:(univ:Finset (Equiv.Perm (Fin 4))).card=24:=by
    rw [card_univ,Fintype.card_perm,Fintype.card_fin];decide
  have hsome:∃ σ:Equiv.Perm (Fin 4),σ∉bad:=by
    by_contra! hf
    have:=card_le_card (show (univ:Finset (Equiv.Perm (Fin 4)))⊆bad from fun σ _=>hf σ)
    omega
  obtain ⟨σ,hσ⟩:=hsome
  refine ⟨σ.symm,?_⟩
  intro i j h
  have hgood (u v:Fin 4) (huv:u < v):a u^((σ u).val+2)≠a v^((σ v).val+2):=by
    intro hcol
    apply hσ
    refine mem_biUnion.mpr ⟨(u,v),mem_filter.mpr ⟨mem_univ _,huv⟩,mem_biUnion.mpr ?_⟩
    exact ⟨(σ u,σ v),mem_filter.mpr ⟨mem_univ _,σ.injective.ne huv.ne,hcol⟩,
      mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩⟩
  rcases lt_trichotomy (σ.symm i) (σ.symm j) with hij | hij | hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h)).elim
  · exact σ.symm.injective hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h.symm)).elim
private theorem fixedSlots6_card (p q:Fin 6 × Fin 6) (hp:p.1≠p.2) (hq:q.1≠q.2) :
    ((univ:Finset (Equiv.Perm (Fin 6))).filter fun σ=>σ p.1=q.1∧σ p.2=q.2).card=24:=by
  classical
  have mk_pair:∀ (x y:Fin 6),x≠y → ∃ α:Equiv.Perm (Fin 6),α 0=x∧α 1=y:=by
    intro x y hxy
    let α₁:Equiv.Perm (Fin 6):=Equiv.swap 0 x
    have hα₁0:α₁ 0=x:=Equiv.swap_apply_left 0 x
    have hne0:α₁.symm y≠0:=by
      intro h;apply hxy;rw [← hα₁0,← h,Equiv.apply_symm_apply]
    let α:Equiv.Perm (Fin 6):=(Equiv.swap 1 (α₁.symm y)).trans α₁
    refine ⟨α,?_,?_⟩
    · change α₁ (Equiv.swap 1 (α₁.symm y) 0)=x
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) hne0.symm,hα₁0]
    · change α₁ (Equiv.swap 1 (α₁.symm y) 1)=y
      rw [Equiv.swap_apply_left,Equiv.apply_symm_apply]
  obtain ⟨α,hα0,hα1⟩:=mk_pair p.1 p.2 hp
  obtain ⟨β,hβ0,hβ1⟩:=mk_pair q.1 q.2 hq
  have hbij1 :
      ((univ:Finset (Equiv.Perm (Fin 6))).filter fun σ=>σ p.1=q.1∧σ p.2=q.2).card =
      ((univ:Finset (Equiv.Perm (Fin 6))).filter fun σ=>σ 0=0∧σ 1=1).card:=by
    refine Finset.card_bij (fun σ _=>α.trans (σ.trans β.symm)) ?_ ?_ ?_
    · intro σ hσ
      have ⟨h1,h2⟩:=(mem_filter.mp hσ).2
      refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
      · simp [hα0,h1,← hβ0]
      · simp [hα1,h2,← hβ1]
    · intro σ₁ _ σ₂ _ h
      have h':σ₁=α.symm.trans ((α.trans (σ₁.trans β.symm)).trans β):=by ext x;simp
      have h'':σ₂=α.symm.trans ((α.trans (σ₂.trans β.symm)).trans β):=by ext x;simp
      rw [h',h'',h]
    · intro τ hτ
      have ⟨h1,h2⟩:=(mem_filter.mp hτ).2
      refine ⟨α.symm.trans (τ.trans β),mem_filter.mpr ⟨mem_univ _,?_,?_⟩,?_⟩
      · simp [← hα0,h1,hβ0]
      · simp [← hα1,h2,hβ1]
      · ext x;simp
  rw [hbij1]
  let liftFn (τ:Equiv.Perm (Fin 4)) (i:Fin 6):Fin 6 :=
    if h:i.val < 2 then i else ⟨(τ ⟨i.val - 2,by omega⟩).val+2,by omega⟩
  let lift (τ:Equiv.Perm (Fin 4)):Equiv.Perm (Fin 6) :=
    ⟨liftFn τ,liftFn τ.symm,
      fun i=>by
        dsimp [liftFn]
        by_cases h1:i.val < 2
        · simp [h1]
        · have h2:¬ ((τ ⟨i.val - 2,by omega⟩).val+2 < 2):=by omega
          simp only [h1,↓reduceDIte,Fin.val_mk,h2,Nat.add_sub_cancel,Fin.eta,
            Equiv.symm_apply_apply]
          exact Fin.ext (by dsimp;omega),
      fun i=>by
        dsimp [liftFn]
        by_cases h1:i.val < 2
        · simp [h1]
        · have h2:¬ ((τ.symm ⟨i.val - 2,by omega⟩).val+2 < 2):=by omega
          simp only [h1,↓reduceDIte,Fin.val_mk,h2,Nat.add_sub_cancel,Fin.eta,
            Equiv.apply_symm_apply]
          exact Fin.ext (by dsimp;omega)⟩
  have hbij2 :
      ((univ:Finset (Equiv.Perm (Fin 4))).card) =
      ((univ:Finset (Equiv.Perm (Fin 6))).filter fun σ=>σ 0=0∧σ 1=1).card:=by
    refine Finset.card_bij (fun τ _=>lift τ) ?_ ?_ ?_
    · intro τ _
      refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩ <;> simp [lift,liftFn]
    · intro τ₁ _ τ₂ _ h
      ext k
      have hk:=congrArg (fun σ:Equiv.Perm (Fin 6)=>(σ ⟨k.val+2,by omega⟩).val) h
      simp only [lift,liftFn,Equiv.coe_fn_mk,show ¬(k.val+2 < 2) by omega,↓reduceDIte,
        Nat.add_sub_cancel,Fin.eta] at hk
      omega
    · intro σ hσ
      have ⟨h0,h1⟩:=(mem_filter.mp hσ).2
      have hge2 (i:Fin 6) (hi:2 ≤ i.val):2 ≤ (σ i).val:=by
        by_contra hlt
        have:σ i=0∨σ i=1:=by omega
        rcases this with hs | hs
        · have:=σ.injective (hs.trans h0.symm);omega
        · have:=σ.injective (hs.trans h1.symm);omega
      have hge2s (i:Fin 6) (hi:2 ≤ i.val):2 ≤ (σ.symm i).val:=by
        by_contra hlt
        have:σ.symm i=0∨σ.symm i=1:=by omega
        rcases this with hs | hs
        · have:i=0:=by rw [← σ.apply_symm_apply i,hs,h0]
          omega
        · have:i=1:=by rw [← σ.apply_symm_apply i,hs,h1]
          omega
      let τ:Equiv.Perm (Fin 4) :=
        ⟨fun k=>⟨(σ ⟨k.val+2,by omega⟩).val - 2,by omega⟩,
         fun k=>⟨(σ.symm ⟨k.val+2,by omega⟩).val - 2,by omega⟩,
         fun k=>by
           have hg:=hge2 ⟨k.val+2,by omega⟩ (by dsimp;omega)
           ext;dsimp
           have hmk:(⟨(σ ⟨k.val+2,by omega⟩).val - 2+2,by omega⟩:Fin 6) =
               σ ⟨k.val+2,by omega⟩:=Fin.ext (by dsimp;omega)
           rw [hmk,Equiv.symm_apply_apply];dsimp;omega,
         fun k=>by
           have hg:=hge2s ⟨k.val+2,by omega⟩ (by dsimp;omega)
           ext;dsimp
           have hmk:(⟨(σ.symm ⟨k.val+2,by omega⟩).val - 2+2,by omega⟩:Fin 6) =
               σ.symm ⟨k.val+2,by omega⟩:=Fin.ext (by dsimp;omega)
           rw [hmk,Equiv.apply_symm_apply];dsimp;omega⟩
      refine ⟨τ,mem_univ _,?_⟩
      ext i
      change (liftFn τ i).val=(σ i).val
      dsimp [liftFn]
      split_ifs with hi
      · have:i=0∨i=1:=by omega
        rcases this with rfl | rfl
        · exact congrArg Fin.val h0.symm
        · exact congrArg Fin.val h1.symm
      · have hg:=hge2 i (by omega)
        dsimp [τ]
        have hmk:(⟨i.val - 2+2,by omega⟩:Fin 6)=i:=Fin.ext (by dsimp;omega)
        rw [hmk];omega
  rw [← hbij2,card_univ,Fintype.card_perm,Fintype.card_fin]
  decide
private theorem exists_perm_six_of_sum_le_29 {G:Type*} [Group G] [DecidableEq G] (a:Fin 6 → G)
    (hsum:∑ p∈(univ:Finset (Fin 6 × Fin 6)).filter (fun p=>p.1 < p.2),
      ((univ:Finset (Fin 6 × Fin 6)).filter fun q =>
        q.1≠q.2∧a p.1^(q.1.val+1)=a p.2^(q.2.val+1)).card ≤ 29) :
    ∃ σ:Equiv.Perm (Fin 6),Function.Injective (fun i:Fin 6=>a (σ i)^(i.val+1)):=by
  classical
  let slots (p:Fin 6 × Fin 6):Finset (Fin 6 × Fin 6) :=
    univ.filter fun q=>q.1≠q.2∧a p.1^(q.1.val+1)=a p.2^(q.2.val+1)
  let incPairs:Finset (Fin 6 × Fin 6):=univ.filter fun p=>p.1 < p.2
  have hsum':∑ p∈incPairs,(slots p).card ≤ 29:=hsum
  let fixed6 (p q:Fin 6 × Fin 6):Finset (Equiv.Perm (Fin 6)) :=
    univ.filter fun σ=>σ p.1=q.1∧σ p.2=q.2
  let bad:Finset (Equiv.Perm (Fin 6)) :=
    incPairs.biUnion fun p=>(slots p).biUnion (fixed6 p)
  have hbad_le:bad.card ≤ 696:=by
    calc
      bad.card ≤ ∑ p∈incPairs,((slots p).biUnion (fixed6 p)).card:=card_biUnion_le
      _ ≤ ∑ p∈incPairs,∑ q∈slots p,(fixed6 p q).card :=
          sum_le_sum fun p _=>card_biUnion_le
      _=∑ p∈incPairs,24 * (slots p).card:=by
          refine sum_congr rfl fun p hp=>?_
          have hp':p.1 < p.2:=(mem_filter.mp hp).2
          rw [sum_congr rfl fun q hq=>fixedSlots6_card p q hp'.ne (mem_filter.mp hq).2.1,
            sum_const,smul_eq_mul,mul_comm]
      _=24 * ∑ p∈incPairs,(slots p).card:=by rw [← mul_sum]
      _ ≤ 696:=by omega
  have hall:(univ:Finset (Equiv.Perm (Fin 6))).card=720:=by
    rw [card_univ,Fintype.card_perm,Fintype.card_fin];decide
  have hsome:∃ σ:Equiv.Perm (Fin 6),σ∉bad:=by
    by_contra! hf
    have:=card_le_card (show (univ:Finset (Equiv.Perm (Fin 6)))⊆bad from fun σ _=>hf σ)
    omega
  obtain ⟨σ,hσ⟩:=hsome
  refine ⟨σ.symm,?_⟩
  intro i j h
  have hgood (u v:Fin 6) (huv:u < v):a u^((σ u).val+1)≠a v^((σ v).val+1):=by
    intro hcol
    apply hσ
    refine mem_biUnion.mpr ⟨(u,v),mem_filter.mpr ⟨mem_univ _,huv⟩,mem_biUnion.mpr ?_⟩
    exact ⟨(σ u,σ v),mem_filter.mpr ⟨mem_univ _,σ.injective.ne huv.ne,hcol⟩,
      mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩⟩
  rcases lt_trichotomy (σ.symm i) (σ.symm j) with hij | hij | hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h)).elim
  · exact σ.symm.injective hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h.symm)).elim
private def col1 (d b:ℕ):ℕ :=
  ((List.range 6).flatMap fun i=>(List.range 6).filter fun j =>
    i≠j∧(i+1) % d=(b * (j+1)) % d).length
private def listToFin6 (l:List ℕ) (i:Fin 6):ℕ :=
  l.getD i.val 0
private def permOk6 (d:ℕ) (r:Fin 6 → ℕ) (σ:Equiv.Perm (Fin 6)):Bool :=
  (List.finRange 6).all fun i=>(List.finRange 6).all fun j =>
    decide ((r (σ i) * (i.val+1)) % d=(r (σ j) * (j.val+1)) % d → i=j)
private def hasGoodPerm6 (d:ℕ) (xs:List ℕ):Bool :=
  permList6.any fun σ=>permOk6 d (listToFin6 (1 :: xs)) σ
private def checkSubsets (d:ℕ):ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0,need,acc,_=>if need == 0 then hasGoodPerm6 d acc.reverse else true
  | _,_,_,[]=>true
  | k+1,need,acc,x :: xs =>
    if (k+1) * col1 d x < need then true
    else
      checkSubsets d k (need - col1 d x) (x :: acc) xs &&
      checkSubsets d (k+1) need acc xs
private theorem sum_map_le_mul_of_forall_le {α:Type*} (w:α → ℕ) (M:ℕ) :
    ∀ l:List α,(∀ x∈l,w x ≤ M) → (l.map w).sum ≤ l.length * M
  | [],_=>by simp
  | x :: xs,h=>by
    have hx:w x ≤ M:=h x (List.mem_cons_self ..)
    have hxs:=sum_map_le_mul_of_forall_le w M xs fun y hy=>h y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega
private theorem checkSubsets_sound (d:ℕ) :
    ∀ (rem:List ℕ) (k need:ℕ) (acc sub:List ℕ),
      rem.Pairwise (fun x y=>col1 d y ≤ col1 d x) →
      sub.Sublist rem →
      sub.length=k →
      need ≤ (sub.map (col1 d)).sum →
      checkSubsets d k need acc rem=true →
      hasGoodPerm6 d (acc.reverse ++ sub)=true
  | [],k,need,acc,sub,_,hsub,hlen,hneed,hchk=>by
    have hnil:sub=[]:=List.eq_nil_of_sublist_nil hsub
    subst hnil
    simp only [List.length_nil] at hlen
    subst hlen
    simp only [List.map_nil,List.sum_nil] at hneed
    have hn0:need=0:=by omega
    subst hn0
    simpa [checkSubsets] using hchk
  | x :: xs,0,need,acc,sub,_,_,hlen,hneed,hchk=>by
    have hnil:sub=[]:=List.eq_nil_of_length_eq_zero hlen
    subst hnil
    simp only [List.map_nil,List.sum_nil] at hneed
    have hn0:need=0:=by omega
    subst hn0
    simpa [checkSubsets] using hchk
  | x :: xs,k+1,need,acc,sub,hpw,hsub,hlen,hneed,hchk=>by
    rw [List.pairwise_cons] at hpw
    have hle_all:∀ y∈sub,col1 d y ≤ col1 d x:=by
      intro y hy
      have hym:y∈x :: xs:=hsub.subset hy
      rcases List.mem_cons.mp hym with rfl | hyxs
      · exact le_rfl
      · exact hpw.1 y hyxs
    have hsum_le:(sub.map (col1 d)).sum ≤ (k+1) * col1 d x:=by
      rw [← hlen]
      exact sum_map_le_mul_of_forall_le (col1 d) (col1 d x) sub hle_all
    have hnot:¬ (k+1) * col1 d x < need:=by omega
    simp only [checkSubsets,hnot,↓reduceIte,Bool.and_eq_true] at hchk
    cases hsub with
    | cons _ hsub' =>
      exact checkSubsets_sound d xs (k+1) need acc sub hpw.2 hsub' hlen hneed hchk.2
    | cons_cons _ hsub' =>
      rename_i sub'
      simp only [List.length_cons,Nat.succ.injEq] at hlen
      simp only [List.map_cons,List.sum_cons] at hneed
      have hrec:=checkSubsets_sound d xs k (need - col1 d x) (x :: acc) sub' hpw.2 hsub' hlen
        (by omega) hchk.1
      simpa [List.reverse_cons,List.append_assoc] using hrec
private def cands11:List ℕ:=[2,3,4,6,5,7,8,9,10]
private def cands13:List ℕ:=[3,9,2,5,6,7,8,11,4,10,12]
private def cands17:List ℕ:=[2,3,6,9,4,5,7,10,11,12,13,14,8,15,16]
private def cands19:List ℕ:=[2,4,5,10,3,6,7,8,11,12,13,16,14,15,9,17,18]
private def cands23:List ℕ :=
  [2,12,3,4,5,6,8,13,14,16,7,9,10,15,17,18,19,20,11,21,22]
private def cands29:List ℕ :=
  [2,15,3,5,6,10,16,20,4,7,8,11,12,17,18,21,22,23,24,25,9,13,14,19,26,27,28]
private def cands31:List ℕ :=
  [2,16,3,6,11,17,21,26,4,5,7,8,9,12,13,18,19,22,24,25,10,14,15,20,23,27,28,29,30]
private def candsOf (d:ℕ):List ℕ :=
  if d=11 then cands11
  else if d=13 then cands13
  else if d=17 then cands17
  else if d=19 then cands19
  else if d=23 then cands23
  else if d=29 then cands29
  else cands31
private theorem cands_props :
    ∀ d∈([11,13,17,19,23,29,31]:List ℕ),
      (candsOf d).Nodup ∧
      (candsOf d).Pairwise (fun x y=>col1 d y ≤ col1 d x) ∧
      (∀ x∈List.range d,1 < x → x∈candsOf d):=by
  decide +kernel
set_option maxHeartbeats 1600000 in
private theorem small_order_six_cert_11_13_17 :
    checkSubsets 11 5 10 [] cands11=true ∧
    checkSubsets 13 5 10 [] cands13=true ∧
    checkSubsets 17 5 10 [] cands17=true:=by
  decide +kernel
set_option maxHeartbeats 1600000 in
private theorem small_order_six_cert_19_23 :
    checkSubsets 19 5 10 [] cands19=true ∧
    checkSubsets 23 5 10 [] cands23=true:=by
  decide +kernel
set_option maxHeartbeats 1600000 in
private theorem small_order_six_cert_29_31 :
    checkSubsets 29 5 10 [] cands29=true ∧
    checkSubsets 31 5 10 [] cands31=true:=by
  decide +kernel
private theorem col1_eq_card (d b:ℕ) :
    col1 d b =
      ((univ:Finset (Fin 6 × Fin 6)).filter fun q =>
        q.1≠q.2∧(q.1.val+1) % d=(b * (q.2.val+1)) % d).card:=by
  have hrow (i:Fin 6) :
      ((List.range 6).filter fun j =>
        decide (i.val≠j∧(i.val+1) % d=(b * (j+1)) % d)).length =
      ((univ:Finset (Fin 6)).filter fun j =>
        i≠j∧(i.val+1) % d=(b * (j.val+1)) % d).card:=by
    have h:=range_filter_length_eq_fin_card 6
      (fun j=>decide (i≠j∧(i.val+1) % d=(b * (j.val+1)) % d))
    have hcongr :
        ((List.range 6).filter fun j =>
          decide (i.val≠j∧(i.val+1) % d=(b * (j+1)) % d)) =
        ((List.range 6).filter fun j =>
          if hj:j < 6 then decide (i≠⟨j,hj⟩∧(i.val+1) % d=(b * (j+1)) % d)
          else false):=by
      apply List.filter_congr
      intro j hj
      have hj6:j < 6:=List.mem_range.mp hj
      simp [hj6,Fin.ext_iff]
    rw [hcongr,h]
    simp
  unfold col1
  rw [Finset.card_filter,Fintype.sum_prod_type]
  have hsum:∑ i:Fin 6,∑ j:Fin 6,
        (if i≠j∧(i.val+1) % d=(b * (j.val+1)) % d then 1 else 0) =
      ∑ i:Fin 6,((univ:Finset (Fin 6)).filter fun j =>
        i≠j∧(i.val+1) % d=(b * (j.val+1)) % d).card:=by
    refine Finset.sum_congr rfl fun i _=>?_
    rw [Finset.card_filter]
  rw [hsum,Fin.sum_univ_six,← hrow 0,← hrow 1,← hrow 2,← hrow 3,← hrow 4,← hrow 5]
  simp [List.range_succ,List.range_zero];omega
private theorem exists_perm_six_small_order {G:Type*} [CommGroup G] [Finite G]
    (a:Fin 6 → G) (ha:Function.Injective a)
    (hclass:∀ i,zpowers (a i)=zpowers (a 0))
    (hde:orderOf (a 0)∈([11,13,17,19,23,29,31]:List ℕ)) :
    ∃ σ:Equiv.Perm (Fin 6),Function.Injective (fun i:Fin 6=>a (σ i)^(i.val+1)):=by
  classical
  let slots (p:Fin 6 × Fin 6):Finset (Fin 6 × Fin 6) :=
    univ.filter fun q=>q.1≠q.2∧a p.1^(q.1.val+1)=a p.2^(q.2.val+1)
  let incPairs:Finset (Fin 6 × Fin 6):=univ.filter fun p=>p.1 < p.2
  by_cases hle29:∑ p∈incPairs,(slots p).card ≤ 29
  · exact exists_perm_six_of_sum_le_29 a hle29
  have hge30:30 ≤ ∑ p∈incPairs,(slots p).card:=by omega
  have hsymm (i j:Fin 6):(slots (i,j)).card=(slots (j,i)).card:=by
    refine Finset.card_bij (fun q _=>(q.2,q.1)) ?_ ?_ ?_
    · intro q hq
      have hq':=(mem_filter.mp hq).2
      exact mem_filter.mpr ⟨mem_univ _,hq'.1.symm,hq'.2.symm⟩
    · intro q₁ _ q₂ _ h
      exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro q hq
      have hq':=(mem_filter.mp hq).2
      exact ⟨(q.2,q.1),mem_filter.mpr ⟨mem_univ _,hq'.1.symm,hq'.2.symm⟩,rfl⟩
  have hdeg_sum :
      ∑ i:Fin 6,∑ j∈univ.erase i,(slots (i,j)).card =
      2 * ∑ p∈incPairs,(slots p).card:=by
    let offDiag:Finset (Fin 6 × Fin 6):=univ.filter fun p=>p.1≠p.2
    let decPairs:Finset (Fin 6 × Fin 6):=univ.filter fun p=>p.2 < p.1
    have hdisj:Disjoint incPairs decPairs:=by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have:=(mem_filter.mp h1).2
      have:=(mem_filter.mp h2).2
      omega
    have hunion:incPairs ∪ decPairs=offDiag:=by
      ext p;simp only [incPairs,decPairs,offDiag,mem_union,mem_filter,mem_univ,true_and]
      exact (ne_iff_lt_or_gt).symm
    have hdec_eq:∑ p∈decPairs,(slots p).card=∑ p∈incPairs,(slots p).card:=by
      refine Finset.sum_bij (fun p _=>(p.2,p.1)) ?_ ?_ ?_ ?_
      · intro p hp;exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩
      · intro p₁ _ p₂ _ h;exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro p hp;exact ⟨(p.2,p.1),mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩,rfl⟩
      · intro p _;exact hsymm p.1 p.2
    have hoff_eq:∑ p∈offDiag,(slots p).card =
        ∑ i:Fin 6,∑ j∈univ.erase i,(slots (i,j)).card:=by
      rw [Finset.sum_filter,Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _=>?_
      rw [← Finset.sum_filter]
      congr 1
      ext j;simp [ne_comm]
    rw [← hoff_eq,← hunion,Finset.sum_union hdisj,hdec_eq,two_mul]
  have hex_i0:∃ i₀:Fin 6,10 ≤ ∑ j∈univ.erase i₀,(slots (i₀,j)).card:=by
    by_contra! hall
    have hlt:∑ i:Fin 6,∑ j∈univ.erase i,(slots (i,j)).card ≤ ∑ _i:Fin 6,9 :=
      sum_le_sum fun i _=>Nat.le_of_lt_succ (hall i)
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hlt
    omega
  obtain ⟨i₀,hi₀⟩:=hex_i0
  let sw:Equiv.Perm (Fin 6):=Equiv.swap 0 i₀
  let b:Fin 6 → G:=a ∘ sw
  have hb_inj:Function.Injective b:=ha.comp sw.injective
  have hb_class (i:Fin 6):zpowers (b i)=zpowers (b 0) :=
    (hclass (sw i)).trans (hclass (sw 0)).symm
  have hb_mem (i:Fin 6):b i∈zpowers (b 0):=(hb_class i) ▸ mem_zpowers (b i)
  have hb_ord:orderOf (b 0)=orderOf (a 0):=Nat.dvd_antisymm
    (orderOf_dvd_of_mem_zpowers ((hclass (sw 0)) ▸ mem_zpowers (b 0)))
    (orderOf_dvd_of_mem_zpowers ((hclass (sw 0)).symm ▸ mem_zpowers (a 0)))
  set d:=orderOf (b 0)
  have hd_mem:d∈([11,13,17,19,23,29,31]:List ℕ):=hb_ord.symm ▸ hde
  have hd1:1 < d:=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd_mem
    rcases hd_mem with h | h | h | h | h | h | h <;> omega
  let e:Fin d ≃ zpowers (b 0) :=
    (finCongr rfl).trans (finEquivZPowers (isOfFinOrder_of_finite (b 0)))
  let r:Fin 6 → Fin d:=fun i=>e.symm ⟨b i,hb_mem i⟩
  have hrep (i:Fin 6):b 0^(r i).val=b i :=
    congrArg Subtype.val (e.apply_symm_apply ⟨b i,hb_mem i⟩)
  have hbase_r:(r 0).val=1:=by
    have:r 0=⟨1,hd1⟩:=by
      apply e.injective;apply Subtype.ext
      change b 0^(r 0).val=b 0^(1:ℕ);rw [hrep,pow_one]
    exact congrArg Fin.val this
  have hr_inj:Function.Injective (fun i:Fin 6=>(r i).val):=fun i j h=>by
    dsimp only at h;apply hb_inj;rw [← hrep i,← hrep j,h]
  have hb0_ne1:b 0≠1:=by
    intro hx
    have h:=hb_mem 1
    rw [hx,zpowers_one_eq_bot,mem_bot] at h
    exact hb_inj.ne (show (0:Fin 6)≠1 by decide) (hx.trans h.symm)
  have hr_pos (i:Fin 6):0 < (r i).val:=by
    by_contra h0
    have hv:(r i).val=0:=by omega
    have hb1:b i=1:=by rw [← hrep i,hv,pow_zero]
    have h0m:b 0∈zpowers (b i):=(hb_class i).symm ▸ mem_zpowers (b 0)
    rw [hb1,zpowers_one_eq_bot,mem_bot] at h0m
    exact hb0_ne1 h0m
  have hr_gt1 (i:Fin 6) (hi:i≠0):1 < (r i).val:=by
    have hne:(r i).val≠1:=by rw [← hbase_r];exact hr_inj.ne hi
    have:=hr_pos i;omega
  have hcol_eq (j:Fin 6):col1 d (r j).val=(slots (i₀,sw j)).card:=by
    rw [col1_eq_card]
    congr 1
    ext q
    simp only [slots,mem_filter,mem_univ,true_and]
    have hsw0:sw 0=i₀:=Equiv.swap_apply_left 0 i₀
    constructor <;> rintro ⟨hne,heq⟩ <;> refine ⟨hne,?_⟩
    · have hb0:b 0=a i₀:=by simp [b,hsw0]
      have hbj:b j=a (sw j):=rfl
      rw [← hb0,← hbj,← hrep j,← pow_mul]
      have h1:b 0^(q.1.val+1)=b 0^((r j).val * (q.2.val+1)) :=
        pow_eq_pow_iff_modEq.mpr heq
      exact h1
    · have hb0:b 0=a i₀:=by simp [b,hsw0]
      have hbj:b j=a (sw j):=rfl
      rw [← hb0,← hbj,← hrep j,← pow_mul] at heq
      exact pow_eq_pow_iff_modEq.mp heq
  have hdeg_b:10 ≤ ∑ j∈(univ:Finset (Fin 6)).erase 0,col1 d (r j).val:=by
    have heq:∑ j∈(univ:Finset (Fin 6)).erase 0,col1 d (r j).val =
        ∑ j∈(univ:Finset (Fin 6)).erase i₀,(slots (i₀,j)).card:=by
      refine Finset.sum_bij (fun j _=>sw j) ?_ ?_ ?_ ?_
      · intro j hj
        refine mem_erase.mpr ⟨?_,mem_univ _⟩
        intro h;exact (mem_erase.mp hj).1 (sw.injective (h.trans (Equiv.swap_apply_left 0 i₀).symm))
      · intro j₁ _ j₂ _ h;exact sw.injective h
      · intro j hj
        refine ⟨sw.symm j,mem_erase.mpr ⟨?_,mem_univ _⟩,Equiv.apply_symm_apply sw j⟩
        intro h;apply (mem_erase.mp hj).1
        rw [← Equiv.apply_symm_apply sw j,h,Equiv.swap_apply_left]
      · intro j _;exact hcol_eq j
    omega
  obtain ⟨hc_nodup,hc_sorted,hc_mem⟩:=cands_props d hd_mem
  let S:Finset ℕ:=((univ:Finset (Fin 6)).erase 0).image (fun j=>(r j).val)
  let sub:List ℕ:=(candsOf d).filter (fun x=>decide (x∈S))
  have hsub_sublist:sub.Sublist (candsOf d):=List.filter_sublist
  have hsub_nodup:sub.Nodup:=hc_nodup.filter _
  have hsub_mem (x:ℕ):x∈sub↔x∈S:=by
    simp only [sub,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
    intro hx
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hx
    exact hc_mem (r j).val (List.mem_range.mpr (r j).isLt) (hr_gt1 j (mem_erase.mp hj).1)
  have hS_card:S.card=5:=by
    rw [Finset.card_image_of_injective _ hr_inj,card_erase_of_mem (mem_univ _),card_univ,
      Fintype.card_fin]
  have hsub_len:sub.length=5:=by
    have hto:sub.toFinset=S:=by ext x;simp [hsub_mem]
    rw [← hS_card,← hto,List.toFinset_card_of_nodup hsub_nodup]
  have hsub_sum:(sub.map (col1 d)).sum=∑ j∈(univ:Finset (Fin 6)).erase 0,col1 d (r j).val:=by
    have hsum_nodup:∀ l:List ℕ,l.Nodup → (l.map (col1 d)).sum=∑ x∈l.toFinset,col1 d x:=by
      intro l;induction l with
      | nil=>intro _;simp
      | cons x xs ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        rw [List.map_cons,List.sum_cons,List.toFinset_cons,
          Finset.sum_insert (by simpa using hnd.1),ih hnd.2]
    have h1:(sub.map (col1 d)).sum=∑ x∈sub.toFinset,col1 d x:=hsum_nodup sub hsub_nodup
    have hto:sub.toFinset=S:=by ext x;simp [hsub_mem]
    rw [h1,hto,Finset.sum_image (fun i _ j _ h=>hr_inj h)]
  have hchk:checkSubsets d 5 10 [] (candsOf d)=true:=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd_mem
    rcases hd_mem with h | h | h | h | h | h | h
    · rw [h,show candsOf 11=cands11 by rfl];exact small_order_six_cert_11_13_17.1
    · rw [h,show candsOf 13=cands13 by rfl];exact small_order_six_cert_11_13_17.2.1
    · rw [h,show candsOf 17=cands17 by rfl];exact small_order_six_cert_11_13_17.2.2
    · rw [h,show candsOf 19=cands19 by rfl];exact small_order_six_cert_19_23.1
    · rw [h,show candsOf 23=cands23 by rfl];exact small_order_six_cert_19_23.2
    · rw [h,show candsOf 29=cands29 by rfl];exact small_order_six_cert_29_31.1
    · rw [h,show candsOf 31=cands31 by rfl];exact small_order_six_cert_29_31.2
  have hgood:=checkSubsets_sound d (candsOf d) 5 10 [] sub hc_sorted hsub_sublist hsub_len
    (by omega) hchk
  simp only [List.reverse_nil,List.nil_append,hasGoodPerm6,List.any_eq_true] at hgood
  obtain ⟨σ,_,hσ_ok⟩:=hgood
  have hlen6:(1 :: sub).length=6:=by simp [hsub_len]
  have hmem6 (i:Fin 6):∃ j:Fin 6,(r j).val=listToFin6 (1 :: sub) i:=by
    by_cases hi0:i=0
    · subst hi0;exact ⟨0,by simp [listToFin6,hbase_r]⟩
    · have hpos:0 < i.val:=by have:=i.isLt;omega
      have hi_lt:i.val - 1 < sub.length:=by have:=i.isLt;omega
      have hget:listToFin6 (1 :: sub) i∈sub:=by
        have heq_val:i.val=(i.val - 1)+1:=by omega
        dsimp [listToFin6]
        rw [heq_val,List.getD_cons_succ,List.getD_eq_getElem _ _ hi_lt]
        exact List.getElem_mem hi_lt
      obtain ⟨j,_,hj⟩:=mem_image.mp ((hsub_mem _).mp hget)
      exact ⟨j,hj⟩
  let τf:Fin 6 → Fin 6:=fun i=>(hmem6 i).choose
  have hτf_spec (i:Fin 6):(r (τf i)).val=listToFin6 (1 :: sub) i:=(hmem6 i).choose_spec
  have h1_not_sub:1∉sub:=fun h=>by
    obtain ⟨j,hj,hjeq⟩:=mem_image.mp ((hsub_mem 1).mp h)
    have:=hr_gt1 j (mem_erase.mp hj).1;omega
  have hnodup6:(1 :: sub).Nodup:=List.nodup_cons.mpr ⟨h1_not_sub,hsub_nodup⟩
  have hτf_inj:Function.Injective τf:=by
    intro i j hij
    have hval:listToFin6 (1 :: sub) i=listToFin6 (1 :: sub) j:=by
      rw [← hτf_spec i,← hτf_spec j,hij]
    have hi:i.val < (1 :: sub).length:=by rw [hlen6];exact i.isLt
    have hj:j.val < (1 :: sub).length:=by rw [hlen6];exact j.isLt
    simp only [listToFin6,List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] at hval
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup6).mp hval)
  let τ:Equiv.Perm (Fin 6) :=
    Equiv.ofBijective τf ((Fintype.bijective_iff_injective_and_card τf).mpr ⟨hτf_inj,rfl⟩)
  refine ⟨σ.trans (τ.trans sw),?_⟩
  intro i j h
  simp only [permOk6,List.all_eq_true,List.mem_finRange,true_implies,decide_eq_true_eq] at hσ_ok
  apply hσ_ok i j
  rw [← hτf_spec (σ i),← hτf_spec (σ j)]
  change b (τf (σ i))^(i.val+1)=b (τf (σ j))^(j.val+1) at h
  rw [← hrep (τf (σ i)),← hrep (τf (σ j)),← pow_mul,← pow_mul] at h
  exact pow_eq_pow_iff_modEq.mp h
private theorem ratioSlots6_card_le :
    let ratioSlots:=fun p:Fin 6 × Fin 6 =>
      (univ:Finset (Fin 6 × Fin 6)).filter fun q =>
        q.1≠q.2∧(p.1.val+1) * (q.2.val+1)=(q.1.val+1) * (p.2.val+1)
    ∀ p:Fin 6 × Fin 6,p.1≠p.2 → (ratioSlots p).card ≤ 3:=by
  dsimp only
  decide +kernel
private theorem ratioSlots6_triple :
    let ratioSlots:=fun p:Fin 6 × Fin 6 =>
      (univ:Finset (Fin 6 × Fin 6)).filter fun q =>
        q.1≠q.2∧(p.1.val+1) * (q.2.val+1)=(q.1.val+1) * (p.2.val+1)
    ∀ p:Fin 6 × Fin 6,p.1≠p.2 → 3 ≤ (ratioSlots p).card →
      ((0,1):Fin 6 × Fin 6)∈ratioSlots p∨((1,0):Fin 6 × Fin 6)∈ratioSlots p:=by
  dsimp only
  decide +kernel
private theorem ratioSlots6_double :
    let ratioSlots:=fun p:Fin 6 × Fin 6 =>
      (univ:Finset (Fin 6 × Fin 6)).filter fun q =>
        q.1≠q.2∧(p.1.val+1) * (q.2.val+1)=(q.1.val+1) * (p.2.val+1)
    ∀ p:Fin 6 × Fin 6,p.1≠p.2 → 2 ≤ (ratioSlots p).card →
      ((0,1):Fin 6 × Fin 6)∈ratioSlots p∨((1,0):Fin 6 × Fin 6)∈ratioSlots p ∨
      ((0,2):Fin 6 × Fin 6)∈ratioSlots p∨((2,0):Fin 6 × Fin 6)∈ratioSlots p ∨
      ((1,2):Fin 6 × Fin 6)∈ratioSlots p∨((2,1):Fin 6 × Fin 6)∈ratioSlots p:=by
  dsimp only
  decide +kernel
private theorem slot6_ratio_eq {G:Type*} [Group G] {x y:G} (hx:35 < orderOf x)
    {p q:Fin 6 × Fin 6}
    (hp:x^(p.1.val+1)=y^(p.2.val+1))
    (hq:x^(q.1.val+1)=y^(q.2.val+1)) :
    (p.1.val+1) * (q.2.val+1)=(q.1.val+1) * (p.2.val+1):=by
  have h:x^((p.1.val+1) * (q.2.val+1))=x^((q.1.val+1) * (p.2.val+1)):=by
    calc
      _=(x^(p.1.val+1))^(q.2.val+1):=pow_mul ..
      _=(y^(p.2.val+1))^(q.2.val+1):=congrArg (·^_) hp
      _=(y^(q.2.val+1))^(p.2.val+1):=pow_right_comm ..
      _=(x^(q.1.val+1))^(p.2.val+1):=congrArg (·^_) hq.symm
      _=_:=(pow_mul ..).symm
  have hm:=pow_eq_pow_iff_modEq.mp h
  have hL:1 ≤ (p.1.val+1) * (q.2.val+1)∧(p.1.val+1) * (q.2.val+1) ≤ 36:=by
    have:=p.1.isLt;have:=q.2.isLt;constructor <;> nlinarith
  have hR:1 ≤ (q.1.val+1) * (p.2.val+1)∧(q.1.val+1) * (p.2.val+1) ≤ 36:=by
    have:=q.1.isLt;have:=p.2.isLt;constructor <;> nlinarith
  rcases lt_trichotomy ((p.1.val+1) * (q.2.val+1)) ((q.1.val+1) * (p.2.val+1)) with
    hlt | heq | hgt
  · have:=Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hm.dvd';omega
  · exact heq
  · have:=Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hm.symm.dvd';omega
private theorem collisionSlots6_classify {G:Type*} [Group G] [DecidableEq G] {x y:G} (hx:35 < orderOf x) :
    let cols:=(univ:Finset (Fin 6 × Fin 6)).filter fun q =>
      q.1≠q.2∧x^(q.1.val+1)=y^(q.2.val+1)
    cols.card ≤ 3 ∧
    (3 ≤ cols.card → x^2=y∨y^2=x) ∧
    (2 ≤ cols.card → x^2=y∨y^2=x∨x^3=y∨y^3=x ∨
      x^3=y^2∨y^3=x^2):=by
  dsimp only
  let cols:=(univ:Finset (Fin 6 × Fin 6)).filter fun q =>
    q.1≠q.2∧x^(q.1.val+1)=y^(q.2.val+1)
  let ratioSlots:=fun p:Fin 6 × Fin 6 =>
    (univ:Finset (Fin 6 × Fin 6)).filter fun q =>
      q.1≠q.2∧(p.1.val+1) * (q.2.val+1)=(q.1.val+1) * (p.2.val+1)
  change cols.card ≤ 3∧(3 ≤ cols.card → _)∧(2 ≤ cols.card → _)
  by_cases hc:cols.Nonempty
  · obtain ⟨p,hp⟩:=hc
    have hp':=(mem_filter.mp hp).2
    have hsub:cols⊆ratioSlots p:=by
      intro q hq
      have hq':=(mem_filter.mp hq).2
      exact mem_filter.mpr ⟨mem_univ _,hq'.1,slot6_ratio_eq hx hp'.2 hq'.2⟩
    have hrc:(ratioSlots p).card ≤ 3:=ratioSlots6_card_le p hp'.1
    have hle3:cols.card ≤ 3:=(card_le_card hsub).trans hrc
    have hmem_col:∀ q∈cols,x^(q.1.val+1)=y^(q.2.val+1):=fun q hq =>
      (mem_filter.mp hq).2.2
    refine ⟨hle3,?_,?_⟩
    · intro h3
      have heq:=eq_of_subset_of_card_le hsub (hrc.trans h3)
      rcases ratioSlots6_triple p hp'.1 (h3.trans (card_le_card hsub)) with h | h
      · change (0,1)∈ratioSlots p at h
        rw [← heq] at h;exact Or.inr (by simpa using (hmem_col _ h).symm)
      · change (1,0)∈ratioSlots p at h
        rw [← heq] at h;exact Or.inl (by simpa using hmem_col _ h)
    · intro h2
      have hex2:∃ q∈cols,q≠p:=by
        have hlt:1 < cols.card:=by omega
        obtain ⟨u,hu,v,hv,huv⟩:=Finset.one_lt_card.mp hlt
        by_cases hup:u=p
        · exact ⟨v,hv,fun h=>huv (hup.trans h.symm)⟩
        · exact ⟨u,hu,hup⟩
      obtain ⟨q,hq,hqp⟩:=hex2
      have hq':=(mem_filter.mp hq).2
      have hrp:=slot6_ratio_eq hx hp'.2 hq'.2
      have hprim :
          ∀ a b:Fin 6 × Fin 6,a.1≠a.2 → b.1≠b.2 → a≠b →
            (a.1.val+1) * (b.2.val+1)=(b.1.val+1) * (a.2.val+1) →
            ((a.1.val+1)+2=b.1.val+1∧(a.2.val+1)+1=b.2.val+1) ∨
            ((b.1.val+1)+2=a.1.val+1∧(b.2.val+1)+1=a.2.val+1) ∨
            ((a.1.val+1)+1=b.1.val+1∧(a.2.val+1)+2=b.2.val+1) ∨
            ((b.1.val+1)+1=a.1.val+1∧(b.2.val+1)+2=a.2.val+1) ∨
            (a.1.val+1=2∧a.2.val+1=1)∨(b.1.val+1=2∧b.2.val+1=1) ∨
            (a.1.val+1=1∧a.2.val+1=2)∨(b.1.val+1=1∧b.2.val+1=2) ∨
            (a.1.val+1=3∧a.2.val+1=1)∨(b.1.val+1=3∧b.2.val+1=1) ∨
            (a.1.val+1=1∧a.2.val+1=3)∨(b.1.val+1=1∧b.2.val+1=3) ∨
            (a.1.val+1=3∧a.2.val+1=2)∨(b.1.val+1=3∧b.2.val+1=2) ∨
            (a.1.val+1=2∧a.2.val+1=3)∨(b.1.val+1=2∧b.2.val+1=3):=by
        decide +kernel
      have hstep:=hprim p q hp'.1 hq'.1 hqp.symm hrp
      rcases hstep with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ |
        ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ |
        ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ |
        ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
      · left;have hq2:=hq'.2
        rw [← h1,← h2,pow_add x (p.1.val+1) 2,pow_add y (p.2.val+1) 1,hp'.2,pow_one] at hq2
        exact mul_left_cancel hq2
      · left;have hp2:=hp'.2
        rw [← h1,← h2,pow_add x (q.1.val+1) 2,pow_add y (q.2.val+1) 1,hq'.2,pow_one] at hp2
        exact mul_left_cancel hp2
      · right;left;have hq2:=hq'.2
        rw [← h1,← h2,pow_add x (p.1.val+1) 1,pow_add y (p.2.val+1) 2,hp'.2,pow_one] at hq2
        exact (mul_left_cancel hq2).symm
      · right;left;have hp2:=hp'.2
        rw [← h1,← h2,pow_add x (q.1.val+1) 1,pow_add y (q.2.val+1) 2,hq'.2,pow_one] at hp2
        exact (mul_left_cancel hp2).symm
      · left;simpa [h1,h2] using hp'.2
      · left;simpa [h1,h2] using hq'.2
      · right;left;simpa [h1,h2] using hp'.2.symm
      · right;left;simpa [h1,h2] using hq'.2.symm
      · right;right;left;simpa [h1,h2] using hp'.2
      · right;right;left;simpa [h1,h2] using hq'.2
      · right;right;right;left;simpa [h1,h2] using hp'.2.symm
      · right;right;right;left;simpa [h1,h2] using hq'.2.symm
      · right;right;right;right;left;simpa [h1,h2] using hp'.2
      · right;right;right;right;left;simpa [h1,h2] using hq'.2
      · right;right;right;right;right;simpa [h1,h2] using hp'.2.symm
      · right;right;right;right;right;simpa [h1,h2] using hq'.2.symm
  · rw [not_nonempty_iff_eq_empty.mp hc];simp
private theorem pow_eq_one_dvd_order {G:Type*} [Group G] {x:G} {m:ℕ}
    (h:x^m=1):orderOf x ∣ m:=orderOf_dvd_of_pow_eq_one h
private theorem order_not_dvd_of_gt35 {d m:ℕ} (hd:35 < d)
    (h2:d.Coprime 2) (h3:d.Coprime 3) (h5:d.Coprime 5) (h7:d.Coprime 7)
    (_hm:0 < m) (hred:∀ p,p ∣ m → p.Coprime 2 → p.Coprime 3 → p.Coprime 5 → p.Coprime 7 → p ≤ 35) :
    ¬ d ∣ m:=fun hdvd=>by
  have:=hred d hdvd h2 h3 h5 h7;omega
private def smallRelList:List ℕ :=
  [1,2,3,4,5,7,8,10,11,13,14,15,17,19,22,23,25,26,29,31,32,35,46,63,65,68,80,140,665,728]
private theorem no_dvd_small_rel {d m:ℕ} (hd:35 < d)
    (h2:d.Coprime 2) (h3:d.Coprime 3) (h5:d.Coprime 5) (h7:d.Coprime 7)
    (hm:m∈smallRelList) :
    ¬ d ∣ m:=by
  have hcheck:∀ m∈smallRelList,
      ∀ p∈List.range 729,p ∣ m → 35 < p → ¬(p.Coprime 2∧p.Coprime 3∧p.Coprime 5∧p.Coprime 7):=by
    decide +kernel
  have hbounds:∀ m∈smallRelList,0 < m∧m ≤ 728:=by decide +kernel
  intro hdvd
  obtain ⟨hm_pos,hm_le⟩:=hbounds m hm
  have hd_le:d ≤ 728:=(Nat.le_of_dvd hm_pos hdvd).trans hm_le
  exact hcheck m hm d (List.mem_range.mpr (by omega)) hdvd hd ⟨h2,h3,h5,h7⟩
private theorem pow_injective_of_coprime {G:Type*} [CommGroup G] [Finite G]
    (hsmall:∀ g:G,orderOf g∉Icc 2 7) {k:ℕ} (hk0:0 < k) (hk7:k ≤ 7) :
    Function.Injective (fun x:G=>x^k):=by
  intro x y h
  change x^k=y^k at h
  have hdvd:orderOf (x / y) ∣ k:=orderOf_dvd_of_pow_eq_one (by rw [div_pow,h,div_self'])
  have hcop:=order_coprime_seven hsmall (x / y) hk0 hk7
  have hord:=(Nat.gcd_eq_left hdvd).symm.trans hcop.gcd_eq_one
  exact div_eq_one.mp (orderOf_eq_one_iff.mp hord)
private theorem perm_fin6_has_cycle_2346 (π:Equiv.Perm (Fin 6)) (hfix:∀ i,π i≠i) :
    ∃ i:Fin 6,(π^[2]) i=i∨(π^[3]) i=i∨(π^[4]) i=i∨(π^[6]) i=i:=by
  by_contra! h
  have hne:∀ (i:Fin 6),(π^[2]) i≠i∧(π^[3]) i≠i∧(π^[4]) i≠i∧(π^[6]) i≠i:=h
  let orb:Fin 5 → Fin 6:=fun k=>(π^[k.val]) 0
  have horb_inj:Function.Injective orb:=by
    have hstep:∀ i j:Fin 5,orb i=orb j → i < j → False:=by
      intro i j hij hlt
      have hdiff:(π^[j.val - i.val]) ((π^[i.val]) 0)=(π^[i.val]) 0:=by
        rw [← Function.iterate_add_apply,Nat.sub_add_cancel hlt.le];exact hij.symm
      have hcases:j.val - i.val=1∨j.val - i.val=2∨j.val - i.val=3∨j.val - i.val=4:=by
        have:=i.isLt;have:=j.isLt;omega
      rcases hcases with hd | hd | hd | hd
      · rw [hd,Function.iterate_one] at hdiff;exact hfix _ hdiff
      · rw [hd] at hdiff;exact (hne _).1 hdiff
      · rw [hd] at hdiff;exact (hne _).2.1 hdiff
      · rw [hd] at hdiff;exact (hne _).2.2.1 hdiff
    intro i j hij
    by_contra hneij
    rcases lt_or_gt_of_ne hneij with hlt | hlt
    · exact hstep i j hij hlt
    · exact hstep j i hij.symm hlt
  have h5:(π^[5]) 0=0:=by
    by_contra h50
    have h6_inj:Function.Injective (fun k:Fin 6=>(π^[k.val]) 0):=by
      have hstep:∀ i j:Fin 6,(π^[i.val]) 0=(π^[j.val]) 0 → i < j → False:=by
        intro i j hij hlt
        have hdiff:(π^[j.val - i.val]) ((π^[i.val]) 0)=(π^[i.val]) 0:=by
          rw [← Function.iterate_add_apply,Nat.sub_add_cancel hlt.le];exact hij.symm
        have hcases:j.val - i.val=1∨j.val - i.val=2∨j.val - i.val=3 ∨
            j.val - i.val=4∨j.val - i.val=5:=by
          have:=i.isLt;have:=j.isLt;omega
        rcases hcases with hd | hd | hd | hd | hd
        · rw [hd,Function.iterate_one] at hdiff;exact hfix _ hdiff
        · rw [hd] at hdiff;exact (hne _).1 hdiff
        · rw [hd] at hdiff;exact (hne _).2.1 hdiff
        · rw [hd] at hdiff;exact (hne _).2.2.1 hdiff
        · have hi0:i.val=0:=by have:=j.isLt;omega
          rw [hd,hi0,Function.iterate_zero_apply] at hdiff
          exact h50 hdiff
      intro i j hij
      by_contra hneij
      rcases lt_or_gt_of_ne hneij with hlt | hlt
      · exact hstep i j hij hlt
      · exact hstep j i hij.symm hlt
    have hsurj:Function.Surjective (fun k:Fin 6=>(π^[k.val]) 0) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨h6_inj,rfl⟩ |>.2
    obtain ⟨k,hk⟩:=hsurj ((π^[6]) 0)
    have hdiff:(π^[6 - k.val]) ((π^[k.val]) 0)=(π^[k.val]) 0:=by
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel k.isLt.le];exact hk.symm
    have hcases:6 - k.val=1∨6 - k.val=2∨6 - k.val=3 ∨
        6 - k.val=4∨6 - k.val=5∨6 - k.val=6:=by
      have:=k.isLt;omega
    rcases hcases with hd | hd | hd | hd | hd | hd
    · rw [hd,Function.iterate_one] at hdiff;exact hfix _ hdiff
    · rw [hd] at hdiff;exact (hne _).1 hdiff
    · rw [hd] at hdiff;exact (hne _).2.1 hdiff
    · rw [hd] at hdiff;exact (hne _).2.2.1 hdiff
    · have hk1:k.val=1:=by omega
      have h5':(π^[5]) (π 0)=π 0:=by simpa [hk1,hd] using hdiff
      rw [← Function.iterate_succ_apply π 5 0,Function.iterate_succ_apply' π 5 0] at h5'
      exact h50 (π.injective h5')
    · rw [hd] at hdiff;exact (hne _).2.2.2 hdiff
  let S:Finset (Fin 6):=univ.image orb
  have hScard:S.card=5:=by
    rw [card_image_of_injective _ horb_inj,card_univ,Fintype.card_fin]
  have hmiss:(univ \ S).card=1:=by
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,hScard]
  obtain ⟨u,hu_eq⟩:=Finset.card_eq_one.mp hmiss
  have hu_not:u∉S:=by
    have:u∈univ \ S:=by rw [hu_eq];exact mem_singleton_self u
    exact (mem_sdiff.mp this).2
  have hS_inv:∀ x∈S,π x∈S:=by
    intro x hx
    obtain ⟨k,_,rfl⟩:=mem_image.mp hx
    by_cases hk4:k.val < 4
    · refine mem_image.mpr ⟨⟨k.val+1,by omega⟩,mem_univ _,?_⟩
      change (π^[k.val+1]) 0=π ((π^[k.val]) 0)
      exact Function.iterate_succ_apply' π k.val 0
    · have hk4':k.val=4:=by have:=k.isLt;omega
      refine mem_image.mpr ⟨0,mem_univ _,?_⟩
      change 0=π ((π^[k.val]) 0)
      rw [← Function.iterate_succ_apply' π,hk4',h5]
  have hπu_not:π u∉S:=by
    intro hmem
    have hinv_S:S.image π=S:=by
      refine eq_of_subset_of_card_le (fun y hy=>?_) (by rw [card_image_of_injective _ π.injective])
      obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
      exact hS_inv x hx
    rw [← hinv_S] at hmem
    obtain ⟨x,hx,hxe⟩:=mem_image.mp hmem
    exact hu_not (π.injective hxe ▸ hx)
  have hπu_in:π u∈univ \ S:=mem_sdiff.mpr ⟨mem_univ _,hπu_not⟩
  rw [hu_eq,mem_singleton] at hπu_in
  exact hfix u hπu_in
private structure AShape where
  next:Fin 6 → Fin 7
  comp:Fin 6 → ℕ
  off:Fin 6 → ℕ
  bound:ℕ
private def shape6:AShape :=
  { next:=fun i=>match i.val with | 0=>1 | 1=>2 | 2=>3 | 3=>4 | 4=>5 | _=>6
    comp:=fun _=>0
    off:=fun i=>i.val
    bound:=4 }
private def shape51:AShape :=
  { next:=fun i=>match i.val with | 0=>1 | 1=>2 | 2=>3 | 3=>4 | _=>6
    comp:=fun i=>if i.val < 5 then 0 else 1
    off:=fun i=>if i.val < 5 then i.val else 0
    bound:=6 }
private def shape42:AShape :=
  { next:=fun i=>match i.val with | 0=>1 | 1=>2 | 2=>3 | 4=>5 | _=>6
    comp:=fun i=>if i.val < 4 then 0 else 1
    off:=fun i=>if i.val < 4 then i.val else i.val - 4
    bound:=6 }
private def shape33:AShape :=
  { next:=fun i=>match i.val with | 0=>1 | 1=>2 | 3=>4 | 4=>5 | _=>6
    comp:=fun i=>if i.val < 3 then 0 else 1
    off:=fun i=>if i.val < 3 then i.val else i.val - 3
    bound:=6 }
private def shape411:AShape :=
  { next:=fun i=>match i.val with | 0=>1 | 1=>2 | 2=>3 | _=>6
    comp:=fun i=>if i.val < 4 then 0 else if i.val=4 then 1 else 2
    off:=fun i=>if i.val < 4 then i.val else 0
    bound:=8 }
private def shape321:AShape :=
  { next:=fun i=>match i.val with | 0=>1 | 1=>2 | 3=>4 | _=>6
    comp:=fun i=>if i.val < 3 then 0 else if i.val < 5 then 1 else 2
    off:=fun i=>if i.val < 3 then i.val else if i.val < 5 then i.val - 3 else 0
    bound:=8 }
private def shape222:AShape :=
  { next:=fun i=>match i.val with | 0=>1 | 2=>3 | 4=>5 | _=>6
    comp:=fun i=>i.val / 2
    off:=fun i=>i.val % 2
    bound:=8 }
private def shapePrev (sh:AShape) (w:Fin 6):Fin 7 :=
  match (List.finRange 6).find? (fun u=>(sh.next u).val == w.val) with
  | some u=>⟨u.val,by omega⟩
  | none=>6
private def okBEdge (sh:AShape) (u w:Fin 6):Bool :=
  u != w && (sh.next u).val != w.val && (sh.next w).val != u.val &&
  !(sh.comp u == sh.comp w && (sh.off u:ℤ) - 3 ≤ (sh.off w:ℤ) &&
    (sh.off w:ℤ) ≤ (sh.off u:ℤ)+5)
private def okCEdge (sh:AShape) (u w:Fin 6):Bool :=
  u != w && (sh.next u).val != w.val && (sh.next w).val != u.val &&
  !(sh.comp u == sh.comp w && (sh.off u:ℤ) - 4 ≤ (sh.off w:ℤ) &&
    (sh.off w:ℤ) ≤ (sh.off u:ℤ)+4)
private def getF (l:List ℕ) (i:ℕ):ℕ:=l.getD i 6
private def bStep (bL:List ℕ) (x:ℕ):ℕ :=
  if x < 6 then getF bL x else 6
private def validBFull (sh:AShape) (bL:List ℕ):Bool :=
  (List.finRange 6).all (fun s =>
    let b1:=bStep bL s.val
    let b2:=bStep bL b1
    let b3:=bStep bL b2
    let b4:=bStep bL b3
    b1 != s.val && b2 != s.val && b3 != s.val && b4 != s.val &&
    (if h2:b2 < 6 then
      !(sh.comp s == sh.comp ⟨b2,h2⟩ && (sh.off s:ℤ) - 2 ≤ (sh.off ⟨b2,h2⟩:ℤ) &&
        (sh.off ⟨b2,h2⟩:ℤ) ≤ (sh.off s:ℤ)+3)
     else true) &&
    (if h3:b3 < 6 then
      !(sh.comp s == sh.comp ⟨b3,h3⟩ && (sh.off s:ℤ) ≤ (sh.off ⟨b3,h3⟩:ℤ) &&
        (sh.off ⟨b3,h3⟩:ℤ) ≤ (sh.off s:ℤ)+5)
     else true)) &&
  (List.finRange 6).all fun x =>
    if hv:(sh.next x).val < 6 then
      let v:Fin 6:=⟨(sh.next x).val,hv⟩
      let bx:=getF bL x.val
      let bv:=getF bL v.val
      (if hbx:bx < 6 then
        let abx:=(sh.next ⟨bx,hbx⟩).val
        (if abx < 6 then bv == abx else true) &&
        (if bv < 6 then abx == bv else true)
       else true) &&
      (if hbv:bv < 6 then
        let pbv:=(shapePrev sh ⟨bv,hbv⟩).val
        if pbv < 6 then bx == pbv else true
       else true)
    else true
private def validCFull (sh:AShape) (bL cL:List ℕ):Bool :=
  (List.finRange 6).all fun s =>
    let c1:=bStep cL s.val
    let c2:=bStep cL c1
    let c3:=bStep cL c2
    let c4:=bStep cL c3
    let bs:=getF bL s.val
    let cbs:=bStep cL bs
    let ccbs:=bStep cL cbs
    c1 != s.val && c2 != s.val && c3 != s.val && c4 != s.val &&
    ccbs != s.val &&
    (if h2:c2 < 6 then
      !(sh.comp s == sh.comp ⟨c2,h2⟩ && (sh.off s:ℤ) - 4 ≤ (sh.off ⟨c2,h2⟩:ℤ) &&
        (sh.off ⟨c2,h2⟩:ℤ) ≤ (sh.off s:ℤ)+3)
     else true)
private def canPickC (sh:AShape) (bL accC:List ℕ) (u:Fin 6) (w:Fin 6):Bool :=
  okCEdge sh u w &&
  !(w.val∈accC) &&
  getF bL u.val != w.val &&
  getF bL w.val != u.val &&
  (if w.val < u.val then getF accC (u.val - 1 - w.val) != u.val else true) &&
  (let pu:=(shapePrev sh u).val;if pu < 6 then getF bL pu == w.val else true) &&
  (let aw:=(sh.next w).val;if aw < 6 then getF bL u.val == aw else true) &&
  (let bu:=getF bL u.val;if bu < 6 then (sh.next w).val == bu else true) &&
  (List.finRange 6).all fun x=>if getF bL x.val == w.val then (sh.next x).val == u.val else true
private def checkC (sh:AShape) (bL:List ℕ):ℕ → List ℕ → ℕ → ℕ → Bool
  | 0,accC,cntB,cntC =>
    if cntB+cntC ≤ sh.bound then true else !(validCFull sh bL accC.reverse)
  | rem+1,accC,cntB,cntC =>
    if cntB+cntC+(rem+1) ≤ sh.bound then true
    else
      let uNat:=5 - rem
      if hu:uNat < 6 then
        let u:Fin 6:=⟨uNat,hu⟩
        let pu:=(shapePrev sh u).val
        let f1:ℕ:=if pu < 6 then getF bL pu else 6
        let bu:=getF bL u.val
        let f2:ℕ:=if hbu:bu < 6 then (shapePrev sh ⟨bu,hbu⟩).val else 6
        if f1 < 6 && f2 < 6 && f1 != f2 then true
        else if hf:f1 < 6 then
          let w:Fin 6:=⟨f1,hf⟩
          if canPickC sh bL accC u w then checkC sh bL rem (w.val :: accC) cntB (cntC+1)
          else true
        else if hf2:f2 < 6 then
          let w:Fin 6:=⟨f2,hf2⟩
          if canPickC sh bL accC u w then checkC sh bL rem (w.val :: accC) cntB (cntC+1)
          else true
        else
          checkC sh bL rem (6 :: accC) cntB cntC &&
          (List.finRange 6).all fun w =>
            if canPickC sh bL accC u w then checkC sh bL rem (w.val :: accC) cntB (cntC+1)
            else true
      else true
private def checkB (sh:AShape):ℕ → List ℕ → ℕ → Bool
  | 0,accB,cntB =>
    let bL:=accB.reverse
    if validBFull sh bL then checkC sh bL 6 [] cntB 0 else true
  | rem+1,accB,cntB =>
    let uNat:=5 - rem
    if hu:uNat < 6 then
      let u:Fin 6:=⟨uNat,hu⟩
      checkB sh rem (6 :: accB) cntB &&
      (List.finRange 6).all fun w =>
        if okBEdge sh u w && !(w.val∈accB) &&
            (if w.val < u.val then getF accB (u.val - 1 - w.val) != u.val else true) then
          checkB sh rem (w.val :: accB) (cntB+1)
        else true
    else true
set_option maxHeartbeats 1600000 in
private theorem dfs_shapes_6_51_42_33 :
    checkB shape6 6 [] 0=true ∧
    checkB shape51 6 [] 0=true ∧
    checkB shape42 6 [] 0=true ∧
    checkB shape33 6 [] 0=true:=by
  decide +kernel
set_option maxHeartbeats 1600000 in
private theorem dfs_shapes_411_321_222 :
    checkB shape411 6 [] 0=true ∧
    checkB shape321 6 [] 0=true ∧
    checkB shape222 6 [] 0=true:=by
  decide +kernel
private def listOfFn6 (f:Fin 6 → ℕ):List ℕ :=
  (List.finRange 6).map f
private def prefixRev (f:Fin 6 → ℕ) (k:ℕ):List ℕ :=
  (List.range k).reverse.map fun i=>if h:i < 6 then f ⟨i,h⟩ else 6
private def countBelow (f:Fin 6 → ℕ) (k:ℕ):ℕ :=
  ((List.range k).filter fun i=>if h:i < 6 then f ⟨i,h⟩ < 6 else false).length
private theorem getF_listOfFn6 (f:Fin 6 → ℕ) (i:Fin 6) :
    getF (listOfFn6 f) i.val=f i:=by
  fin_cases i <;> rfl
private theorem prefixRev_six (f:Fin 6 → ℕ) :
    (prefixRev f 6).reverse=listOfFn6 f:=by
  simp [prefixRev,listOfFn6,List.finRange,List.range_succ,List.range_zero]
private theorem prefixRev_succ (f:Fin 6 → ℕ) (u:Fin 6) :
    prefixRev f (u.val+1)=f u :: prefixRev f u.val:=by
  simp [prefixRev,List.range_succ,u.isLt]
private theorem countBelow_succ (f:Fin 6 → ℕ) (u:Fin 6) :
    countBelow f (u.val+1)=countBelow f u.val+if f u < 6 then 1 else 0:=by
  simp only [countBelow,List.range_succ,List.filter_append,List.filter_cons,List.filter_nil,
    List.length_append,u.isLt,↓reduceDIte,Fin.eta]
  split_ifs <;> simp_all
private theorem mem_prefixRev_iff (f:Fin 6 → ℕ) (k:ℕ) (hk:k ≤ 6) (v:ℕ) :
    v∈prefixRev f k↔∃ i:Fin 6,i.val < k∧f i=v:=by
  simp only [prefixRev,List.mem_map,List.mem_reverse,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have hi6:i < 6:=by omega
    exact ⟨⟨i,hi6⟩,hi,by simp [hi6]⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i.val,hi,by simp [i.isLt]⟩
private theorem getF_prefixRev (f:Fin 6 → ℕ) (u w:Fin 6) (hw:w.val < u.val) :
    getF (prefixRev f u.val) (u.val - 1 - w.val)=f w:=by
  have hu6:=u.isLt
  have hlen:(prefixRev f u.val).length=u.val:=by simp [prefixRev]
  have hidx:u.val - 1 - w.val < (prefixRev f u.val).length:=by omega
  rw [getF,List.getD_eq_getElem _ _ hidx]
  simp only [prefixRev,List.getElem_map,List.getElem_reverse,List.length_range,
    List.getElem_range]
  have heq:u.val - 1 - (u.val - 1 - w.val)=w.val:=by omega
  simp [heq,w.isLt]
private structure ValidABC (sh:AShape) (B C:Fin 6 → ℕ):Prop where
  b_le6:∀ u,B u ≤ 6
  c_le6:∀ u,C u ≤ 6
  b_inj:∀ u v,B u < 6 → B u=B v → u=v
  c_inj:∀ u v,C u < 6 → C u=C v → u=v
  b_asym:∀ u v:Fin 6,B u=v.val → B v≠u.val
  c_asym:∀ u v:Fin 6,C u=v.val → C v≠u.val
  b_edge:∀ u (w:Fin 6),B u=w.val → okBEdge sh u w=true
  c_edge:∀ u (w:Fin 6),C u=w.val → okCEdge sh u w=true
  bc_disj:∀ u (w:Fin 6),C u=w.val → B u≠w.val∧B w≠u.val
  t1:∀ (u v w:Fin 6),(sh.next u).val=v.val → B u=w.val → C v=w.val
  t2:∀ (u v w:Fin 6),(sh.next u).val=v.val → C v=w.val → B u=w.val
  t3:∀ (u v w:Fin 6),B u=w.val → C v=w.val → (sh.next u).val=v.val
  t4:∀ (v w z:Fin 6),C v=w.val → (sh.next w).val=z.val → B v=z.val
  t5:∀ (v w z:Fin 6),B v=z.val → (sh.next w).val=z.val → C v=w.val
  t6:∀ (v w z:Fin 6),B v=z.val → C v=w.val → (sh.next w).val=z.val
  b_full:validBFull sh (listOfFn6 B)=true
  c_full:validCFull sh (listOfFn6 B) (listOfFn6 C)=true
private theorem shapePrev_spec (sh:AShape)
    (hA_inj:∀ u₁ u₂:Fin 6,(sh.next u₁).val < 6 → sh.next u₁=sh.next u₂ → u₁=u₂)
    (u w:Fin 6) :
    (shapePrev sh w).val=u.val↔(sh.next u).val=w.val:=by
  unfold shapePrev
  cases hf:(List.finRange 6).find? (fun x=>(sh.next x).val == w.val) with
  | none =>
    dsimp only
    constructor
    · intro h;omega
    · intro h
      have hnone:=List.find?_eq_none.mp hf u (List.mem_finRange u)
      simp [h] at hnone
  | some x =>
    have hx:(sh.next x).val=w.val:=by
      simpa using List.find?_some hf
    dsimp only
    constructor
    · intro h;rw [← Fin.ext h];exact hx
    · intro h
      have hx_eq:x=u:=hA_inj x u (by omega) (Fin.ext (hx.trans h.symm))
      rw [hx_eq]
private theorem checkC_sound (sh:AShape)
    (hA_inj:∀ u₁ u₂:Fin 6,(sh.next u₁).val < 6 → sh.next u₁=sh.next u₂ → u₁=u₂)
    (B C:Fin 6 → ℕ) (hv:ValidABC sh B C) :
    ∀ rem:ℕ,rem ≤ 6 →
      checkC sh (listOfFn6 B) rem (prefixRev C (6 - rem)) (countBelow B 6) (countBelow C (6 - rem))=true →
      countBelow B 6+countBelow C 6 ≤ sh.bound:=by
  intro rem
  induction rem with
  | zero =>
    intro _ hchk
    simp only [Nat.sub_zero,checkC,prefixRev_six] at hchk
    by_contra hgt
    have hnot:¬ countBelow B 6+countBelow C 6 ≤ sh.bound:=hgt
    rw [if_neg hnot,hv.c_full] at hchk
    simp at hchk
  | succ rem ih =>
    intro hrem hchk
    have hu_lt:5 - rem < 6:=by omega
    have hu_eq:6 - (rem+1)=5 - rem:=by omega
    have hsucc:6 - rem=(5 - rem)+1:=by omega
    let u:Fin 6:=⟨5 - rem,hu_lt⟩
    rw [hu_eq] at hchk
    simp only [checkC] at hchk
    by_cases hpr:countBelow B 6+countBelow C (5 - rem)+(rem+1) ≤ sh.bound
    · have hle:countBelow C 6 ≤ countBelow C (5 - rem)+(rem+1):=by
        have hstep:∀ k,countBelow C (k+1) ≤ countBelow C k+1:=by
          intro k;by_cases hk:k < 6
          · have:=countBelow_succ C ⟨k,hk⟩;dsimp at this;split_ifs at this <;> omega
          · simp [countBelow,List.range_succ,hk]
        have hiter:∀ m k,countBelow C (k+m) ≤ countBelow C k+m:=by
          intro m;induction m with
          | zero=>intro k;simp
          | succ m ihm =>
            intro k
            have:=hstep (k+m);have:=ihm k
            rw [← Nat.add_assoc];omega
        have:=hiter (rem+1) (5 - rem)
        rw [show (5 - rem)+(rem+1)=6 by omega] at this
        exact this
      omega
    rw [if_neg hpr,dif_pos hu_lt] at hchk
    have hcan:∀ w:Fin 6,C u=w.val →
        canPickC sh (listOfFn6 B) (prefixRev C u.val) u w=true:=by
      intro w hw
      have h1:okCEdge sh u w=true:=hv.c_edge u w hw
      have h2:¬ (w.val∈prefixRev C u.val):=by
        rw [mem_prefixRev_iff C u.val (by omega)]
        rintro ⟨i,hi,hci⟩
        have heq:=hv.c_inj i u (by omega) (hci.trans hw.symm)
        omega
      have h3:getF (listOfFn6 B) u.val≠w.val:=by
        rw [getF_listOfFn6];exact (hv.bc_disj u w hw).1
      have h4:getF (listOfFn6 B) w.val≠u.val:=by
        rw [getF_listOfFn6];exact (hv.bc_disj u w hw).2
      have h5:(if w.val < u.val then getF (prefixRev C u.val) (u.val - 1 - w.val) != u.val else true)=true:=by
        split_ifs with hlt
        · rw [getF_prefixRev C u w hlt,bne_iff_ne];exact hv.c_asym u w hw
        · rfl
      have h6:(let pu:=(shapePrev sh u).val;if pu < 6 then getF (listOfFn6 B) pu == w.val else true)=true:=by
        dsimp only;split_ifs with hpu
        · rw [getF_listOfFn6 B ⟨(shapePrev sh u).val,hpu⟩,beq_iff_eq]
          have hax:(sh.next ⟨(shapePrev sh u).val,hpu⟩).val=u.val :=
            (shapePrev_spec sh hA_inj ⟨(shapePrev sh u).val,hpu⟩ u).mp rfl
          exact hv.t2 ⟨(shapePrev sh u).val,hpu⟩ u w hax hw
        · rfl
      have h7:(let aw:=(sh.next w).val;if aw < 6 then getF (listOfFn6 B) u.val == aw else true)=true:=by
        dsimp only;split_ifs with haw
        · rw [getF_listOfFn6 B u,beq_iff_eq]
          exact hv.t4 u w ⟨(sh.next w).val,haw⟩ hw rfl
        · rfl
      have h8:(let bu:=getF (listOfFn6 B) u.val;if bu < 6 then (sh.next w).val == bu else true)=true:=by
        dsimp only;split_ifs with hbu
        · rw [getF_listOfFn6 B u] at hbu ⊢
          rw [beq_iff_eq]
          exact hv.t6 u w ⟨B u,hbu⟩ rfl hw
        · rfl
      have h9:((List.finRange 6).all fun x =>
          if getF (listOfFn6 B) x.val == w.val then (sh.next x).val == u.val else true)=true:=by
        rw [List.all_eq_true]
        intro x _
        rw [getF_listOfFn6 B x]
        split_ifs with hbx
        · rw [beq_iff_eq] at hbx ⊢
          exact hv.t3 x u w hbx hw
        · rfl
      have h2':(!decide (w.val∈prefixRev C u.val))=true:=by simp [h2]
      have h3':(getF (listOfFn6 B) u.val != w.val)=true:=bne_iff_ne.mpr h3
      have h4':(getF (listOfFn6 B) w.val != u.val)=true:=bne_iff_ne.mpr h4
      simp only [canPickC,h1,h2',h3',h4',h5,h6,h7,h8,h9,Bool.and_true]
    let pu:=(shapePrev sh u).val
    let f1:ℕ:=if pu < 6 then getF (listOfFn6 B) pu else 6
    let bu:=getF (listOfFn6 B) u.val
    let f2:ℕ:=if hbu:bu < 6 then (shapePrev sh ⟨bu,hbu⟩).val else 6
    have hf1_spec:f1 < 6 → C u=f1:=by
      intro hf1
      have hpu:pu < 6:=by
        by_contra h;simp [f1,h] at hf1
      have hBpu:B ⟨pu,hpu⟩=f1:=by
        dsimp [f1];rw [if_pos hpu,← getF_listOfFn6 B ⟨pu,hpu⟩]
      have hnext:(sh.next ⟨pu,hpu⟩).val=u.val :=
        (shapePrev_spec sh hA_inj ⟨pu,hpu⟩ u).mp rfl
      exact hv.t1 ⟨pu,hpu⟩ u ⟨f1,hf1⟩ hnext hBpu
    have hf2_spec:f2 < 6 → C u=f2:=by
      intro hf2
      have hbu:bu < 6:=by
        by_contra h;simp [f2,h] at hf2
      have hBu:B u=bu:=(getF_listOfFn6 B u).symm
      have hnext:(sh.next ⟨f2,hf2⟩).val=bu :=
        (shapePrev_spec sh hA_inj ⟨f2,hf2⟩ ⟨bu,hbu⟩).mp (by dsimp [f2];rw [dif_pos hbu])
      exact hv.t5 u ⟨f2,hf2⟩ ⟨bu,hbu⟩ hBu hnext
    have hnot_conf:¬ (f1 < 6∧f2 < 6∧f1≠f2):=by
      rintro ⟨h1,h2,hne⟩;exact hne ((hf1_spec h1).symm.trans (hf2_spec h2))
    have hcond_f:(decide (f1 < 6) && decide (f2 < 6) && (f1 != f2))=false:=by
      simp only [Bool.and_eq_false_iff,decide_eq_false_iff_not,bne_eq_false_iff_eq]
      by_cases h1:f1 < 6
      · by_cases h2:f2 < 6
        · right;by_contra hne;exact hnot_conf ⟨h1,h2,hne⟩
        · left;right;exact h2
      · left;left;exact h1
    change (if (decide (f1 < 6) && decide (f2 < 6) && (f1 != f2))=true then true
      else if hf:f1 < 6 then
        let w:Fin 6:=⟨f1,hf⟩
        if canPickC sh (listOfFn6 B) (prefixRev C u.val) u w then
          checkC sh (listOfFn6 B) rem (w.val :: prefixRev C u.val) (countBelow B 6)
            (countBelow C u.val+1)
        else true
      else if hf2:f2 < 6 then
        let w:Fin 6:=⟨f2,hf2⟩
        if canPickC sh (listOfFn6 B) (prefixRev C u.val) u w then
          checkC sh (listOfFn6 B) rem (w.val :: prefixRev C u.val) (countBelow B 6)
            (countBelow C u.val+1)
        else true
      else
        checkC sh (listOfFn6 B) rem (6 :: prefixRev C u.val) (countBelow B 6) (countBelow C u.val) &&
        (List.finRange 6).all fun w =>
          if canPickC sh (listOfFn6 B) (prefixRev C u.val) u w then
            checkC sh (listOfFn6 B) rem (w.val :: prefixRev C u.val) (countBelow B 6)
              (countBelow C u.val+1)
          else true)=true at hchk
    rw [hcond_f] at hchk
    simp only [Bool.false_eq_true,↓reduceIte] at hchk
    by_cases hf1:f1 < 6
    · rw [dif_pos hf1] at hchk
      have hCu:C u=f1:=hf1_spec hf1
      have hcp:=hcan ⟨f1,hf1⟩ hCu
      rw [if_pos hcp] at hchk
      have hstep_pr:prefixRev C (6 - rem)=f1 :: prefixRev C u.val:=by
        rw [hsucc,prefixRev_succ C u,hCu]
      have hstep_cnt:countBelow C (6 - rem)=countBelow C u.val+1:=by
        rw [hsucc,countBelow_succ C u,hCu,if_pos hf1]
      exact ih (by omega) (by rw [hstep_pr,hstep_cnt];exact hchk)
    · rw [dif_neg hf1] at hchk
      by_cases hf2:f2 < 6
      · rw [dif_pos hf2] at hchk
        have hCu:C u=f2:=hf2_spec hf2
        have hcp:=hcan ⟨f2,hf2⟩ hCu
        rw [if_pos hcp] at hchk
        have hstep_pr:prefixRev C (6 - rem)=f2 :: prefixRev C u.val:=by
          rw [hsucc,prefixRev_succ C u,hCu]
        have hstep_cnt:countBelow C (6 - rem)=countBelow C u.val+1:=by
          rw [hsucc,countBelow_succ C u,hCu,if_pos hf2]
        exact ih (by omega) (by rw [hstep_pr,hstep_cnt];exact hchk)
      · rw [dif_neg hf2,Bool.and_eq_true,List.all_eq_true] at hchk
        by_cases hCu6:C u < 6
        · let w:Fin 6:=⟨C u,hCu6⟩
          have hw_chk:=hchk.2 w (List.mem_finRange w)
          rw [if_pos (hcan w rfl)] at hw_chk
          have hstep_pr:prefixRev C (6 - rem)=w.val :: prefixRev C u.val:=by
            rw [hsucc,prefixRev_succ C u]
          have hstep_cnt:countBelow C (6 - rem)=countBelow C u.val+1:=by
            rw [hsucc,countBelow_succ C u,if_pos hCu6]
          exact ih (by omega) (by rw [hstep_pr,hstep_cnt];exact hw_chk)
        · have hCu_eq:C u=6:=by have:=hv.c_le6 u;omega
          have hstep_pr:prefixRev C (6 - rem)=6 :: prefixRev C u.val:=by
            rw [hsucc,prefixRev_succ C u,hCu_eq]
          have hstep_cnt:countBelow C (6 - rem)=countBelow C u.val:=by
            rw [hsucc,countBelow_succ C u,if_neg hCu6,add_zero]
          exact ih (by omega) (by rw [hstep_pr,hstep_cnt];exact hchk.1)
private theorem checkB_sound (sh:AShape)
    (hA_inj:∀ u₁ u₂:Fin 6,(sh.next u₁).val < 6 → sh.next u₁=sh.next u₂ → u₁=u₂)
    (B C:Fin 6 → ℕ) (hv:ValidABC sh B C) :
    ∀ rem:ℕ,rem ≤ 6 →
      checkB sh rem (prefixRev B (6 - rem)) (countBelow B (6 - rem))=true →
      countBelow B 6+countBelow C 6 ≤ sh.bound:=by
  intro rem
  induction rem with
  | zero =>
    intro _ hchk
    simp only [Nat.sub_zero,checkB,prefixRev_six,hv.b_full,↓reduceIte] at hchk
    exact checkC_sound sh hA_inj B C hv 6 le_rfl (by simpa [prefixRev,countBelow] using hchk)
  | succ rem ih =>
    intro hrem hchk
    have hu_lt:5 - rem < 6:=by omega
    have hu_eq:6 - (rem+1)=5 - rem:=by omega
    have hsucc:6 - rem=(5 - rem)+1:=by omega
    let u:Fin 6:=⟨5 - rem,hu_lt⟩
    rw [hu_eq] at hchk
    simp only [checkB,dif_pos hu_lt] at hchk
    rw [Bool.and_eq_true,List.all_eq_true] at hchk
    by_cases hBu6:B u < 6
    · let w:Fin 6:=⟨B u,hBu6⟩
      have hw_chk:=hchk.2 w (List.mem_finRange w)
      have h1:okBEdge sh u w=true:=hv.b_edge u w rfl
      have h2:¬ (w.val∈prefixRev B u.val):=by
        rw [mem_prefixRev_iff B u.val (by omega)]
        rintro ⟨i,hi,hbi⟩
        have heq:=hv.b_inj i u (by omega) hbi
        omega
      have h3:(if w.val < u.val then getF (prefixRev B u.val) (u.val - 1 - w.val) != u.val else true)=true:=by
        split_ifs with hlt
        · rw [getF_prefixRev B u w hlt,bne_iff_ne];exact hv.b_asym u w rfl
        · rfl
      have h2':(!decide (w.val∈prefixRev B u.val))=true:=by simp [h2]
      have hcond:(okBEdge sh u w && !decide (w.val∈prefixRev B u.val) &&
          (if w.val < u.val then getF (prefixRev B u.val) (u.val - 1 - w.val) != u.val else true))=true:=by
        rw [h1,h2',h3];rfl
      change (if (okBEdge sh u w && !decide (w.val∈prefixRev B u.val) &&
          (if w.val < u.val then getF (prefixRev B u.val) (u.val - 1 - w.val) != u.val else true))=true
          then checkB sh rem (w.val :: prefixRev B u.val) (countBelow B u.val+1) else true)=true at hw_chk
      rw [if_pos hcond] at hw_chk
      have hstep_pr:prefixRev B (6 - rem)=w.val :: prefixRev B u.val:=by
        rw [hsucc,prefixRev_succ B u]
      have hstep_cnt:countBelow B (6 - rem)=countBelow B u.val+1:=by
        rw [hsucc,countBelow_succ B u,if_pos hBu6]
      exact ih (by omega) (by rw [hstep_pr,hstep_cnt];exact hw_chk)
    · have hBu_eq:B u=6:=by have:=hv.b_le6 u;omega
      have hstep_pr:prefixRev B (6 - rem)=6 :: prefixRev B u.val:=by
        rw [hsucc,prefixRev_succ B u,hBu_eq]
      have hstep_cnt:countBelow B (6 - rem)=countBelow B u.val:=by
        rw [hsucc,countBelow_succ B u,if_neg hBu6,add_zero]
      exact ih (by omega) (by rw [hstep_pr,hstep_cnt];exact hchk.1)
private def pathOf (nextA:Fin 6 → Option (Fin 6)):ℕ → Fin 6 → List (Fin 6)
  | 0,_=>[]
  | k+1,x=>x :: match nextA x with | none=>[] | some y=>pathOf nextA k y
set_option maxHeartbeats 800000 in
private theorem exists_perm_to_shape (nextA:Fin 6 → Option (Fin 6))
    (hinj:∀ u₁ u₂ v,nextA u₁=some v → nextA u₂=some v → u₁=u₂)
    (hacyc:∀ x:Fin 6,∀ k:ℕ,1 ≤ k → k ≤ 6 →
      ((fun o=>o.bind nextA)^[k]) (some x)≠some x)
    (hge3:3 ≤ ((univ:Finset (Fin 6)).filter fun i=>(nextA i).isSome).card) :
    ∃ (sh:AShape) (σ:Equiv.Perm (Fin 6)),
      (sh=shape6∨sh=shape51∨sh=shape42∨sh=shape33 ∨
       sh=shape411∨sh=shape321∨sh=shape222) ∧
      (∀ i j:Fin 6,(sh.next i).val=j.val↔nextA (σ i)=some (σ j)) ∧
      ((univ:Finset (Fin 6)).filter fun i=>(nextA i).isSome).card * 2+sh.bound=14:=by
  classical
  let starts:Finset (Fin 6):=univ.filter fun i=>∀ j,nextA j≠some i
  have hstarts_card:starts.card+((univ:Finset (Fin 6)).filter fun i=>(nextA i).isSome).card=6:=by
    let hasPrev:Finset (Fin 6):=univ.filter fun i=>∃ j,nextA j=some i
    let hasNext:Finset (Fin 6):=univ.filter fun i=>(nextA i).isSome
    have hdisj:Disjoint starts hasPrev:=by
      rw [Finset.disjoint_left];intro i h1 h2
      obtain ⟨j,hj⟩:=(mem_filter.mp h2).2
      exact (mem_filter.mp h1).2 j hj
    have hunion:starts ∪ hasPrev=univ:=by
      ext i;simp only [starts,hasPrev,mem_union,mem_filter,mem_univ,true_and,iff_true]
      by_cases h:∃ j,nextA j=some i
      · exact Or.inr h
      · push Not at h;exact Or.inl h
    have hbij:hasPrev.card=hasNext.card:=by
      refine Finset.card_bij (fun i hi=>((mem_filter.mp hi).2).choose) ?_ ?_ ?_
      · intro i hi
        have hspec:=((mem_filter.mp hi).2).choose_spec
        exact mem_filter.mpr ⟨mem_univ _,by simp [hspec]⟩
      · intro i₁ hi₁ i₂ hi₂ h
        have h1:=((mem_filter.mp hi₁).2).choose_spec
        have h2:=((mem_filter.mp hi₂).2).choose_spec
        rw [h] at h1
        exact Option.some.inj (h1.symm.trans h2)
      · intro j hj
        have hsome:=(mem_filter.mp hj).2
        obtain ⟨i,hi⟩:=Option.isSome_iff_exists.mp hsome
        have hi_mem:i∈hasPrev:=mem_filter.mpr ⟨mem_univ _,⟨j,hi⟩⟩
        refine ⟨i,hi_mem,hinj _ _ _ ((mem_filter.mp hi_mem).2).choose_spec hi⟩
    rw [← hbij,← card_union_of_disjoint hdisj,hunion,card_univ,Fintype.card_fin]
  let step:Option (Fin 6) → Option (Fin 6):=fun o=>o.bind nextA
  have hstep_none:∀ k,(step^[k]) none=none:=by
    intro k;induction k with
    | zero=>rfl
    | succ k ih=>rw [Function.iterate_succ_apply',ih];rfl
  have hstep_stop:∀ x:Fin 6,(step^[6]) (some x)=none:=by
    intro x
    by_contra hne
    have hvalid:∀ k:Fin 7,((step^[k.val]) (some x)).isSome:=by
      intro k
      by_contra hno
      have hnone:(step^[k.val]) (some x)=none:=Option.not_isSome_iff_eq_none.mp hno
      have h6:(step^[6]) (some x)=none:=by
        have h6eq:(step^[6]) (some x)=(step^[(6 - k.val)+k.val]) (some x) :=
          congrArg (fun n=>(step^[n]) (some x)) (by have:=k.isLt;omega)
        rw [h6eq,Function.iterate_add_apply,hnone,hstep_none]
      exact hne h6
    let g:Fin 7 → Fin 6:=fun k=>((step^[k.val]) (some x)).get (hvalid k)
    have hnotinj:¬ Function.Injective g:=by
      intro hinjg
      have:=Fintype.card_le_of_injective g hinjg
      simp at this
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨i,j,hij,hneij⟩:=hnotinj
    have hcyc_of_lt:∀ i j:Fin 7,g i=g j → i < j → False:=by
      intro i j hij hlt
      have hgi:(step^[i.val]) (some x)=some (g i):=(Option.some_get _).symm
      have hgj:(step^[j.val]) (some x)=some (g j):=(Option.some_get _).symm
      have hcyc:(step^[j.val - i.val]) (some (g i))=some (g i):=by
        calc
          (step^[j.val - i.val]) (some (g i))=(step^[j.val - i.val]) ((step^[i.val]) (some x)):=by
            rw [hgi]
          _=(step^[j.val]) (some x):=by
            rw [← Function.iterate_add_apply,Nat.sub_add_cancel hlt.le]
          _=some (g j):=hgj
          _=some (g i):=by rw [hij]
      exact hacyc (g i) (j.val - i.val) (by omega) (by have:=j.isLt;omega) hcyc
    rcases lt_or_gt_of_ne hneij with hlt | hlt
    · exact hcyc_of_lt i j hij hlt
    · exact hcyc_of_lt j i hij.symm hlt
  have hpath_mem:∀ (k:ℕ) (s x:Fin 6),
      x∈pathOf nextA k s↔∃ m < k,(step^[m]) (some s)=some x:=by
    intro k
    induction k with
    | zero=>intro s x;simp [pathOf]
    | succ k ih =>
      intro s x
      simp only [pathOf,List.mem_cons]
      cases hns:nextA s with
      | none =>
        simp only [List.not_mem_nil,or_false]
        constructor
        · rintro rfl;exact ⟨0,Nat.succ_pos _,rfl⟩
        · rintro ⟨m,_,hm⟩
          cases m with
          | zero=>exact (Option.some.inj hm).symm
          | succ m =>
            rw [Function.iterate_succ_apply] at hm
            change (step^[m]) (nextA s)=some x at hm
            rw [hns,hstep_none] at hm
            simp at hm
      | some y =>
        rw [ih y x]
        constructor
        · rintro (rfl | ⟨m,hm,hsm⟩)
          · exact ⟨0,Nat.succ_pos _,rfl⟩
          · refine ⟨m+1,by omega,?_⟩
            rw [Function.iterate_succ_apply];change (step^[m]) (nextA s)=some x;rwa [hns]
        · rintro ⟨m,hm,hsm⟩
          cases m with
          | zero=>exact Or.inl (Option.some.inj hsm).symm
          | succ m =>
            right
            rw [Function.iterate_succ_apply] at hsm
            change (step^[m]) (nextA s)=some x at hsm
            rw [hns] at hsm
            exact ⟨m,by omega,hsm⟩
  have hpath_len:∀ k s,(pathOf nextA k s).length ≤ k:=by
    intro k;induction k with
    | zero=>intro s;simp [pathOf]
    | succ k ih =>
      intro s;simp only [pathOf,List.length_cons]
      cases hns:nextA s with
      | none=>simp
      | some y=>dsimp only;have:=ih y;omega
  have hpath_nodup:∀ k s,k ≤ 6 → (pathOf nextA k s).Nodup:=by
    intro k
    induction k with
    | zero=>intro s _;simp [pathOf]
    | succ k ih =>
      intro s hk
      simp only [pathOf]
      cases hns:nextA s with
      | none=>simp
      | some y =>
        rw [List.nodup_cons]
        refine ⟨?_,ih y (by omega)⟩
        intro hs_in
        obtain ⟨m,hm,hsm⟩:=(hpath_mem k y s).mp hs_in
        have hcyc:(step^[m+1]) (some s)=some s:=by
          rw [Function.iterate_succ_apply];change (step^[m]) (nextA s)=some s;rwa [hns]
        exact hacyc s (m+1) (by omega) (by omega) hcyc
  have hpath_get:∀ (k:ℕ) (s:Fin 6) (m:ℕ) (hm:m < (pathOf nextA k s).length),
      (step^[m]) (some s)=some ((pathOf nextA k s)[m]):=by
    intro k
    induction k with
    | zero=>intro s m hm;simp [pathOf] at hm
    | succ k ih =>
      intro s m hm
      cases m with
      | zero=>simp [pathOf]
      | succ m =>
        have hstep:∀ (opt:Option (Fin 6)),nextA s=opt →
            let l:List (Fin 6):=s :: match opt with | none=>[] | some y=>pathOf nextA k y
            ∀ hm':m+1 < l.length,
            (step^[m+1]) (some s)=some (l[m+1]'hm'):=by
          rintro (_ | y) hns
          · dsimp only;intro hm';simp at hm'
          · dsimp only;intro hm'
            simp only [List.length_cons,Nat.add_lt_add_iff_right] at hm'
            rw [Function.iterate_succ_apply]
            change (step^[m]) (nextA s)=_
            rw [hns]
            exact ih y m hm'
        exact hstep (nextA s) rfl hm
  have hpath_next:∀ (k:ℕ) (s:Fin 6) (m:ℕ) (hm:m+1 < (pathOf nextA k s).length),
      nextA ((pathOf nextA k s)[m])=some ((pathOf nextA k s)[m+1]):=by
    intro k s m hm
    have h1:=hpath_get k s m (by omega)
    have h2:=hpath_get k s (m+1) hm
    rw [Function.iterate_succ_apply',h1] at h2
    exact h2
  have hpath_end:∀ (s:Fin 6) (m:ℕ) (hm:m < (pathOf nextA 6 s).length),
      m+1=(pathOf nextA 6 s).length → nextA ((pathOf nextA 6 s)[m]'hm)=none:=by
    intro s m hm hm1
    by_cases h6:(pathOf nextA 6 s).length=6
    · have hm5:m=5:=by omega
      subst hm5
      have hget:=hpath_get 6 s 5 hm
      have hst:step ((step^[5]) (some s))=none:=by
        simpa only [Function.iterate_succ_apply'] using hstep_stop s
      simpa [hget,step] using hst
    · have hlt6:(pathOf nextA 6 s).length < 6:=by have:=hpath_len 6 s;omega
      have hlast_none:∀ (k:ℕ) (s:Fin 6) (m:ℕ) (hm:m < (pathOf nextA k s).length),
          (pathOf nextA k s).length < k → m+1=(pathOf nextA k s).length →
          nextA ((pathOf nextA k s)[m]'hm)=none:=by
        intro k
        induction k with
        | zero=>intro s m hm;simp [pathOf] at hm
        | succ k ih =>
          intro s m hm hlt hm1
          have hstep:∀ (opt:Option (Fin 6)),nextA s=opt →
              let l:List (Fin 6):=s :: match opt with | none=>[] | some y=>pathOf nextA k y
              ∀ hm':m < l.length,l.length < k+1 → m+1=l.length →
              nextA (l[m]'hm')=none:=by
            rintro (_ | y) hns
            · dsimp only;intro hm' _ hm1'
              have hm0:m=0:=by simp at hm1';omega
              subst hm0;simpa using hns
            · dsimp only;intro hm' hlt' hm1'
              simp only [List.length_cons] at hm' hlt' hm1'
              cases m with
              | zero =>
                cases k with
                | zero=>omega
                | succ k'=>simp [pathOf] at hm1'
              | succ m' =>
                exact ih y m' (by omega) (by omega) (by omega)
          exact hstep (nextA s) rfl hm hlt hm1
      exact hlast_none 6 s m hm hlt6 hm1
  have hreach_start:∀ x:Fin 6,∃ s∈starts,x∈pathOf nextA 6 s:=by
    let prev:Fin 6 → Option (Fin 6):=fun i =>
      if h:∃ j,nextA j=some i then some h.choose else none
    have hprev_spec:∀ i j,prev i=some j → nextA j=some i:=by
      intro i j h
      by_cases hex:∃ k,nextA k=some i
      · simp only [prev,dif_pos hex,Option.some.injEq] at h
        rw [← h];exact hex.choose_spec
      · simp [prev,hex] at h
    have hprev_none:∀ i,prev i=none → i∈starts:=by
      intro i h
      by_cases hex:∃ k,nextA k=some i
      · simp [prev,hex] at h
      · push Not at hex;exact mem_filter.mpr ⟨mem_univ _,hex⟩
    have hwalk:∀ (m:ℕ) (x:Fin 6),
        (∃ s∈starts,∃ k ≤ m,(step^[k]) (some s)=some x) ∨
        (∃ y:Fin 6,(step^[m]) (some y)=some x):=by
      intro m
      induction m with
      | zero=>intro x;exact Or.inr ⟨x,rfl⟩
      | succ m ih =>
        intro x
        rcases ih x with ⟨s,hs,k,hk,hsk⟩ | ⟨y,hy⟩
        · exact Or.inl ⟨s,hs,k,by omega,hsk⟩
        · cases hp:prev y with
          | none=>exact Or.inl ⟨y,hprev_none y hp,m,by omega,hy⟩
          | some z =>
            right
            refine ⟨z,?_⟩
            rw [Function.iterate_succ_apply]
            change (step^[m]) (nextA z)=some x
            rw [hprev_spec y z hp];exact hy
    intro x
    rcases hwalk 6 x with ⟨s,hs,k,hk,hsk⟩ | ⟨y,hy⟩
    · have hk6:k < 6:=by
        by_contra hge
        have hk':k=6:=by omega
        rw [hk',hstep_stop s] at hsk;simp at hsk
      exact ⟨s,hs,(hpath_mem 6 s x).mpr ⟨k,hk6,hsk⟩⟩
    · rw [hstep_stop y] at hy;simp at hy
  have hpath_disj:∀ s₁∈starts,∀ s₂∈starts,s₁≠s₂ →
      ∀ x,x∈pathOf nextA 6 s₁ → x∉pathOf nextA 6 s₂:=by
    intro s₁ hs₁ s₂ hs₂ hne x hx1 hx2
    obtain ⟨m₁,_,hm₁⟩:=(hpath_mem 6 s₁ x).mp hx1
    obtain ⟨m₂,_,hm₂⟩:=(hpath_mem 6 s₂ x).mp hx2
    have hback:∀ (a b:ℕ) (u v:Fin 6),u∈starts → v∈starts →
        (step^[a]) (some u)=(step^[b]) (some v) → ((step^[a]) (some u)).isSome → u=v:=by
      intro a
      induction a with
      | zero =>
        intro b u v hu hv heq _
        cases b with
        | zero=>exact Option.some.inj heq
        | succ b =>
          rw [Function.iterate_succ_apply'] at heq
          cases hprev:(step^[b]) (some v) with
          | none=>rw [hprev] at heq;simp [step] at heq
          | some w =>
            rw [hprev] at heq
            exact ((mem_filter.mp hu).2 w heq.symm).elim
      | succ a iha =>
        intro b u v hu hv heq hsome
        cases b with
        | zero =>
          rw [Function.iterate_succ_apply'] at heq
          cases hprev:(step^[a]) (some u) with
          | none=>rw [hprev] at heq;simp [step] at heq
          | some w =>
            rw [hprev] at heq
            exact ((mem_filter.mp hv).2 w heq).elim
        | succ b =>
          rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at heq
          rw [Function.iterate_succ_apply'] at hsome
          cases hu':(step^[a]) (some u) with
          | none=>rw [hu'] at hsome;simp [step] at hsome
          | some wu =>
            cases hv':(step^[b]) (some v) with
            | none =>
              rw [hu',hv'] at heq;rw [hu'] at hsome
              simp [step] at heq hsome;rw [heq] at hsome;simp at hsome
            | some wv =>
              rw [hu',hv'] at heq;rw [hu'] at hsome
              have hres:=Option.isSome_iff_exists.mp hsome
              obtain ⟨z,hz⟩:=hres
              have hw:wu=wv:=hinj wu wv z hz (heq.symm.trans hz)
              exact iha b u v hu hv (by rw [hu',hv',hw]) (by simp [hu'])
    exact hne (hback m₁ m₂ s₁ s₂ hs₁ hs₂ (hm₁.trans hm₂.symm) (by simp [hm₁]))
  let L (s:Fin 6):List (Fin 6):=pathOf nextA 6 s
  have hL_pos (s:Fin 6):1 ≤ (L s).length:=by simp [L,pathOf]
  have build_from_list:∀ (ss:List (Fin 6)),
      ss.Nodup → (∀ s,s∈ss↔s∈starts) →
      let big:=ss.flatMap L
      big.length=6∧big.Nodup:=by
    intro ss hnd hmem_ss
    have hbig_nd:(ss.flatMap L).Nodup:=by
      rw [List.nodup_flatMap]
      refine ⟨fun s _=>hpath_nodup 6 s le_rfl,?_⟩
      exact hnd.imp_of_mem fun {s₁ s₂} hs₁ hs₂ hne=>List.disjoint_left.mpr fun x hx1 hx2 =>
        hpath_disj s₁ ((hmem_ss s₁).mp hs₁) s₂ ((hmem_ss s₂).mp hs₂) hne x hx1 hx2
    have hbig_all:∀ x:Fin 6,x∈ss.flatMap L:=by
      intro x
      obtain ⟨s,hs,hxs⟩:=hreach_start x
      exact List.mem_flatMap.mpr ⟨s,(hmem_ss s).mpr hs,hxs⟩
    have hto:(ss.flatMap L).toFinset=univ:=by ext x;simp [hbig_all x]
    have hlen:(ss.flatMap L).length=6:=by
      rw [← List.toFinset_card_of_nodup hbig_nd,hto,card_univ,Fintype.card_fin]
    exact ⟨hlen,hbig_nd⟩
  have mk_perm_of_list:∀ (big:List (Fin 6)) (hlen:big.length=6) (hnd:big.Nodup),
      ∃ σ:Equiv.Perm (Fin 6),∀ i:Fin 6,σ i=big[i.val]'(by omega):=by
    intro big hlen hnd
    let f:Fin 6 → Fin 6:=fun i=>big[i.val]'(by omega)
    have hf:Function.Injective f:=fun i j h =>
      Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)
    exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,rfl⟩),
      fun _=>rfl⟩
  have hstarts_pos:0 < starts.card:=by
    obtain ⟨s,hs,_⟩:=hreach_start 0
    exact Finset.card_pos.mpr ⟨s,hs⟩
  have hstarts_cases:starts.card=1∨starts.card=2∨starts.card=3:=by omega
  rcases hstarts_cases with h1 | h2 | h3
  · obtain ⟨s0,hs0⟩:=Finset.card_eq_one.mp h1
    have hss:∀ s,s∈[s0]↔s∈starts:=by intro s;simp [hs0]
    obtain ⟨hlen,hnd⟩:=build_from_list [s0] (by simp) hss
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at hlen hnd
    have hlen':(pathOf nextA 6 s0).length=6:=hlen
    obtain ⟨σ,hσ⟩:=mk_perm_of_list (L s0) hlen hnd
    refine ⟨shape6,σ,Or.inl rfl,?_,by dsimp [shape6];omega⟩
    intro i j
    rw [hσ i,hσ j]
    constructor
    · intro h
      have hij:i.val+1=j.val:=by fin_cases i <;> fin_cases j <;> simp [shape6] at h ⊢
      have hget:(L s0)[j.val]'(by omega)=(L s0)[i.val+1]'(by omega):=by
        congr 1;exact hij.symm
      rw [hget]
      exact hpath_next 6 s0 i.val (by omega)
    · intro h
      by_cases hi5:i.val=5
      · have hend:=hpath_end s0 i.val (by omega) (by omega)
        change nextA ((pathOf nextA 6 s0)[i.val]'(by omega))=_ at h
        rw [hend] at h;simp at h
      · have hne:=hpath_next 6 s0 i.val (by omega)
        have hget:(L s0)[j.val]'(by omega)=(L s0)[i.val+1]'(by omega) :=
          Option.some.inj (h.symm.trans hne)
        have hij:j.val=i.val+1:=(List.Nodup.getElem_inj_iff hnd).mp hget
        fin_cases i <;> fin_cases j <;> simp [shape6] at hij ⊢
  · obtain ⟨s0,s1,hne,hs01⟩:=Finset.card_eq_two.mp h2
    let p0:=if (L s1).length ≤ (L s0).length then s0 else s1
    let p1:=if (L s1).length ≤ (L s0).length then s1 else s0
    have hp_ne:p0≠p1:=by dsimp [p0,p1];split_ifs <;> [exact hne;exact hne.symm]
    have hp_ge:(L p1).length ≤ (L p0).length:=by dsimp [p0,p1];split_ifs with h <;> omega
    have hss:∀ s,s∈[p0,p1]↔s∈starts:=by
      intro s;dsimp [p0,p1];split_ifs <;> simp [hs01,or_comm]
    obtain ⟨hlen,hnd⟩:=build_from_list [p0,p1] (by simp [hp_ne]) hss
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append] at hlen hnd
    obtain ⟨σ,hσ⟩:=mk_perm_of_list (L p0 ++ L p1) (by simpa [List.length_append] using hlen) hnd
    have hpos0:=hL_pos p0;have hpos1:=hL_pos p1
    have hlen_p0:(pathOf nextA 6 p0).length=(L p0).length:=rfl
    have hlen_p1:(pathOf nextA 6 p1).length=(L p1).length:=rfl
    have hnext_at (i:Fin 6) :
        nextA (σ i) =
          if h:i.val+1 < (L p0).length then some (σ ⟨i.val+1,by omega⟩)
          else if i.val+1=(L p0).length then none
          else if h2:i.val+1 < 6 then some (σ ⟨i.val+1,h2⟩)
          else none:=by
      rw [hσ i]
      by_cases hlt0:i.val+1 < (L p0).length
      · rw [dif_pos hlt0,hσ ⟨i.val+1,by omega⟩]
        dsimp only
        rw [List.getElem_append_left (by omega),List.getElem_append_left hlt0]
        exact hpath_next 6 p0 i.val hlt0
      · rw [dif_neg hlt0]
        by_cases heq0:i.val+1=(L p0).length
        · rw [if_pos heq0,List.getElem_append_left (by omega)]
          exact hpath_end p0 i.val (by omega) heq0
        · rw [if_neg heq0]
          by_cases hlt6:i.val+1 < 6
          · rw [dif_pos hlt6,hσ ⟨i.val+1,hlt6⟩]
            dsimp only
            rw [List.getElem_append_right (by omega),List.getElem_append_right (by omega)]
            have hstep:=hpath_next 6 p1 (i.val - (L p0).length) (by rw [hlen_p1];omega)
            have heq1:i.val - (L p0).length+1=i.val+1 - (L p0).length:=by omega
            simpa [L,heq1] using hstep
          · rw [dif_neg hlt6,List.getElem_append_right (by omega)]
            exact hpath_end p1 (i.val - (L p0).length) (by rw [hlen_p1];omega) (by rw [hlen_p1];omega)
    rcases (show (L p0).length=5∨(L p0).length=4∨(L p0).length=3 by omega) with hl5 | hl4 | hl3
    · refine ⟨shape51,σ,Or.inr (Or.inl rfl),?_,by dsimp [shape51];omega⟩
      intro i j;rw [hnext_at i]
      fin_cases i <;> fin_cases j <;> simp [shape51,hl5,σ.injective.eq_iff]
    · refine ⟨shape42,σ,Or.inr (Or.inr (Or.inl rfl)),?_,by dsimp [shape42];omega⟩
      intro i j;rw [hnext_at i]
      fin_cases i <;> fin_cases j <;> simp [shape42,hl4,σ.injective.eq_iff]
    · refine ⟨shape33,σ,Or.inr (Or.inr (Or.inr (Or.inl rfl))),?_,by dsimp [shape33];omega⟩
      intro i j;rw [hnext_at i]
      fin_cases i <;> fin_cases j <;> simp [shape33,hl3,σ.injective.eq_iff]
  · obtain ⟨s0,s1,s2,h01,h02,h12,hs012⟩:=Finset.card_eq_three.mp h3
    let a0:=if (L s1).length ≤ (L s0).length then s0 else s1
    let a1:=if (L s1).length ≤ (L s0).length then s1 else s0
    let b0:=if (L s2).length ≤ (L a0).length then a0 else s2
    let b1:=if (L s2).length ≤ (L a0).length then s2 else a0
    let p0:=b0
    let p1:=if (L b1).length ≤ (L a1).length then a1 else b1
    let p2:=if (L b1).length ≤ (L a1).length then b1 else a1
    have hperm:[p0,p1,p2].Perm [s0,s1,s2]:=by
      have h1:[a0,a1,s2].Perm [s0,s1,s2]:=by
        dsimp [a0,a1];split_ifs
        · exact List.Perm.refl _
        · exact List.Perm.swap s0 s1 [s2]
      have h2:[b0,a1,b1].Perm [a0,a1,s2]:=by
        dsimp [b0,b1];split_ifs
        · exact List.Perm.refl _
        · exact (List.Perm.swap a1 s2 [a0]).trans
            ((List.Perm.cons a1 (List.Perm.swap a0 s2 [])).trans (List.Perm.swap a0 a1 [s2]))
      have h3:[p0,p1,p2].Perm [b0,a1,b1]:=by
        dsimp [p0,p1,p2];split_ifs
        · exact List.Perm.refl _
        · exact List.Perm.cons b0 (List.Perm.swap a1 b1 [])
      exact h3.trans (h2.trans h1)
    have hnd3:[p0,p1,p2].Nodup :=
      hperm.nodup_iff.mpr (by simp [h01,h02,h12])
    have hss:∀ s,s∈[p0,p1,p2]↔s∈starts:=fun s=>by
      rw [hperm.mem_iff];simp [hs012]
    have hge01:(L p1).length ≤ (L p0).length:=by
      dsimp [p0,p1,b0,b1,a0,a1];split_ifs <;> omega
    have hge12:(L p2).length ≤ (L p1).length:=by
      dsimp [p1,p2,b0,b1,a0,a1];split_ifs <;> omega
    obtain ⟨hlen,hnd⟩:=build_from_list [p0,p1,p2] hnd3 hss
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append] at hlen hnd
    have hlen_big:(L p0 ++ (L p1 ++ L p2)).length=6:=by
      simpa [List.length_append,Nat.add_assoc] using hlen
    obtain ⟨σ,hσ⟩:=mk_perm_of_list (L p0 ++ (L p1 ++ L p2)) hlen_big hnd
    have hpos0:=hL_pos p0;have hpos1:=hL_pos p1;have hpos2:=hL_pos p2
    have hlen_p0:(pathOf nextA 6 p0).length=(L p0).length:=rfl
    have hlen_p1:(pathOf nextA 6 p1).length=(L p1).length:=rfl
    have hlen_p2:(pathOf nextA 6 p2).length=(L p2).length:=rfl
    have hnext_at (i:Fin 6) :
        nextA (σ i) =
          if h:i.val+1 < (L p0).length then some (σ ⟨i.val+1,by omega⟩)
          else if i.val+1=(L p0).length then none
          else if h2:i.val+1 < (L p0).length+(L p1).length then some (σ ⟨i.val+1,by omega⟩)
          else if i.val+1=(L p0).length+(L p1).length then none
          else if h3:i.val+1 < 6 then some (σ ⟨i.val+1,h3⟩)
          else none:=by
      rw [hσ i]
      by_cases hlt0:i.val+1 < (L p0).length
      · rw [dif_pos hlt0,hσ ⟨i.val+1,by omega⟩]
        dsimp only
        rw [List.getElem_append_left (by omega),List.getElem_append_left hlt0]
        exact hpath_next 6 p0 i.val hlt0
      · rw [dif_neg hlt0]
        by_cases heq0:i.val+1=(L p0).length
        · rw [if_pos heq0,List.getElem_append_left (by omega)]
          exact hpath_end p0 i.val (by omega) heq0
        · rw [if_neg heq0]
          by_cases hlt1:i.val+1 < (L p0).length+(L p1).length
          · rw [dif_pos hlt1,hσ ⟨i.val+1,by omega⟩]
            dsimp only
            rw [List.getElem_append_right (by omega:(L p0).length ≤ i.val),
              List.getElem_append_left (by omega:i.val - (L p0).length < (L p1).length),
              List.getElem_append_right (by omega:(L p0).length ≤ i.val+1),
              List.getElem_append_left (by omega:i.val+1 - (L p0).length < (L p1).length)]
            have hstep:=hpath_next 6 p1 (i.val - (L p0).length) (by rw [hlen_p1];omega)
            have heq1:i.val - (L p0).length+1=i.val+1 - (L p0).length:=by omega
            simpa [L,heq1] using hstep
          · rw [dif_neg hlt1]
            by_cases heq1:i.val+1=(L p0).length+(L p1).length
            · rw [if_pos heq1,List.getElem_append_right (by omega),List.getElem_append_left (by omega)]
              exact hpath_end p1 (i.val - (L p0).length) (by rw [hlen_p1];omega) (by rw [hlen_p1];omega)
            · rw [if_neg heq1]
              by_cases hlt6:i.val+1 < 6
              · rw [dif_pos hlt6,hσ ⟨i.val+1,hlt6⟩]
                dsimp only
                rw [List.getElem_append_right (by omega),List.getElem_append_right (by omega),
                  List.getElem_append_right (by omega),List.getElem_append_right (by omega)]
                have hstep:=hpath_next 6 p2 (i.val - (L p0).length - (L p1).length) (by rw [hlen_p2];omega)
                have heq2:i.val - (L p0).length - (L p1).length+1 =
                    i.val+1 - (L p0).length - (L p1).length:=by omega
                simpa [L,heq2] using hstep
              · rw [dif_neg hlt6,List.getElem_append_right (by omega),List.getElem_append_right (by omega)]
                exact hpath_end p2 (i.val - (L p0).length - (L p1).length) (by rw [hlen_p2];omega)
                  (by rw [hlen_p2];omega)
    rcases (show ((L p0).length=4∧(L p1).length=1) ∨
        ((L p0).length=3∧(L p1).length=2) ∨
        ((L p0).length=2∧(L p1).length=2) by omega) with ⟨h0,h1⟩ | ⟨h0,h1⟩ | ⟨h0,h1⟩
    · refine ⟨shape411,σ,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),?_,by dsimp [shape411];omega⟩
      intro i j;rw [hnext_at i]
      fin_cases i <;> fin_cases j <;> simp [shape411,h0,h1,σ.injective.eq_iff]
    · refine ⟨shape321,σ,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),?_,by dsimp [shape321];omega⟩
      intro i j;rw [hnext_at i]
      fin_cases i <;> fin_cases j <;> simp [shape321,h0,h1,σ.injective.eq_iff]
    · refine ⟨shape222,σ,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),?_,by dsimp [shape222];omega⟩
      intro i j;rw [hnext_at i]
      fin_cases i <;> fin_cases j <;> simp [shape222,h0,h1,σ.injective.eq_iff]
private theorem exists_perm_six_large_order {G:Type*} [CommGroup G] [Finite G]
    (hsmall:∀ g:G,orderOf g∉Icc 2 7) (a:Fin 6 → G) (ha:Function.Injective a)
    (hlarge:∀ i,35 < orderOf (a i)) :
    ∃ σ:Equiv.Perm (Fin 6),Function.Injective (fun i:Fin 6=>a (σ i)^(i.val+1)):=by
  classical
  have hpow2_inj:=pow_injective_of_coprime hsmall (k:=2) (by decide) (by decide)
  have hpow3_inj:=pow_injective_of_coprime hsmall (k:=3) (by decide) (by decide)
  have hrel (i:Fin 6) (p q:ℕ) (hpq:p≠q)
      (hmem:(if p < q then q - p else p - q)∈smallRelList)
      (heq:a i^p=a i^q):False:=by
    have hm:=pow_eq_pow_iff_modEq.mp heq
    have h2:=order_coprime_seven hsmall (a i) (u:=2) (by decide) (by decide)
    have h3:=order_coprime_seven hsmall (a i) (u:=3) (by decide) (by decide)
    have h5:=order_coprime_seven hsmall (a i) (u:=5) (by decide) (by decide)
    have h7:=order_coprime_seven hsmall (a i) (u:=7) (by decide) (by decide)
    split_ifs at hmem with hlt
    · exact no_dvd_small_rel (hlarge i) h2 h3 h5 h7 hmem hm.dvd'
    · exact no_dvd_small_rel (hlarge i) h2 h3 h5 h7 hmem hm.symm.dvd'
  let hasA (i:Fin 6):Prop:=∃ j,a i^2=a j
  let hasB (i:Fin 6):Prop:=∃ j,a i^3=a j
  let hasC (i:Fin 6):Prop:=∃ j,a i^3=a j^2
  let cntA:ℕ:=((univ:Finset (Fin 6)).filter hasA).card
  let cntB:ℕ:=((univ:Finset (Fin 6)).filter hasB).card
  let cntC:ℕ:=((univ:Finset (Fin 6)).filter hasC).card
  let slots (p:Fin 6 × Fin 6):Finset (Fin 6 × Fin 6) :=
    univ.filter fun q=>q.1≠q.2∧a p.1^(q.1.val+1)=a p.2^(q.2.val+1)
  let incPairs:Finset (Fin 6 × Fin 6):=univ.filter fun p=>p.1 < p.2
  have hsum_le:∑ p∈incPairs,(slots p).card ≤ 15+2 * cntA+cntB+cntC:=by
    let pA:Finset (Fin 6 × Fin 6):=incPairs.filter fun p=>a p.1^2=a p.2∨a p.2^2=a p.1
    let pB:Finset (Fin 6 × Fin 6):=incPairs.filter fun p=>a p.1^3=a p.2∨a p.2^3=a p.1
    let pC:Finset (Fin 6 × Fin 6):=incPairs.filter fun p =>
      a p.1^3=a p.2^2∨a p.2^3=a p.1^2
    have hpt (p:Fin 6 × Fin 6) (hp:p∈incPairs) :
        (slots p).card ≤ 1+(if p∈pA then 2 else 0)+(if p∈pB then 1 else 0) +
          (if p∈pC then 1 else 0):=by
      have ⟨h3,ht,hd⟩:=collisionSlots6_classify (x:=a p.1) (y:=a p.2) (hlarge p.1)
      change (slots p).card ≤ 3 at h3
      change 3 ≤ (slots p).card → _ at ht
      change 2 ≤ (slots p).card → _ at hd
      by_cases hc3:3 ≤ (slots p).card
      · have hA:p∈pA:=mem_filter.mpr ⟨hp,ht hc3⟩
        rw [if_pos hA];omega
      · by_cases hc2:2 ≤ (slots p).card
        · rcases hd hc2 with h | h | h | h | h | h
          · have hA:p∈pA:=mem_filter.mpr ⟨hp,Or.inl h⟩;rw [if_pos hA];omega
          · have hA:p∈pA:=mem_filter.mpr ⟨hp,Or.inr h⟩;rw [if_pos hA];omega
          · have hB:p∈pB:=mem_filter.mpr ⟨hp,Or.inl h⟩;rw [if_pos hB];omega
          · have hB:p∈pB:=mem_filter.mpr ⟨hp,Or.inr h⟩;rw [if_pos hB];omega
          · have hC:p∈pC:=mem_filter.mpr ⟨hp,Or.inl h⟩;rw [if_pos hC];omega
          · have hC:p∈pC:=mem_filter.mpr ⟨hp,Or.inr h⟩;rw [if_pos hC];omega
        · omega
    have hpA_le:pA.card ≤ cntA:=by
      let mapA (p:Fin 6 × Fin 6):Fin 6:=if a p.1^2=a p.2 then p.1 else p.2
      refine Finset.card_le_card_of_injOn mapA ?_ ?_
      · intro p hp
        rcases (mem_filter.mp hp).2 with h | h
        · exact mem_filter.mpr ⟨mem_univ _,by simp [mapA,h];exact ⟨p.2,h⟩⟩
        · by_cases h1:a p.1^2=a p.2
          · exact mem_filter.mpr ⟨mem_univ _,by simp [mapA,h1];exact ⟨p.2,h1⟩⟩
          · exact mem_filter.mpr ⟨mem_univ _,by simp [mapA,h1];exact ⟨p.1,h⟩⟩
      · intro p hp q hq heq
        have hp_lt:=(mem_filter.mp (mem_filter.mp hp).1).2
        have hq_lt:=(mem_filter.mp (mem_filter.mp hq).1).2
        have hpa:a (mapA p)^2=a (if a p.1^2=a p.2 then p.2 else p.1):=by
          dsimp [mapA];split_ifs with h
          · exact h
          · exact (mem_filter.mp hp).2.resolve_left h
        have hqa:a (mapA q)^2=a (if a q.1^2=a q.2 then q.2 else q.1):=by
          dsimp [mapA];split_ifs with h
          · exact h
          · exact (mem_filter.mp hq).2.resolve_left h
        have hother:(if a p.1^2=a p.2 then p.2 else p.1) =
            (if a q.1^2=a q.2 then q.2 else q.1):=ha (by rw [← hpa,← hqa,heq])
        dsimp [mapA] at heq
        split_ifs at heq hother <;> exact Prod.ext (by omega) (by omega)
    have hpB_le:pB.card ≤ cntB:=by
      let mapB (p:Fin 6 × Fin 6):Fin 6:=if a p.1^3=a p.2 then p.1 else p.2
      refine Finset.card_le_card_of_injOn mapB ?_ ?_
      · intro p hp
        rcases (mem_filter.mp hp).2 with h | h
        · exact mem_filter.mpr ⟨mem_univ _,by simp [mapB,h];exact ⟨p.2,h⟩⟩
        · by_cases h1:a p.1^3=a p.2
          · exact mem_filter.mpr ⟨mem_univ _,by simp [mapB,h1];exact ⟨p.2,h1⟩⟩
          · exact mem_filter.mpr ⟨mem_univ _,by simp [mapB,h1];exact ⟨p.1,h⟩⟩
      · intro p hp q hq heq
        have hp_lt:=(mem_filter.mp (mem_filter.mp hp).1).2
        have hq_lt:=(mem_filter.mp (mem_filter.mp hq).1).2
        have hpb:a (mapB p)^3=a (if a p.1^3=a p.2 then p.2 else p.1):=by
          dsimp [mapB];split_ifs with h
          · exact h
          · exact (mem_filter.mp hp).2.resolve_left h
        have hqb:a (mapB q)^3=a (if a q.1^3=a q.2 then q.2 else q.1):=by
          dsimp [mapB];split_ifs with h
          · exact h
          · exact (mem_filter.mp hq).2.resolve_left h
        have hother:(if a p.1^3=a p.2 then p.2 else p.1) =
            (if a q.1^3=a q.2 then q.2 else q.1):=ha (by rw [← hpb,← hqb,heq])
        dsimp [mapB] at heq
        split_ifs at heq hother <;> exact Prod.ext (by omega) (by omega)
    have hpC_le:pC.card ≤ cntC:=by
      let mapC (p:Fin 6 × Fin 6):Fin 6:=if a p.1^3=a p.2^2 then p.1 else p.2
      refine Finset.card_le_card_of_injOn mapC ?_ ?_
      · intro p hp
        rcases (mem_filter.mp hp).2 with h | h
        · exact mem_filter.mpr ⟨mem_univ _,by simp [mapC,h];exact ⟨p.2,h⟩⟩
        · by_cases h1:a p.1^3=a p.2^2
          · exact mem_filter.mpr ⟨mem_univ _,by simp [mapC,h1];exact ⟨p.2,h1⟩⟩
          · exact mem_filter.mpr ⟨mem_univ _,by simp [mapC,h1];exact ⟨p.1,h⟩⟩
      · intro p hp q hq heq
        have hp_lt:=(mem_filter.mp (mem_filter.mp hp).1).2
        have hq_lt:=(mem_filter.mp (mem_filter.mp hq).1).2
        have hpc:a (mapC p)^3=a (if a p.1^3=a p.2^2 then p.2 else p.1)^2:=by
          dsimp [mapC];split_ifs with h
          · exact h
          · exact (mem_filter.mp hp).2.resolve_left h
        have hqc:a (mapC q)^3=a (if a q.1^3=a q.2^2 then q.2 else q.1)^2:=by
          dsimp [mapC];split_ifs with h
          · exact h
          · exact (mem_filter.mp hq).2.resolve_left h
        have hother:(if a p.1^3=a p.2^2 then p.2 else p.1) =
            (if a q.1^3=a q.2^2 then q.2 else q.1) :=
          ha (hpow2_inj (by dsimp only;rw [← hpc,← hqc,heq]))
        dsimp [mapC] at heq
        split_ifs at heq hother <;> exact Prod.ext (by omega) (by omega)
    have hinc_card:incPairs.card=15:=by decide +kernel
    have hsum1:∑ p∈incPairs,(slots p).card ≤
        ∑ p∈incPairs,(1+(if p∈pA then 2 else 0)+(if p∈pB then 1 else 0) +
          (if p∈pC then 1 else 0)):=sum_le_sum hpt
    have hpA_sub:incPairs ∩ pA=pA:=inter_eq_right.mpr (filter_subset _ _)
    have hpB_sub:incPairs ∩ pB=pB:=inter_eq_right.mpr (filter_subset _ _)
    have hpC_sub:incPairs ∩ pC=pC:=inter_eq_right.mpr (filter_subset _ _)
    simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,hinc_card,
      sum_ite_mem,hpA_sub,hpB_sub,hpC_sub] at hsum1
    omega
  have h14:2 * cntA+cntB+cntC ≤ 14:=by
    by_cases hA2:cntA ≤ 2
    ·
      have hB5:cntB ≤ 5:=by
        by_contra h6
        have hB6:cntB=6:=by
          have:cntB ≤ 6:=(card_le_card (subset_univ _)).trans (by simp)
          omega
        have hallB:∀ i:Fin 6,∃ j,a i^3=a j:=by
          intro i
          have heq:(univ:Finset (Fin 6)).filter hasB=univ :=
            eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin];exact hB6.ge)
          have hi_in:i∈(univ:Finset (Fin 6)).filter hasB:=by rw [heq];exact mem_univ i
          exact (mem_filter.mp hi_in).2
        let fB:Fin 6 → Fin 6:=fun i=>(hallB i).choose
        have hfB:∀ i,a i^3=a (fB i):=fun i=>(hallB i).choose_spec
        have hfB_inj:Function.Injective fB:=fun i j h =>
          ha (hpow3_inj ((hfB i).trans ((congrArg a h).trans (hfB j).symm)))
        let πB:Equiv.Perm (Fin 6) :=
          Equiv.ofBijective fB ((Fintype.bijective_iff_injective_and_card fB).mpr ⟨hfB_inj,rfl⟩)
        have hfixB:∀ i,πB i≠i:=fun i h =>
          hrel i 3 1 (by decide) (by decide) (by rw [hfB i,show fB i=i from h,pow_one])
        have hiterB:∀ k i,a ((πB^[k]) i)=a i^(3^k):=by
          intro k;induction k with
          | zero=>intro i;simp
          | succ k ih =>
            intro i;rw [Function.iterate_succ_apply',pow_succ,pow_mul,← ih i]
            exact (hfB ((πB^[k]) i)).symm
        obtain ⟨i,h2 | h3 | h4 | h6⟩:=perm_fin6_has_cycle_2346 πB hfixB
        · exact hrel i 9 1 (by decide) (by decide) (by rw [show (9:ℕ)=3^2 by rfl,← hiterB 2 i,h2,pow_one])
        · exact hrel i 27 1 (by decide) (by decide) (by rw [show (27:ℕ)=3^3 by rfl,← hiterB 3 i,h3,pow_one])
        · exact hrel i 81 1 (by decide) (by decide) (by rw [show (81:ℕ)=3^4 by rfl,← hiterB 4 i,h4,pow_one])
        · exact hrel i 729 1 (by decide) (by decide) (by rw [show (729:ℕ)=3^6 by rfl,← hiterB 6 i,h6,pow_one])
      have hC5:cntC ≤ 5:=by
        by_contra h6
        have hC6:cntC=6:=by
          have:cntC ≤ 6:=(card_le_card (subset_univ _)).trans (by simp)
          omega
        have hallC:∀ i:Fin 6,∃ j,a i^3=a j^2:=by
          intro i
          have heq:(univ:Finset (Fin 6)).filter hasC=univ :=
            eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin];exact hC6.ge)
          have hi_in:i∈(univ:Finset (Fin 6)).filter hasC:=by rw [heq];exact mem_univ i
          exact (mem_filter.mp hi_in).2
        let fC:Fin 6 → Fin 6:=fun i=>(hallC i).choose
        have hfC:∀ i,a i^3=a (fC i)^2:=fun i=>(hallC i).choose_spec
        have hfC_inj:Function.Injective fC:=fun i j h =>
          ha (hpow3_inj ((hfC i).trans ((congrArg (fun k=>a k^2) h).trans (hfC j).symm)))
        let πC:Equiv.Perm (Fin 6) :=
          Equiv.ofBijective fC ((Fintype.bijective_iff_injective_and_card fC).mpr ⟨hfC_inj,rfl⟩)
        have hfixC:∀ i,πC i≠i:=fun i h =>
          hrel i 3 2 (by decide) (by decide) (by rw [hfC i,show fC i=i from h])
        have hiterC:∀ k i,a ((πC^[k]) i)^(2^k)=a i^(3^k):=by
          intro k;induction k with
          | zero=>intro i;simp
          | succ k ih =>
            intro i
            rw [Function.iterate_succ_apply',pow_succ',pow_mul]
            change (a (fC ((πC^[k]) i))^2)^(2^k)=a i^(3^(k+1))
            rw [← hfC ((πC^[k]) i),pow_right_comm,ih i,← pow_mul,pow_succ]
        obtain ⟨i,h2 | h3 | h4 | h6⟩:=perm_fin6_has_cycle_2346 πC hfixC
        · exact hrel i 4 9 (by decide) (by decide) (by simpa [h2] using hiterC 2 i)
        · exact hrel i 8 27 (by decide) (by decide) (by simpa [h3] using hiterC 3 i)
        · exact hrel i 16 81 (by decide) (by decide) (by simpa [h4] using hiterC 4 i)
        · exact hrel i 64 729 (by decide) (by decide) (by simpa [h6] using hiterC 6 i)
      omega
    ·
      let nextA (i:Fin 6):Option (Fin 6) :=
        if h:∃ j,a i^2=a j then some h.choose else none
      have hnextA_iff (i j:Fin 6):nextA i=some j↔a i^2=a j:=by
        dsimp [nextA]
        split_ifs with h
        · constructor
          · intro heq;rw [← Option.some.inj heq];exact h.choose_spec
          · intro heq;congr 1;exact ha (h.choose_spec.symm.trans heq)
        · constructor
          · intro heq;simp at heq
          · intro heq;exact (h ⟨j,heq⟩).elim
      have hnextA_inj:∀ u₁ u₂ v,nextA u₁=some v → nextA u₂=some v → u₁=u₂:=by
        intro u₁ u₂ v h1 h2
        rw [hnextA_iff] at h1 h2
        exact ha (hpow2_inj (h1.trans h2.symm))
      have hnextA_acyc:∀ x:Fin 6,∀ k:ℕ,1 ≤ k → k ≤ 6 →
          ((fun o=>o.bind nextA)^[k]) (some x)≠some x:=by
        intro x k hk1 hk6 heq
        have hpow:∀ m y,((fun o=>o.bind nextA)^[m]) (some x)=some y → a y=a x^(2^m):=by
          intro m;induction m with
          | zero=>intro y h;simp [Option.some.inj h]
          | succ m ih =>
            intro y h
            rw [Function.iterate_succ_apply'] at h
            cases hp:((fun o=>o.bind nextA)^[m]) (some x) with
            | none=>rw [hp] at h;simp at h
            | some z =>
              rw [hp] at h
              have hzy:=(hnextA_iff z y).mp h
              rw [← hzy,ih z hp,← pow_mul,pow_succ]
        have hx:=hpow k x heq
        have h1:a x^(2^k)=a x^1:=by simpa using hx.symm
        interval_cases k
        · exact hrel x 2 1 (by decide) (by decide) h1
        · exact hrel x 4 1 (by decide) (by decide) h1
        · exact hrel x 8 1 (by decide) (by decide) h1
        · exact hrel x 16 1 (by decide) (by decide) h1
        · exact hrel x 32 1 (by decide) (by decide) h1
        · exact hrel x 64 1 (by decide) (by decide) h1
      have hsome_eq:((univ:Finset (Fin 6)).filter fun i=>(nextA i).isSome) =
          (univ:Finset (Fin 6)).filter hasA:=by
        ext i;simp only [mem_filter,mem_univ,true_and,Option.isSome_iff_exists,hnextA_iff,hasA]
      obtain ⟨sh,σ,hsh_mem,hsh_next,hsh_bnd⟩ :=
        exists_perm_to_shape nextA hnextA_inj hnextA_acyc (by rw [hsome_eq];change 3 ≤ cntA;omega)
      rw [hsome_eq] at hsh_bnd
      change cntA * 2+sh.bound=14 at hsh_bnd
      let a':Fin 6 → G:=a ∘ σ
      have ha'_inj:Function.Injective a':=ha.comp σ.injective
      have hrel' (i:Fin 6) (p q:ℕ) (hpq:p≠q)
          (hmem:(if p < q then q - p else p - q)∈smallRelList)
          (heq:a' i^p=a' i^q):False:=hrel (σ i) p q hpq hmem heq
      have hsh_A (i j:Fin 6):(sh.next i).val=j.val↔a' i^2=a' j:=by
        rw [hsh_next i j,hnextA_iff];rfl
      have hsh_pow:∀ u v:Fin 6,sh.comp u=sh.comp v →
          (sh.off u ≤ sh.off v → a' v=a' u^(2^(sh.off v - sh.off u))) ∧
          (sh.off v ≤ sh.off u → a' u=a' v^(2^(sh.off u - sh.off v))):=by
        have hone:∀ u v:Fin 6,sh.comp u=sh.comp v → sh.off u ≤ sh.off v →
            a' v=a' u^(2^(sh.off v - sh.off u)):=by
          intro u v hcomp hle
          have hsh_struct :
              (∀ x y:Fin 6,sh.comp x=sh.comp y → sh.off x=sh.off y → x=y) ∧
              (∀ x y:Fin 6,sh.comp x=sh.comp y → sh.off x+1=sh.off y → (sh.next x).val=y.val) ∧
              (∀ x:Fin 6,0 < sh.off x → ∃ z:Fin 6,sh.comp z=sh.comp x∧sh.off z+1=sh.off x):=by
            rcases hsh_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
          obtain ⟨hs_eq,hs_succ,hs_pred⟩:=hsh_struct
          obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le hle
          have hsub:sh.off v - sh.off u=k:=by omega
          rw [hsub]
          induction k generalizing v with
          | zero =>
            have huv:u=v:=hs_eq u v hcomp (by omega)
            subst huv;simp
          | succ k ih =>
            obtain ⟨z,hz_c,hz_o⟩:=hs_pred v (by omega)
            have hzv:(sh.next z).val=v.val:=hs_succ z v hz_c hz_o
            have hv_eq:a' v=a' z^2:=((hsh_A z v).mp hzv).symm
            have hz_pow:a' z=a' u^(2^k):=ih z (hcomp.trans hz_c.symm) (by omega) (by omega) (by omega)
            rw [hv_eq,hz_pow,← pow_mul,pow_succ]
        intro u v hc
        exact ⟨hone u v hc,hone v u hc.symm⟩
      let B (i:Fin 6):ℕ:=if h:∃ j:Fin 6,a' i^3=a' j then h.choose.val else 6
      let C (i:Fin 6):ℕ:=if h:∃ j:Fin 6,a' i^3=a' j^2 then h.choose.val else 6
      have hB_iff (i j:Fin 6):B i=j.val↔a' i^3=a' j:=by
        dsimp [B];split_ifs with h
        · constructor
          · intro heq;rw [← Fin.ext heq];exact h.choose_spec
          · intro heq;exact congrArg Fin.val (ha'_inj (h.choose_spec.symm.trans heq))
        · constructor
          · intro heq;omega
          · intro heq;exact (h ⟨j,heq⟩).elim
      have hC_iff (i j:Fin 6):C i=j.val↔a' i^3=a' j^2:=by
        dsimp [C];split_ifs with h
        · constructor
          · intro heq;rw [← Fin.ext heq];exact h.choose_spec
          · intro heq;exact congrArg Fin.val (ha'_inj (hpow2_inj (h.choose_spec.symm.trans heq)))
        · constructor
          · intro heq;omega
          · intro heq;exact (h ⟨j,heq⟩).elim
      have hB_le6 (i:Fin 6):B i ≤ 6:=by dsimp [B];split_ifs <;> omega
      have hC_le6 (i:Fin 6):C i ≤ 6:=by dsimp [C];split_ifs <;> omega
      have hB_lt6_iff (i:Fin 6):B i < 6↔∃ j:Fin 6,a' i^3=a' j:=by
        dsimp [B];split_ifs with h
        · exact ⟨fun _=>h,fun _=>h.choose.isLt⟩
        · exact ⟨fun hlt=>absurd hlt (by omega),fun hx=>absurd hx h⟩
      have hC_lt6_iff (i:Fin 6):C i < 6↔∃ j:Fin 6,a' i^3=a' j^2:=by
        dsimp [C];split_ifs with h
        · exact ⟨fun _=>h,fun _=>h.choose.isLt⟩
        · exact ⟨fun hlt=>absurd hlt (by omega),fun hx=>absurd hx h⟩
      have hvalid:ValidABC sh B C:=by
        have hB_inj:∀ u v,B u < 6 → B u=B v → u=v:=by
          intro u v hu heq
          let w:Fin 6:=⟨B u,hu⟩
          have h1:a' u^3=a' w:=(hB_iff u w).mp rfl
          have h2:a' v^3=a' w:=(hB_iff v w).mp heq.symm
          exact ha'_inj (hpow3_inj (h1.trans h2.symm))
        have hC_inj:∀ u v,C u < 6 → C u=C v → u=v:=by
          intro u v hu heq
          let w:Fin 6:=⟨C u,hu⟩
          have h1:a' u^3=a' w^2:=(hC_iff u w).mp rfl
          have h2:a' v^3=a' w^2:=(hC_iff v w).mp heq.symm
          exact ha'_inj (hpow3_inj (h1.trans h2.symm))
        have hB_asym:∀ u v:Fin 6,B u=v.val → B v≠u.val:=by
          intro u v huv hvu
          rw [hB_iff] at huv hvu
          exact hrel' u 9 1 (by decide) (by decide) (by rw [show 9=3 * 3 by rfl,pow_mul,huv,hvu,pow_one])
        have hC_asym:∀ u v:Fin 6,C u=v.val → C v≠u.val:=by
          intro u v huv hvu
          rw [hC_iff] at huv hvu
          have h9:a' u^9=a' u^4:=by
            calc a' u^9=(a' u^3)^3:=by rw [← pow_mul]
              _=(a' v^2)^3:=by rw [huv]
              _=(a' v^3)^2:=pow_right_comm ..
              _=(a' u^2)^2:=by rw [hvu]
              _=a' u^4:=by rw [← pow_mul]
          exact hrel' u 9 4 (by decide) (by decide) h9
        have hB_edge:∀ u (w:Fin 6),B u=w.val → okBEdge sh u w=true:=by
          intro u w hbu
          rw [hB_iff] at hbu
          have hne1:u≠w:=fun h=>by
            subst h;exact hrel' u 3 1 (by decide) (by decide) (by simpa using hbu)
          have hne2:(sh.next u).val≠w.val:=fun h=>by
            have ha2:=(hsh_A u w).mp h
            exact hrel' u 3 2 (by decide) (by decide) (hbu.trans ha2.symm)
          have hne3:(sh.next w).val≠u.val:=fun h=>by
            have ha2:=(hsh_A w u).mp h
            exact hrel' u 6 1 (by decide) (by decide)
              (by rw [show 6=3 * 2 by rfl,pow_mul,hbu,ha2,pow_one])
          have hcomp_no:¬(sh.comp u=sh.comp w∧(sh.off u:ℤ) - 3 ≤ (sh.off w:ℤ) ∧
              (sh.off w:ℤ) ≤ (sh.off u:ℤ)+5):=by
            rintro ⟨hc,hlo,hhi⟩
            by_cases hle:sh.off u ≤ sh.off w
            · have hp:=(hsh_pow u w hc).1 hle
              have heq:a' u^(2^(sh.off w - sh.off u))=a' u^3:=hp.symm.trans hbu.symm
              set k:=sh.off w - sh.off u
              have hk:k ≤ 5:=by omega
              interval_cases k
              · exact hrel' u 1 3 (by decide) (by decide) heq
              · exact hrel' u 2 3 (by decide) (by decide) heq
              · exact hrel' u 4 3 (by decide) (by decide) heq
              · exact hrel' u 8 3 (by decide) (by decide) heq
              · exact hrel' u 16 3 (by decide) (by decide) heq
              · exact hrel' u 32 3 (by decide) (by decide) heq
            · have hp:=(hsh_pow u w hc).2 (by omega)
              have heq:a' w^(3 * 2^(sh.off u - sh.off w))=a' w^1:=by
                rw [mul_comm,pow_mul,← hp,hbu,pow_one]
              set k:=sh.off u - sh.off w
              have hk:k ≤ 3:=by omega
              interval_cases k
              · exact hrel' w 3 1 (by decide) (by decide) heq
              · exact hrel' w 6 1 (by decide) (by decide) heq
              · exact hrel' w 12 1 (by decide) (by decide) heq
              · exact hrel' w 24 1 (by decide) (by decide) heq
          simp only [okBEdge,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',
            Bool.and_eq_false_iff,beq_eq_false_iff_ne,decide_eq_false_iff_not]
          refine ⟨⟨⟨hne1,hne2⟩,hne3⟩,?_⟩
          by_cases h1:sh.comp u=sh.comp w
          · by_cases h2:(sh.off u:ℤ) - 3 ≤ (sh.off w:ℤ)
            · right;intro h3;exact hcomp_no ⟨h1,h2,h3⟩
            · left;right;exact h2
          · left;left;exact h1
        have hC_edge:∀ u (w:Fin 6),C u=w.val → okCEdge sh u w=true:=by
          intro u w hcu
          rw [hC_iff] at hcu
          have hne1:u≠w:=fun h=>by
            subst h;exact hrel' u 3 2 (by decide) (by decide) hcu
          have hne2:(sh.next u).val≠w.val:=fun h=>by
            have ha2:=(hsh_A u w).mp h
            exact hrel' u 3 4 (by decide) (by decide)
              (by rw [hcu,← ha2,← pow_mul])
          have hne3:(sh.next w).val≠u.val:=fun h=>by
            have ha2:=(hsh_A w u).mp h
            have h6:a' w^6=a' w^2:=by
              calc a' w^6=(a' w^2)^3:=by rw [← pow_mul]
                _=a' u^3:=by rw [ha2]
                _=a' w^2:=hcu
            exact hrel' w 6 2 (by decide) (by decide) h6
          have hcomp_no:¬(sh.comp u=sh.comp w∧(sh.off u:ℤ) - 4 ≤ (sh.off w:ℤ) ∧
              (sh.off w:ℤ) ≤ (sh.off u:ℤ)+4):=by
            rintro ⟨hc,hlo,hhi⟩
            by_cases hle:sh.off u ≤ sh.off w
            · have hp:=(hsh_pow u w hc).1 hle
              have heq:a' u^(2 * 2^(sh.off w - sh.off u))=a' u^3:=by
                rw [mul_comm,pow_mul,← hp,← hcu]
              set k:=sh.off w - sh.off u
              have hk:k ≤ 4:=by omega
              interval_cases k
              · exact hrel' u 2 3 (by decide) (by decide) heq
              · exact hrel' u 4 3 (by decide) (by decide) heq
              · exact hrel' u 8 3 (by decide) (by decide) heq
              · exact hrel' u 16 3 (by decide) (by decide) heq
              · exact hrel' u 32 3 (by decide) (by decide) heq
            · have hp:=(hsh_pow u w hc).2 (by omega)
              have heq:a' w^(3 * 2^(sh.off u - sh.off w))=a' w^2:=by
                rw [mul_comm,pow_mul,← hp,hcu]
              set k:=sh.off u - sh.off w
              have hk:k ≤ 4:=by omega
              interval_cases k
              · exact hrel' w 3 2 (by decide) (by decide) heq
              · exact hrel' w 6 2 (by decide) (by decide) heq
              · exact hrel' w 12 2 (by decide) (by decide) heq
              · exact hrel' w 24 2 (by decide) (by decide) heq
              · exact hrel' w 48 2 (by decide) (by decide) heq
          simp only [okCEdge,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',
            Bool.and_eq_false_iff,beq_eq_false_iff_ne,decide_eq_false_iff_not]
          refine ⟨⟨⟨hne1,hne2⟩,hne3⟩,?_⟩
          by_cases h1:sh.comp u=sh.comp w
          · by_cases h2:(sh.off u:ℤ) - 4 ≤ (sh.off w:ℤ)
            · right;intro h3;exact hcomp_no ⟨h1,h2,h3⟩
            · left;right;exact h2
          · left;left;exact h1
        have hBC_disj:∀ u (w:Fin 6),C u=w.val → B u≠w.val∧B w≠u.val:=by
          intro u w hcu
          rw [hC_iff] at hcu
          constructor
          · intro hbu;rw [hB_iff] at hbu
            exact hrel' w 2 1 (by decide) (by decide) (by rw [← hcu,hbu,pow_one])
          · intro hbw;rw [hB_iff] at hbw
            have h9:a' w^9=a' w^2:=by
              rw [show 9=3 * 3 by rfl,pow_mul,hbw,hcu]
            exact hrel' w 9 2 (by decide) (by decide) h9
        have ht1:∀ u v w:Fin 6,(sh.next u).val=v.val → B u=w.val → C v=w.val:=by
          intro u v w huv hbu
          rw [hsh_A] at huv;rw [hB_iff] at hbu;rw [hC_iff]
          rw [← huv,pow_right_comm,hbu]
        have ht2:∀ u v w:Fin 6,(sh.next u).val=v.val → C v=w.val → B u=w.val:=by
          intro u v w huv hcv
          rw [hsh_A] at huv;rw [hC_iff] at hcv;rw [hB_iff]
          apply hpow2_inj;dsimp only
          rw [pow_right_comm,huv,hcv]
        have ht3:∀ u v w:Fin 6,B u=w.val → C v=w.val → (sh.next u).val=v.val:=by
          intro u v w hbu hcv
          rw [hB_iff] at hbu;rw [hC_iff] at hcv;rw [hsh_A]
          apply hpow3_inj;dsimp only
          rw [pow_right_comm,hbu,hcv]
        have ht4:∀ v w z:Fin 6,C v=w.val → (sh.next w).val=z.val → B v=z.val:=by
          intro v w z hcv hwz
          rw [hC_iff] at hcv;rw [hsh_A] at hwz;rw [hB_iff]
          exact hcv.trans hwz
        have ht5:∀ v w z:Fin 6,B v=z.val → (sh.next w).val=z.val → C v=w.val:=by
          intro v w z hbv hwz
          rw [hB_iff] at hbv;rw [hsh_A] at hwz;rw [hC_iff]
          exact hbv.trans hwz.symm
        have ht6:∀ v w z:Fin 6,B v=z.val → C v=w.val → (sh.next w).val=z.val:=by
          intro v w z hbv hcv
          rw [hB_iff] at hbv;rw [hC_iff] at hcv;rw [hsh_A]
          exact hcv.symm.trans hbv
        have hbStep_eq (f:Fin 6 → ℕ) (x:ℕ) :
            bStep (listOfFn6 f) x=if h:x < 6 then f ⟨x,h⟩ else 6:=by
          dsimp [bStep];split_ifs with h
          · exact getF_listOfFn6 f ⟨x,h⟩
          · rfl
        have hbStep_lt (f:Fin 6 → ℕ) (x:ℕ) (h:bStep (listOfFn6 f) x < 6) :
            ∃ hx:x < 6,bStep (listOfFn6 f) x=f ⟨x,hx⟩:=by
          rw [hbStep_eq] at h ⊢
          by_cases hx:x < 6
          · exact ⟨hx,dif_pos hx⟩
          · rw [dif_neg hx] at h;omega
        have hbStep_B (x:Fin 6):bStep (listOfFn6 B) x.val=B x:=by
          rw [hbStep_eq,dif_pos x.isLt]
        have hbStep_C (x:Fin 6):bStep (listOfFn6 C) x.val=C x:=by
          rw [hbStep_eq,dif_pos x.isLt]
        have hb_full:validBFull sh (listOfFn6 B)=true:=by
          have hA_inj:∀ u₁ u₂:Fin 6,(sh.next u₁).val < 6 → sh.next u₁=sh.next u₂ → u₁=u₂:=by
            rcases hsh_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
          unfold validBFull
          rw [Bool.and_eq_true,List.all_eq_true,List.all_eq_true]
          constructor
          · intro s _
            simp only [hbStep_B,Bool.and_eq_true,bne_iff_ne]
            have h1:B s≠s.val:=fun h=>by
              have:=(hB_iff s s).mp h;exact hrel' s 3 1 (by decide) (by decide) (by simpa using this)
            have h2:bStep (listOfFn6 B) (B s)≠s.val:=by
              intro h
              obtain ⟨h1l,heq1⟩:=hbStep_lt B (B s) (by omega)
              have hb1:=(hB_iff s ⟨B s,h1l⟩).mp rfl
              have hb2:=(hB_iff ⟨B s,h1l⟩ s).mp (heq1.symm.trans h)
              exact hrel' s 9 1 (by decide) (by decide)
                (by calc a' s^9=(a' s^3)^3:=by rw [← pow_mul]
                      _=a' ⟨B s,h1l⟩^3:=by rw [hb1]
                      _=a' s^1:=by rw [hb2,pow_one])
            have h3:bStep (listOfFn6 B) (bStep (listOfFn6 B) (B s))≠s.val:=by
              intro h
              obtain ⟨h2l,heq2⟩:=hbStep_lt B (bStep (listOfFn6 B) (B s)) (by omega)
              obtain ⟨h1l,heq1⟩:=hbStep_lt B (B s) h2l
              let b1:Fin 6:=⟨B s,h1l⟩
              let b2:Fin 6:=⟨bStep (listOfFn6 B) (B s),h2l⟩
              have hb1:a' s^3=a' b1:=(hB_iff s b1).mp rfl
              have hb2:a' b1^3=a' b2:=(hB_iff b1 b2).mp heq1.symm
              have hb3:a' b2^3=a' s:=(hB_iff b2 s).mp (heq2.symm.trans h)
              exact hrel' s 27 1 (by decide) (by decide)
                (by calc a' s^27=((a' s^3)^3)^3:=by rw [← pow_mul,← pow_mul]
                      _=(a' b1^3)^3:=by rw [hb1]
                      _=a' b2^3:=by rw [hb2]
                      _=a' s^1:=by rw [hb3,pow_one])
            have h4:bStep (listOfFn6 B) (bStep (listOfFn6 B) (bStep (listOfFn6 B) (B s)))≠s.val:=by
              intro h
              obtain ⟨h3l,heq3⟩:=hbStep_lt B (bStep (listOfFn6 B) (bStep (listOfFn6 B) (B s))) (by omega)
              obtain ⟨h2l,heq2⟩:=hbStep_lt B (bStep (listOfFn6 B) (B s)) h3l
              obtain ⟨h1l,heq1⟩:=hbStep_lt B (B s) h2l
              let b1:Fin 6:=⟨B s,h1l⟩
              let b2:Fin 6:=⟨bStep (listOfFn6 B) (B s),h2l⟩
              let b3:Fin 6:=⟨bStep (listOfFn6 B) (bStep (listOfFn6 B) (B s)),h3l⟩
              have hb1:a' s^3=a' b1:=(hB_iff s b1).mp rfl
              have hb2:a' b1^3=a' b2:=(hB_iff b1 b2).mp heq1.symm
              have hb3:a' b2^3=a' b3:=(hB_iff b2 b3).mp heq2.symm
              have hb4:a' b3^3=a' s:=(hB_iff b3 s).mp (heq3.symm.trans h)
              exact hrel' s 81 1 (by decide) (by decide)
                (by calc a' s^81=(((a' s^3)^3)^3)^3:=by rw [← pow_mul,← pow_mul,← pow_mul]
                      _=((a' b1^3)^3)^3:=by rw [hb1]
                      _=(a' b2^3)^3:=by rw [hb2]
                      _=a' b3^3:=by rw [hb3]
                      _=a' s^1:=by rw [hb4,pow_one])
            have hstep2:(if h2l:bStep (listOfFn6 B) (B s) < 6 then
                !(sh.comp s == sh.comp ⟨bStep (listOfFn6 B) (B s),h2l⟩ &&
                  (sh.off s:ℤ) - 2 ≤ (sh.off ⟨bStep (listOfFn6 B) (B s),h2l⟩:ℤ) &&
                  (sh.off ⟨bStep (listOfFn6 B) (B s),h2l⟩:ℤ) ≤ (sh.off s:ℤ)+3) else true)=true:=by
              split_ifs with h2l
              · obtain ⟨h1l,h2eq⟩:=hbStep_lt B (B s) h2l
                set w:Fin 6:=⟨bStep (listOfFn6 B) (B s),h2l⟩
                have hw_pow:a' w=a' s^9:=by
                  have hb1:=(hB_iff s ⟨B s,h1l⟩).mp rfl
                  have hb2:=(hB_iff ⟨B s,h1l⟩ w).mp h2eq.symm
                  rw [← hb2,← hb1,← pow_mul]
                simp only [Bool.not_eq_true',Bool.and_eq_false_iff,beq_eq_false_iff_ne,
                  decide_eq_false_iff_not]
                by_cases hc:sh.comp s=sh.comp w
                · by_cases hlo:(sh.off s:ℤ) - 2 ≤ (sh.off w:ℤ)
                  · right;intro hhi
                    by_cases hle:sh.off s ≤ sh.off w
                    · have hp:=(hsh_pow s w hc).1 hle
                      have heq:a' s^(2^(sh.off w - sh.off s))=a' s^9:=hp.symm.trans hw_pow
                      set k:=sh.off w - sh.off s
                      have hk:k ≤ 3:=by omega
                      interval_cases k
                      · exact hrel' s 1 9 (by decide) (by decide) heq
                      · exact hrel' s 2 9 (by decide) (by decide) heq
                      · exact hrel' s 4 9 (by decide) (by decide) heq
                      · exact hrel' s 8 9 (by decide) (by decide) heq
                    · have hp:=(hsh_pow s w hc).2 (by omega)
                      have heq:a' w^(9 * 2^(sh.off s - sh.off w))=a' w^1:=by
                        rw [mul_comm,pow_mul,← hp,← hw_pow,pow_one]
                      set k:=sh.off s - sh.off w
                      have hk:k ≤ 2:=by omega
                      interval_cases k
                      · exact hrel' w 9 1 (by decide) (by decide) heq
                      · exact hrel' w 18 1 (by decide) (by decide) heq
                      · exact hrel' w 36 1 (by decide) (by decide) heq
                  · left;right;exact hlo
                · left;left;exact hc
              · rfl
            have hstep3:(if h3l:bStep (listOfFn6 B) (bStep (listOfFn6 B) (B s)) < 6 then
                !(sh.comp s == sh.comp ⟨bStep (listOfFn6 B) (bStep (listOfFn6 B) (B s)),h3l⟩ &&
                  (sh.off s:ℤ) ≤ (sh.off ⟨bStep (listOfFn6 B) (bStep (listOfFn6 B) (B s)),h3l⟩:ℤ) &&
                  (sh.off ⟨bStep (listOfFn6 B) (bStep (listOfFn6 B) (B s)),h3l⟩:ℤ) ≤ (sh.off s:ℤ)+5)
                else true)=true:=by
              split_ifs with h3l
              · obtain ⟨h2l,h3eq⟩:=hbStep_lt B (bStep (listOfFn6 B) (B s)) h3l
                obtain ⟨h1l,h2eq⟩:=hbStep_lt B (B s) h2l
                set w:Fin 6:=⟨bStep (listOfFn6 B) (bStep (listOfFn6 B) (B s)),h3l⟩
                have hw_pow:a' w=a' s^27:=by
                  have hb1:=(hB_iff s ⟨B s,h1l⟩).mp rfl
                  have hb2:=(hB_iff ⟨B s,h1l⟩ ⟨bStep (listOfFn6 B) (B s),h2l⟩).mp h2eq.symm
                  have hb3:=(hB_iff ⟨bStep (listOfFn6 B) (B s),h2l⟩ w).mp h3eq.symm
                  rw [← hb3,← hb2,← hb1,← pow_mul,← pow_mul]
                simp only [Bool.not_eq_true',Bool.and_eq_false_iff,beq_eq_false_iff_ne,
                  decide_eq_false_iff_not]
                by_cases hc:sh.comp s=sh.comp w
                · by_cases hlo:(sh.off s:ℤ) ≤ (sh.off w:ℤ)
                  · right;intro hhi
                    have hp:=(hsh_pow s w hc).1 (by omega)
                    have heq:a' s^(2^(sh.off w - sh.off s))=a' s^27:=hp.symm.trans hw_pow
                    set k:=sh.off w - sh.off s
                    have hk:k ≤ 5:=by omega
                    interval_cases k
                    · exact hrel' s 1 27 (by decide) (by decide) heq
                    · exact hrel' s 2 27 (by decide) (by decide) heq
                    · exact hrel' s 4 27 (by decide) (by decide) heq
                    · exact hrel' s 8 27 (by decide) (by decide) heq
                    · exact hrel' s 16 27 (by decide) (by decide) heq
                    · exact hrel' s 32 27 (by decide) (by decide) heq
                  · left;right;exact hlo
                · left;left;exact hc
              · rfl
            exact ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,hstep2⟩,hstep3⟩
          · intro x _
            by_cases hv:(sh.next x).val < 6
            · rw [dif_pos hv]
              dsimp only
              let v:Fin 6:=⟨(sh.next x).val,hv⟩
              have hxv:a' x^2=a' v:=(hsh_A x v).mp rfl
              rw [getF_listOfFn6 B x,getF_listOfFn6 B v,Bool.and_eq_true]
              constructor
              · by_cases hbx:B x < 6
                · rw [dif_pos hbx,Bool.and_eq_true]
                  have hbx_eq:a' x^3=a' ⟨B x,hbx⟩:=(hB_iff x ⟨B x,hbx⟩).mp rfl
                  constructor
                  · by_cases habx:(sh.next ⟨B x,hbx⟩).val < 6
                    · rw [if_pos habx,beq_iff_eq]
                      have ha_eq:a' ⟨B x,hbx⟩^2=a' ⟨(sh.next ⟨B x,hbx⟩).val,habx⟩ :=
                        (hsh_A ⟨B x,hbx⟩ ⟨(sh.next ⟨B x,hbx⟩).val,habx⟩).mp rfl
                      exact (hB_iff v ⟨(sh.next ⟨B x,hbx⟩).val,habx⟩).mpr
                        (by rw [← hxv,pow_right_comm,hbx_eq,ha_eq])
                    · rw [if_neg habx]
                  · by_cases hbv:B v < 6
                    · rw [if_pos hbv,beq_iff_eq]
                      have hbv_eq:a' v^3=a' ⟨B v,hbv⟩:=(hB_iff v ⟨B v,hbv⟩).mp rfl
                      exact (hsh_A ⟨B x,hbx⟩ ⟨B v,hbv⟩).mpr
                        (by rw [← hbx_eq,pow_right_comm,hxv,hbv_eq])
                    · rw [if_neg hbv]
                · rw [dif_neg hbx]
              · by_cases hbv:B v < 6
                · rw [dif_pos hbv]
                  by_cases hpbv:(shapePrev sh ⟨B v,hbv⟩).val < 6
                  · rw [if_pos hpbv,beq_iff_eq]
                    have hbv_eq:a' v^3=a' ⟨B v,hbv⟩:=(hB_iff v ⟨B v,hbv⟩).mp rfl
                    have hp_eq:(sh.next ⟨(shapePrev sh ⟨B v,hbv⟩).val,hpbv⟩).val=B v :=
                      (shapePrev_spec sh hA_inj ⟨(shapePrev sh ⟨B v,hbv⟩).val,hpbv⟩ ⟨B v,hbv⟩).mp rfl
                    have ha_eq:a' ⟨(shapePrev sh ⟨B v,hbv⟩).val,hpbv⟩^2=a' ⟨B v,hbv⟩ :=
                      (hsh_A _ _).mp hp_eq
                    exact (hB_iff x ⟨(shapePrev sh ⟨B v,hbv⟩).val,hpbv⟩).mpr
                      (hpow2_inj (by dsimp only;rw [pow_right_comm,hxv,hbv_eq,ha_eq]))
                  · rw [if_neg hpbv]
                · rw [dif_neg hbv]
            · rw [dif_neg hv]
        have hc_full:validCFull sh (listOfFn6 B) (listOfFn6 C)=true:=by
          unfold validCFull
          rw [List.all_eq_true]
          intro s _
          simp only [hbStep_C,getF_listOfFn6,Bool.and_eq_true,bne_iff_ne]
          have h1:C s≠s.val:=fun h=>by
            have:=(hC_iff s s).mp h;exact hrel' s 3 2 (by decide) (by decide) this
          have h2:bStep (listOfFn6 C) (C s)≠s.val:=by
            intro h
            obtain ⟨h1l,heq1⟩:=hbStep_lt C (C s) (by omega)
            have hc1:=(hC_iff s ⟨C s,h1l⟩).mp rfl
            have hc2:=(hC_iff ⟨C s,h1l⟩ s).mp (heq1.symm.trans h)
            have h9:a' s^9=a' s^4:=by
              calc a' s^9=(a' s^3)^3:=by rw [← pow_mul]
                _=(a' ⟨C s,h1l⟩^2)^3:=by rw [hc1]
                _=(a' ⟨C s,h1l⟩^3)^2:=pow_right_comm ..
                _=(a' s^2)^2:=by rw [hc2]
                _=a' s^4:=by rw [← pow_mul]
            exact hrel' s 9 4 (by decide) (by decide) h9
          have h3:bStep (listOfFn6 C) (bStep (listOfFn6 C) (C s))≠s.val:=by
            intro h
            obtain ⟨h2l,heq2⟩:=hbStep_lt C (bStep (listOfFn6 C) (C s)) (by omega)
            obtain ⟨h1l,heq1⟩:=hbStep_lt C (C s) h2l
            let c1:Fin 6:=⟨C s,h1l⟩
            let c2:Fin 6:=⟨bStep (listOfFn6 C) (C s),h2l⟩
            have hc1:a' s^3=a' c1^2:=(hC_iff s c1).mp rfl
            have hc2:a' c1^3=a' c2^2:=(hC_iff c1 c2).mp heq1.symm
            have hc3:a' c2^3=a' s^2:=(hC_iff c2 s).mp (heq2.symm.trans h)
            have h27:a' s^27=a' s^8:=by
              calc a' s^27=(a' s^3)^9:=by rw [← pow_mul]
                _=(a' c1^2)^9:=by rw [hc1]
                _=(a' c1^3)^6:=by rw [← pow_mul,← pow_mul]
                _=(a' c2^2)^6:=by rw [hc2]
                _=(a' c2^3)^4:=by rw [← pow_mul,← pow_mul]
                _=(a' s^2)^4:=by rw [hc3]
                _=a' s^8:=by rw [← pow_mul]
            exact hrel' s 27 8 (by decide) (by decide) h27
          have h4:bStep (listOfFn6 C) (bStep (listOfFn6 C) (bStep (listOfFn6 C) (C s)))≠s.val:=by
            intro h
            obtain ⟨h3l,heq3⟩:=hbStep_lt C (bStep (listOfFn6 C) (bStep (listOfFn6 C) (C s))) (by omega)
            obtain ⟨h2l,heq2⟩:=hbStep_lt C (bStep (listOfFn6 C) (C s)) h3l
            obtain ⟨h1l,heq1⟩:=hbStep_lt C (C s) h2l
            let c1:Fin 6:=⟨C s,h1l⟩
            let c2:Fin 6:=⟨bStep (listOfFn6 C) (C s),h2l⟩
            let c3:Fin 6:=⟨bStep (listOfFn6 C) (bStep (listOfFn6 C) (C s)),h3l⟩
            have hc1:a' s^3=a' c1^2:=(hC_iff s c1).mp rfl
            have hc2:a' c1^3=a' c2^2:=(hC_iff c1 c2).mp heq1.symm
            have hc3:a' c2^3=a' c3^2:=(hC_iff c2 c3).mp heq2.symm
            have hc4:a' c3^3=a' s^2:=(hC_iff c3 s).mp (heq3.symm.trans h)
            have h81:a' s^81=a' s^16:=by
              calc a' s^81=(a' s^3)^27:=by rw [← pow_mul]
                _=(a' c1^2)^27:=by rw [hc1]
                _=(a' c1^3)^18:=by rw [← pow_mul,← pow_mul]
                _=(a' c2^2)^18:=by rw [hc2]
                _=(a' c2^3)^12:=by rw [← pow_mul,← pow_mul]
                _=(a' c3^2)^12:=by rw [hc3]
                _=(a' c3^3)^8:=by rw [← pow_mul,← pow_mul]
                _=(a' s^2)^8:=by rw [hc4]
                _=a' s^16:=by rw [← pow_mul]
            exact hrel' s 81 16 (by decide) (by decide) h81
          have hbc2:bStep (listOfFn6 C) (bStep (listOfFn6 C) (B s))≠s.val:=by
            intro h
            obtain ⟨h2l,heq2⟩:=hbStep_lt C (bStep (listOfFn6 C) (B s)) (by omega)
            obtain ⟨h1l,heq1⟩:=hbStep_lt C (B s) h2l
            let b1:Fin 6:=⟨B s,h1l⟩
            let c1:Fin 6:=⟨bStep (listOfFn6 C) (B s),h2l⟩
            have hb1:a' s^3=a' b1:=(hB_iff s b1).mp rfl
            have hc1:a' b1^3=a' c1^2:=(hC_iff b1 c1).mp heq1.symm
            have hc2:a' c1^3=a' s^2:=(hC_iff c1 s).mp (heq2.symm.trans h)
            have h27:a' s^27=a' s^4:=by
              calc a' s^27=(a' s^3)^9:=by rw [← pow_mul]
                _=a' b1^9:=by rw [hb1]
                _=(a' b1^3)^3:=by rw [← pow_mul]
                _=(a' c1^2)^3:=by rw [hc1]
                _=(a' c1^3)^2:=pow_right_comm ..
                _=(a' s^2)^2:=by rw [hc2]
                _=a' s^4:=by rw [← pow_mul]
            exact hrel' s 27 4 (by decide) (by decide) h27
          have hstep2:(if h2l:bStep (listOfFn6 C) (C s) < 6 then
              !(sh.comp s == sh.comp ⟨bStep (listOfFn6 C) (C s),h2l⟩ &&
                (sh.off s:ℤ) - 4 ≤ (sh.off ⟨bStep (listOfFn6 C) (C s),h2l⟩:ℤ) &&
                (sh.off ⟨bStep (listOfFn6 C) (C s),h2l⟩:ℤ) ≤ (sh.off s:ℤ)+3) else true)=true:=by
            split_ifs with h2l
            · obtain ⟨h1l,h2eq⟩:=hbStep_lt C (C s) h2l
              set w:Fin 6:=⟨bStep (listOfFn6 C) (C s),h2l⟩
              have hw_pow:a' w^4=a' s^9:=by
                have hc1:=(hC_iff s ⟨C s,h1l⟩).mp rfl
                have hc2:=(hC_iff ⟨C s,h1l⟩ w).mp h2eq.symm
                calc a' w^4=(a' w^2)^2:=by rw [← pow_mul]
                  _=(a' ⟨C s,h1l⟩^3)^2:=by rw [← hc2]
                  _=(a' ⟨C s,h1l⟩^2)^3:=pow_right_comm ..
                  _=(a' s^3)^3:=by rw [← hc1]
                  _=a' s^9:=by rw [← pow_mul]
              simp only [Bool.not_eq_true',Bool.and_eq_false_iff,beq_eq_false_iff_ne,
                decide_eq_false_iff_not]
              by_cases hc:sh.comp s=sh.comp w
              · by_cases hlo:(sh.off s:ℤ) - 4 ≤ (sh.off w:ℤ)
                · right;intro hhi
                  by_cases hle:sh.off s ≤ sh.off w
                  · have hp:=(hsh_pow s w hc).1 hle
                    have heq:a' s^(4 * 2^(sh.off w - sh.off s))=a' s^9:=by
                      rw [mul_comm,pow_mul,← hp,hw_pow]
                    set k:=sh.off w - sh.off s
                    have hk:k ≤ 3:=by omega
                    interval_cases k
                    · exact hrel' s 4 9 (by decide) (by decide) heq
                    · exact hrel' s 8 9 (by decide) (by decide) heq
                    · exact hrel' s 16 9 (by decide) (by decide) heq
                    · exact hrel' s 32 9 (by decide) (by decide) heq
                  · have hp:=(hsh_pow s w hc).2 (by omega)
                    have heq:a' w^(9 * 2^(sh.off s - sh.off w))=a' w^4:=by
                      rw [mul_comm,pow_mul,← hp,← hw_pow]
                    set k:=sh.off s - sh.off w
                    have hk:k ≤ 4:=by omega
                    interval_cases k
                    · exact hrel' w 9 4 (by decide) (by decide) heq
                    · exact hrel' w 18 4 (by decide) (by decide) heq
                    · exact hrel' w 36 4 (by decide) (by decide) heq
                    · exact hrel' w 72 4 (by decide) (by decide) heq
                    · exact hrel' w 144 4 (by decide) (by decide) heq
                · left;right;exact hlo
              · left;left;exact hc
            · rfl
          exact ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,hbc2⟩,hstep2⟩
        exact ⟨hB_le6,hC_le6,hB_inj,hC_inj,hB_asym,hC_asym,hB_edge,hC_edge,hBC_disj,
          ht1,ht2,ht3,ht4,ht5,ht6,hb_full,hc_full⟩
      have hA_inj:∀ u₁ u₂:Fin 6,(sh.next u₁).val < 6 → sh.next u₁=sh.next u₂ → u₁=u₂:=by
        rcases hsh_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
      have hchkB:checkB sh 6 [] 0=true:=by
        rcases hsh_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact dfs_shapes_6_51_42_33.1
        · exact dfs_shapes_6_51_42_33.2.1
        · exact dfs_shapes_6_51_42_33.2.2.1
        · exact dfs_shapes_6_51_42_33.2.2.2
        · exact dfs_shapes_411_321_222.1
        · exact dfs_shapes_411_321_222.2.1
        · exact dfs_shapes_411_321_222.2.2
      have hbc_bnd:countBelow B 6+countBelow C 6 ≤ sh.bound :=
        checkB_sound sh hA_inj B C hvalid 6 le_rfl (by simpa [prefixRev,countBelow] using hchkB)
      have hcnt_eq:∀ (f:Fin 6 → ℕ) (P:Fin 6 → Prop) [DecidablePred P],
          (∀ i,f i < 6↔P (σ i)) →
          countBelow f 6=((univ:Finset (Fin 6)).filter P).card:=by
        intro f P _ hiff
        have h1:countBelow f 6=((univ:Finset (Fin 6)).filter fun i=>f i < 6).card:=by
          have h:=range_filter_length_eq_fin_card 6 (fun i=>decide (f i < 6))
          unfold countBelow
          simpa using h
        rw [h1]
        refine Finset.card_bij (fun i _=>σ i) ?_ ?_ ?_
        · intro i hi;exact mem_filter.mpr ⟨mem_univ _,(hiff i).mp (mem_filter.mp hi).2⟩
        · intro i₁ _ i₂ _ h;exact σ.injective h
        · intro j hj
          refine ⟨σ.symm j,mem_filter.mpr ⟨mem_univ _,(hiff (σ.symm j)).mpr ?_⟩,σ.apply_symm_apply j⟩
          simpa using (mem_filter.mp hj).2
      have hB_eq:countBelow B 6=cntB :=
        hcnt_eq B hasB fun i=>by
          rw [hB_lt6_iff i];constructor
          · rintro ⟨j,hj⟩;exact ⟨σ j,hj⟩
          · rintro ⟨j,hj⟩;exact ⟨σ.symm j,by simpa [a'] using hj⟩
      have hC_eq:countBelow C 6=cntC :=
        hcnt_eq C hasC fun i=>by
          rw [hC_lt6_iff i];constructor
          · rintro ⟨j,hj⟩;exact ⟨σ j,hj⟩
          · rintro ⟨j,hj⟩;exact ⟨σ.symm j,by simpa [a'] using hj⟩
      omega
  exact exists_perm_six_of_sum_le_29 a (show ∑ p∈incPairs,(slots p).card ≤ 29 by omega)
private theorem exists_perm_six_single_class {G:Type*} [CommGroup G] [Finite G]
    (hsmall:∀ g:G,orderOf g∉Icc 2 7) (a:Fin 6 → G) (ha:Function.Injective a)
    (hclass:∀ i,zpowers (a i)=zpowers (a 0)) :
    ∃ σ:Equiv.Perm (Fin 6),Function.Injective (fun i:Fin 6=>a (σ i)^(i.val+1)):=by
  have hmem (i:Fin 6):a i∈zpowers (a 0):=(hclass i) ▸ mem_zpowers (a i)
  have hbase:a 0≠1:=by
    intro hx
    have h:=hmem 1
    rw [hx,zpowers_one_eq_bot,mem_bot] at h
    exact ha.ne (show (0:Fin 6)≠1 by decide) (hx.trans h.symm)
  have hord_eq (i:Fin 6):orderOf (a i)=orderOf (a 0):=Nat.dvd_antisymm
    (orderOf_dvd_of_mem_zpowers (hmem i))
    (orderOf_dvd_of_mem_zpowers ((hclass i).symm ▸ mem_zpowers (a 0)))
  rcases order_cases_six hsmall hbase with h | h | h | h | h | h | h | h
  · exact exists_perm_six_small_order a ha hclass (by simp [h])
  · exact exists_perm_six_small_order a ha hclass (by simp [h])
  · exact exists_perm_six_small_order a ha hclass (by simp [h])
  · exact exists_perm_six_small_order a ha hclass (by simp [h])
  · exact exists_perm_six_small_order a ha hclass (by simp [h])
  · exact exists_perm_six_small_order a ha hclass (by simp [h])
  · exact exists_perm_six_small_order a ha hclass (by simp [h])
  · exact exists_perm_six_large_order hsmall a ha fun i=>(hord_eq i).symm ▸ h
private theorem main_H2:OMA.R_arxiv_1811_10503_R2_H1_R1.H2:=by
  intro G _ _ hsmall A hA hblocked
  classical
  let e:A ≃ Fin 6:=Fintype.equivFinOfCardEq (by simpa using hA)
  let a:Fin 6 → G:=fun i=>(e.symm i).val
  have ha:Function.Injective a:=fun _ _ h=>e.symm.injective (Subtype.ext h)
  have harange:Set.range a=(A:Set G):=by
    ext g;constructor
    · rintro ⟨i,rfl⟩;exact (e.symm i).property
    · intro hg;exact ⟨e ⟨g,hg⟩,by simp [a]⟩
  have hcompanion (i:Fin 6):∃ j,i≠j∧zpowers (a i)=zpowers (a j):=by
    obtain ⟨g,hg,hgi,k,hk,hk6,he⟩:=hblocked (a i) (e.symm i).property
    have hg':g∈Set.range a:=harange ▸ hg
    obtain ⟨j,hj⟩:=hg'
    refine ⟨j,?_,?_⟩
    · rintro rfl;exact hgi hj.symm
    · apply zpowers_eq_of_small_power_collision (n:=6) hsmall
        (i:=6) (j:=k) (by decide) (by decide) (by omega) (by omega)
      rwa [hj]
  rcases partition_six (fun i=>zpowers (a i)) hcompanion with
    hsingle | ⟨σ,h01,h23,h34,h45,hsep⟩ | ⟨σ,h01,h12,h34,h45,hsep⟩ |
    ⟨σ,h01,h23,h45,hs02,hs04,hs24⟩
  ·
    obtain ⟨τ,hτ⟩:=exists_perm_six_single_class hsmall a ha hsingle
    refine ⟨a ∘ τ,ha.comp τ.injective,?_,hτ⟩
    rw [Set.range_comp,τ.surjective.range_eq,Set.image_univ,harange]
  ·
    let x:=a (σ 0)
    let y:=a (σ 1)
    have hxy:x≠y:=(ha.comp σ.injective).ne (by decide)
    have hor:=either_pair_orientation (n:=6) hsmall hxy (r:=1) (s:=6) (by decide) (by decide)
    let p1:G:=if x^1≠y^6 then x else y
    let p6:G:=if x^1≠y^6 then y else x
    have hp16:p1^1≠p6^6:=by
      by_cases h:x^1≠y^6
      · dsimp only [p1,p6];rw [if_pos h,if_pos h];exact h
      · dsimp only [p1,p6];rw [if_neg h,if_neg h];exact hor.resolve_left h
    have hp_pair:(p1=x∧p6=y)∨(p1=y∧p6=x):=by
      dsimp [p1,p6];split_ifs <;> simp
    let q:Fin 4 → G:=fun j=>a (σ ⟨j.val+2,by omega⟩)
    have hq_inj:Function.Injective q:=fun i j h=>by
      have hfin:=σ.injective (ha h)
      have hv:=congrArg Fin.val hfin
      dsimp at hv;exact Fin.ext (by omega)
    have hq_class (j:Fin 4):zpowers (q j)=zpowers (q 0):=by
      fin_cases j
      · rfl
      · exact h23.symm
      · exact (h23.trans h34).symm
      · exact (h23.trans (h34.trans h45)).symm
    obtain ⟨τ,hτ⟩:=exists_perm_four_slots2345 hsmall q hq_inj hq_class
    let b:Fin 6 → G:=fun i =>
      if i=0 then p1
      else if h:i.val < 5 then q (τ ⟨i.val - 1,by omega⟩)
      else p6
    have hb_class (i:Fin 6) :
        (i=0∨i=5) → zpowers (b i)=zpowers x:=by
      rintro (rfl | rfl) <;> rcases hp_pair with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
        simp [b,h1,h2,x,y,h01.symm]
    have hb_class_mid (i:Fin 6) (hi0:i≠0) (hi5:i≠5) :
        zpowers (b i)=zpowers (a (σ 2)):=by
      have hlt:i.val < 5:=by have:=i.isLt;omega
      simp only [b,hi0,↓reduceIte,hlt,↓reduceDIte]
      exact hq_class _
    have hb_inj:Function.Injective b:=by
      intro i j hij
      by_cases hi:i=0∨i=5
      · by_cases hj:j=0∨j=5
        · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
          · rfl
          · exfalso;rcases hp_pair with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> simp [b,h1,h2] at hij
            · exact hxy hij
            · exact hxy hij.symm
          · exfalso;rcases hp_pair with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> simp [b,h1,h2] at hij
            · exact hxy hij.symm
            · exact hxy hij
          · rfl
        · exfalso
          have hj0:j≠0:=fun h=>hj (Or.inl h)
          have hj5:j≠5:=fun h=>hj (Or.inr h)
          exact hsep ((hb_class i hi).symm.trans ((congrArg zpowers hij).trans (hb_class_mid j hj0 hj5)))
      · by_cases hj:j=0∨j=5
        · exfalso
          have hi0:i≠0:=fun h=>hi (Or.inl h)
          have hi5:i≠5:=fun h=>hi (Or.inr h)
          exact hsep ((hb_class j hj).symm.trans ((congrArg zpowers hij.symm).trans (hb_class_mid i hi0 hi5)))
        · have hi0:i≠0:=fun h=>hi (Or.inl h)
          have hi5:i≠5:=fun h=>hi (Or.inr h)
          have hj0:j≠0:=fun h=>hj (Or.inl h)
          have hj5:j≠5:=fun h=>hj (Or.inr h)
          have hi_lt:i.val < 5:=by have:=i.isLt;omega
          have hj_lt:j.val < 5:=by have:=j.isLt;omega
          simp only [b,hi0,hj0,↓reduceIte,hi_lt,hj_lt,↓reduceDIte] at hij
          have hv:=congrArg Fin.val (τ.injective (hq_inj hij))
          dsimp at hv;exact Fin.ext (by omega)
    have hb_range:Set.range b=(A:Set G):=by
      have hr:Set.range (a ∘ σ)=(A:Set G):=by
        rw [Set.range_comp,σ.surjective.range_eq,Set.image_univ,harange]
      rw [← hr]
      ext g;constructor
      · rintro ⟨i,rfl⟩
        by_cases hi0:i=0
        · subst hi0;rcases hp_pair with ⟨h1,_⟩ | ⟨h1,_⟩ <;> simp [b,h1,x,y]
        · by_cases hi5:i=5
          · subst hi5;rcases hp_pair with ⟨_,h2⟩ | ⟨_,h2⟩ <;> simp [b,h2,x,y]
          · have hlt:i.val < 5:=by have:=i.isLt;omega
            simp only [b,hi0,↓reduceIte,hlt,↓reduceDIte]
            exact ⟨⟨(τ ⟨i.val - 1,by omega⟩).val+2,by omega⟩,rfl⟩
      · rintro ⟨k,rfl⟩
        by_cases hk0:k=0
        · subst hk0;rcases hp_pair with ⟨h1,_⟩ | ⟨_,h2⟩
          · exact ⟨0,by simp [b,h1,x]⟩
          · exact ⟨5,by simp [b,h2,x]⟩
        · by_cases hk1:k=1
          · subst hk1;rcases hp_pair with ⟨_,h2⟩ | ⟨h1,_⟩
            · exact ⟨5,by simp [b,h2,y]⟩
            · exact ⟨0,by simp [b,h1,y]⟩
          · have hk_ge:2 ≤ k.val:=by have:=k.isLt;omega
            have hk_lt:k.val < 6:=k.isLt
            let j:Fin 4:=τ.symm ⟨k.val - 2,by omega⟩
            refine ⟨⟨j.val+1,by omega⟩,?_⟩
            have hne0:(⟨j.val+1,by omega⟩:Fin 6)≠0:=by
              intro h;have:=congrArg Fin.val h;dsimp at this;omega
            have hlt5:(⟨j.val+1,by omega⟩:Fin 6).val < 5:=by dsimp;omega
            simp only [b,hne0,↓reduceIte,hlt5,↓reduceDIte,Nat.add_sub_cancel,Fin.eta,
              Equiv.apply_symm_apply,j,q]
            congr 2;exact Fin.ext (by dsimp;omega)
    have hb_pow:Function.Injective (fun i:Fin 6=>b i^(i.val+1)):=by
      intro i j hij
      dsimp only at hij
      have hzp:=zpowers_eq_of_small_power_collision (n:=6) hsmall
        (by omega) (by have:=i.isLt;omega) (by omega) (by have:=j.isLt;omega) hij
      by_cases hi:i=0∨i=5
      · by_cases hj:j=0∨j=5
        · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
          · rfl
          · exact (hp16 (by simpa [b] using hij)).elim
          · exact (hp16 (by simpa [b] using hij.symm)).elim
          · rfl
        · exfalso
          exact hsep ((hb_class i hi).symm.trans (hzp.trans (hb_class_mid j (fun h=>hj (Or.inl h)) (fun h=>hj (Or.inr h)))))
      · by_cases hj:j=0∨j=5
        · exfalso
          exact hsep ((hb_class j hj).symm.trans (hzp.symm.trans (hb_class_mid i (fun h=>hi (Or.inl h)) (fun h=>hi (Or.inr h)))))
        · have hi0:i≠0:=fun h=>hi (Or.inl h)
          have hi5:i≠5:=fun h=>hi (Or.inr h)
          have hj0:j≠0:=fun h=>hj (Or.inl h)
          have hj5:j≠5:=fun h=>hj (Or.inr h)
          have hi_lt:i.val < 5:=by have:=i.isLt;omega
          have hj_lt:j.val < 5:=by have:=j.isLt;omega
          simp only [b,hi0,hj0,↓reduceIte,hi_lt,hj_lt,↓reduceDIte] at hij
          have heq_i:i.val+1=(i.val - 1)+2:=by omega
          have heq_j:j.val+1=(j.val - 1)+2:=by omega
          rw [heq_i,heq_j] at hij
          have hfin:(⟨i.val - 1,by omega⟩:Fin 4)=⟨j.val - 1,by omega⟩:=hτ hij
          have hv:=congrArg Fin.val hfin
          dsimp at hv;exact Fin.ext (by omega)
    exact ⟨b,hb_inj,hb_range,hb_pow⟩
  ·
    let t1:Fin 3 → G:=fun j=>a (σ ⟨j.val,by omega⟩)
    let t2:Fin 3 → G:=fun j=>a (σ ⟨j.val+3,by omega⟩)
    have ht1_inj:Function.Injective t1:=fun i j h=>by
      have hv:=congrArg Fin.val (σ.injective (ha h));dsimp at hv;exact Fin.ext hv
    have ht2_inj:Function.Injective t2:=fun i j h=>by
      have hv:=congrArg Fin.val (σ.injective (ha h));dsimp at hv;exact Fin.ext (by omega)
    have ht1_c (j:Fin 3):zpowers (t1 j)=zpowers (t1 0):=by
      fin_cases j
      · rfl
      · exact h01.symm
      · exact (h01.trans h12).symm
    have ht2_c (j:Fin 3):zpowers (t2 j)=zpowers (t2 0):=by
      fin_cases j
      · rfl
      · exact h34.symm
      · exact (h34.trans h45).symm
    obtain ⟨τ₁,hτ₁⟩:=exists_perm_three_slots123 hsmall t1 ht1_inj ht1_c
    obtain ⟨τ₂,hτ₂⟩:=exists_perm_three_slots456 hsmall t2 ht2_inj ht2_c
    let b:Fin 6 → G:=fun i =>
      if h:i.val < 3 then t1 (τ₁ ⟨i.val,h⟩) else t2 (τ₂ ⟨i.val - 3,by omega⟩)
    have hb_inj:Function.Injective b:=by
      intro i j hij
      dsimp [b] at hij
      split_ifs at hij with hi hj hj
      · have hv:=congrArg Fin.val (τ₁.injective (ht1_inj hij));dsimp at hv;exact Fin.ext hv
      · exact (hsep ((ht1_c _).symm.trans ((congrArg zpowers hij).trans (ht2_c _)))).elim
      · exact (hsep ((ht1_c _).symm.trans ((congrArg zpowers hij.symm).trans (ht2_c _)))).elim
      · have hv:=congrArg Fin.val (τ₂.injective (ht2_inj hij));dsimp at hv;exact Fin.ext (by omega)
    have hb_range:Set.range b=(A:Set G):=by
      have hr:Set.range (a ∘ σ)=(A:Set G):=by
        rw [Set.range_comp,σ.surjective.range_eq,Set.image_univ,harange]
      rw [← hr]
      ext g;constructor
      · rintro ⟨i,rfl⟩
        dsimp [b];split_ifs with hi
        · exact ⟨⟨(τ₁ ⟨i.val,hi⟩).val,by omega⟩,rfl⟩
        · exact ⟨⟨(τ₂ ⟨i.val - 3,by omega⟩).val+3,by omega⟩,rfl⟩
      · rintro ⟨k,rfl⟩
        by_cases hk:k.val < 3
        · let j:Fin 3:=τ₁.symm ⟨k.val,hk⟩
          refine ⟨⟨j.val,by omega⟩,?_⟩
          simp [b,j.isLt,j,t1]
        · let j:Fin 3:=τ₂.symm ⟨k.val - 3,by omega⟩
          refine ⟨⟨j.val+3,by omega⟩,?_⟩
          have hnot:¬ (j.val+3 < 3):=by omega
          simp only [b,hnot,↓reduceDIte,Nat.add_sub_cancel,Fin.eta,Equiv.apply_symm_apply,j,t2]
          congr 2;exact Fin.ext (by dsimp;omega)
    have hb_pow:Function.Injective (fun i:Fin 6=>b i^(i.val+1)):=by
      intro i j hij
      dsimp only at hij
      have hzp:=zpowers_eq_of_small_power_collision (n:=6) hsmall
        (by omega) (by have:=i.isLt;omega) (by omega) (by have:=j.isLt;omega) hij
      dsimp [b] at hij hzp
      split_ifs at hij hzp with hi hj hj
      · have hfin:(⟨i.val,hi⟩:Fin 3)=⟨j.val,hj⟩:=hτ₁ hij
        have hv:=congrArg Fin.val hfin
        dsimp at hv;exact Fin.ext hv
      · exact (hsep ((ht1_c _).symm.trans (hzp.trans (ht2_c _)))).elim
      · exact (hsep ((ht1_c _).symm.trans (hzp.symm.trans (ht2_c _)))).elim
      · have heq_i:i.val+1=(i.val - 3)+4:=by omega
        have heq_j:j.val+1=(j.val - 3)+4:=by omega
        rw [heq_i,heq_j] at hij
        have hfin:(⟨i.val - 3,by omega⟩:Fin 3)=⟨j.val - 3,by omega⟩:=hτ₂ hij
        have hv:=congrArg Fin.val hfin
        dsimp at hv;exact Fin.ext (by omega)
    exact ⟨b,hb_inj,hb_range,hb_pow⟩
  ·
    let lo:Fin 3 → Fin 6:=fun j=>⟨2 * j.val,by have:=j.isLt;omega⟩
    let hi:Fin 3 → Fin 6:=fun j=>⟨2 * j.val+1,by have:=j.isLt;omega⟩
    let x:Fin 3 → G:=a ∘ σ ∘ lo
    let y:Fin 3 → G:=a ∘ σ ∘ hi
    have hne (j:Fin 3):x j≠y j:=by
      apply (ha.comp σ.injective).ne
      intro h;have hv:=congrArg Fin.val h;dsimp [lo,hi] at hv;omega
    have hsame (j:Fin 3):zpowers (x j)=zpowers (y j):=by
      fin_cases j
      · exact h01
      · exact h23
      · exact h45
    have hdistinct (i j:Fin 3) (hij:i≠j):zpowers (x i)≠zpowers (x j):=by
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hs02
      · exact hs04
      · exact hs02.symm
      · exact (hij rfl).elim
      · exact hs24
      · exact hs04.symm
      · exact hs24.symm
      · exact (hij rfl).elim
    have hr:Set.range x ∪ Set.range y=Set.range (a ∘ σ):=by
      ext g;constructor
      · rintro (⟨j,rfl⟩ | ⟨j,rfl⟩)
        · exact ⟨lo j,rfl⟩
        · exact ⟨hi j,rfl⟩
      · rintro ⟨i,rfl⟩
        fin_cases i
        · exact Or.inl ⟨0,rfl⟩
        · exact Or.inr ⟨0,rfl⟩
        · exact Or.inl ⟨1,rfl⟩
        · exact Or.inr ⟨1,rfl⟩
        · exact Or.inl ⟨2,rfl⟩
        · exact Or.inr ⟨2,rfl⟩
    rw [Set.range_comp a (σ:Fin 6 → Fin 6),σ.surjective.range_eq,Set.image_univ,harange] at hr
    obtain ⟨b,hb,hbr,hpow⟩:=exists_distinct_powers_of_pairs 3 hsmall x y hne hsame hdistinct
    exact ⟨b,hb,hbr.trans hr,hpow⟩
end OMA.SunSix
theorem solution:OMA.R_arxiv_1811_10503_R2_H1_R1.H2 :=
  OMA.SunSix.main_H2
end ChildH2
namespace ChildH3
namespace OMA.SunSeven
open Finset Subgroup OMA.SunPowerPermutation
private def fn3 (p0 p1 p2:Fin 3):Fin 3 → Fin 3
  | ⟨0,_⟩=>p0
  | ⟨1,_⟩=>p1
  | ⟨2,_⟩=>p2
private def perm3OfPair (f finv:Fin 3 → Fin 3)
    (h1:∀ i,finv (f i)=i) (h2:∀ i,f (finv i)=i):Equiv.Perm (Fin 3) :=
  ⟨f,finv,h1,h2⟩
private def permList3:List (Equiv.Perm (Fin 3)) :=
  [perm3OfPair (fn3 1 0 2) (fn3 1 0 2) (by decide) (by decide),
    perm3OfPair (fn3 1 2 0) (fn3 2 0 1) (by decide) (by decide),
    perm3OfPair (fn3 0 2 1) (fn3 0 2 1) (by decide) (by decide)]
private def fn4 (p0 p1 p2 p3:Fin 4):Fin 4 → Fin 4
  | ⟨0,_⟩=>p0
  | ⟨1,_⟩=>p1
  | ⟨2,_⟩=>p2
  | ⟨3,_⟩=>p3
private def perm4OfPair (f finv:Fin 4 → Fin 4)
    (h1:∀ i,finv (f i)=i) (h2:∀ i,f (finv i)=i):Equiv.Perm (Fin 4) :=
  ⟨f,finv,h1,h2⟩
private def permList4:List (Equiv.Perm (Fin 4)) :=
  [perm4OfPair (fn4 3 1 0 2) (fn4 2 1 3 0) (by decide) (by decide),
    perm4OfPair (fn4 0 3 1 2) (fn4 0 2 3 1) (by decide) (by decide),
    perm4OfPair (fn4 0 3 2 1) (fn4 0 3 2 1) (by decide) (by decide),
    perm4OfPair (fn4 1 3 2 0) (fn4 3 0 2 1) (by decide) (by decide),
    perm4OfPair (fn4 0 1 3 2) (fn4 0 1 3 2) (by decide) (by decide)]
private def fn5 (p0 p1 p2 p3 p4:Fin 5):Fin 5 → Fin 5
  | ⟨0,_⟩=>p0
  | ⟨1,_⟩=>p1
  | ⟨2,_⟩=>p2
  | ⟨3,_⟩=>p3
  | ⟨4,_⟩=>p4
private def perm5OfPair (f finv:Fin 5 → Fin 5)
    (h1:∀ i,finv (f i)=i) (h2:∀ i,f (finv i)=i):Equiv.Perm (Fin 5) :=
  ⟨f,finv,h1,h2⟩
private def permList5:List (Equiv.Perm (Fin 5)) :=
  [perm5OfPair (fn5 4 3 1 2 0) (fn5 4 2 3 1 0) (by decide) (by decide),
    perm5OfPair (fn5 4 3 2 1 0) (fn5 4 3 2 1 0) (by decide) (by decide),
    perm5OfPair (fn5 3 4 1 2 0) (fn5 4 2 3 0 1) (by decide) (by decide),
    perm5OfPair (fn5 1 0 2 3 4) (fn5 1 0 2 3 4) (by decide) (by decide),
    perm5OfPair (fn5 2 1 0 3 4) (fn5 2 1 0 3 4) (by decide) (by decide),
    perm5OfPair (fn5 2 0 3 4 1) (fn5 1 4 0 2 3) (by decide) (by decide),
    perm5OfPair (fn5 2 3 1 4 0) (fn5 4 2 0 1 3) (by decide) (by decide)]
private def fn7 (p0 p1 p2 p3 p4 p5 p6:Fin 7):Fin 7 → Fin 7
  | ⟨0,_⟩=>p0
  | ⟨1,_⟩=>p1
  | ⟨2,_⟩=>p2
  | ⟨3,_⟩=>p3
  | ⟨4,_⟩=>p4
  | ⟨5,_⟩=>p5
  | ⟨6,_⟩=>p6
private def perm7OfPair (f finv:Fin 7 → Fin 7)
    (h1:∀ i,finv (f i)=i) (h2:∀ i,f (finv i)=i):Equiv.Perm (Fin 7) :=
  ⟨f,finv,h1,h2⟩
private theorem order_coprime_eight {G:Type*} [Group G] [Finite G]
    (hsmall:∀ g:G,orderOf g∉Icc 2 8) (x:G) {u:ℕ} (hu:0 < u) (hu8:u ≤ 8) :
    (orderOf x).Coprime u:=by
  by_contra hn
  obtain ⟨p,hp,hpd,hpu⟩:=Nat.Prime.not_coprime_iff_dvd.mp hn
  have hx0:orderOf x≠0:=(isOfFinOrder_of_finite x).orderOf_pos.ne'
  apply hsmall (x^(orderOf x / p))
  rw [orderOf_pow_orderOf_div hx0 hpd]
  exact mem_Icc.mpr ⟨hp.two_le,(Nat.le_of_dvd hu hpu).trans hu8⟩
private def smallPrimes7:List ℕ:=[11,13,17,19,23,29,31,37,41,43,47]
private theorem order_cases_seven {G:Type*} [Group G] [Finite G]
    (hsmall:∀ g:G,orderOf g∉Icc 2 8) {x:G} (hx:x≠1) :
    orderOf x∈smallPrimes7∨48 < orderOf x:=by
  let d:=orderOf x
  have hpos:0 < d:=(isOfFinOrder_of_finite x).orderOf_pos
  have hne:d≠1:=fun h=>hx (orderOf_eq_one_iff.mp h)
  have hgt:8 < d:=by
    by_contra! h
    exact hsmall x (mem_Icc.mpr ⟨by omega,h⟩)
  have h2:d.Coprime 2:=order_coprime_eight hsmall x (u:=2) (by decide) (by decide)
  have h3:d.Coprime 3:=order_coprime_eight hsmall x (u:=3) (by decide) (by decide)
  have h5:d.Coprime 5:=order_coprime_eight hsmall x (u:=5) (by decide) (by decide)
  have h7:d.Coprime 7:=order_coprime_eight hsmall x (u:=7) (by decide) (by decide)
  by_cases hl:48 < d
  · exact Or.inr hl
  have hfin:∀ u:Fin 49,8 < u.val → u.val.Coprime 2 → u.val.Coprime 3 →
      u.val.Coprime 5 → u.val.Coprime 7 → u.val∈smallPrimes7:=by
    decide +kernel
  exact Or.inl (hfin ⟨d,by omega⟩ hgt h2 h3 h5 h7)
private theorem order_ge_eleven {G:Type*} [Group G] [Finite G]
    (hsmall:∀ g:G,orderOf g∉Icc 2 8) {x:G} (hx:x≠1):11 ≤ orderOf x:=by
  rcases order_cases_seven hsmall hx with h | h
  · have hge:∀ d∈smallPrimes7,11 ≤ d:=by decide +kernel
    exact hge _ h
  · omega
private theorem pow_injective_of_coprime {G:Type*} [CommGroup G] [Finite G]
    (hsmall:∀ g:G,orderOf g∉Icc 2 8) {k:ℕ} (hk0:0 < k) (hk8:k ≤ 8) :
    Function.Injective (fun x:G=>x^k):=by
  intro x y h
  change x^k=y^k at h
  have hdvd:orderOf (x / y) ∣ k:=orderOf_dvd_of_pow_eq_one (by rw [div_pow,h,div_self'])
  have hcop:=order_coprime_eight hsmall (x / y) hk0 hk8
  have hord:=(Nat.gcd_eq_left hdvd).symm.trans hcop.gcd_eq_one
  exact div_eq_one.mp (orderOf_eq_one_iff.mp hord)
private theorem range_filter_length_eq_fin_card (n:ℕ) (P:Fin n → Bool) :
    ((List.range n).filter fun i=>if h:i < n then P ⟨i,h⟩ else false).length =
      ((univ:Finset (Fin n)).filter fun i=>P i=true).card:=by
  have hval:(List.finRange n).map Fin.val=List.range n:=by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2;simp
  have hmap:(List.range n).filter (fun i=>if h:i < n then P ⟨i,h⟩ else false) =
      ((List.finRange n).filter P).map Fin.val:=by
    rw [← hval,List.filter_map]
    congr 1
    apply List.filter_congr
    intro x _
    simp [x.isLt]
  rw [hmap,List.length_map]
  have hnd:((List.finRange n).filter P).Nodup:=(List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext x
  simp
private theorem partition_seven {X:Type*} [DecidableEq X] (c:Fin 7 → X)
    (hcomp:∀ i,∃ j,i≠j∧c i=c j) :
    (∀ i,c i=c 0) ∨
    (∃ σ:Equiv.Perm (Fin 7),
      c (σ 0)=c (σ 1)∧c (σ 2)=c (σ 3)∧c (σ 3)=c (σ 4)∧c (σ 4)=c (σ 5) ∧
      c (σ 5)=c (σ 6)∧c (σ 0)≠c (σ 2)) ∨
    (∃ σ:Equiv.Perm (Fin 7),
      c (σ 0)=c (σ 1)∧c (σ 1)=c (σ 2)∧c (σ 3)=c (σ 4)∧c (σ 4)=c (σ 5) ∧
      c (σ 5)=c (σ 6)∧c (σ 0)≠c (σ 3)) ∨
    (∃ σ:Equiv.Perm (Fin 7),
      c (σ 0)=c (σ 1)∧c (σ 2)=c (σ 3)∧c (σ 4)=c (σ 5)∧c (σ 5)=c (σ 6) ∧
      c (σ 0)≠c (σ 2)∧c (σ 0)≠c (σ 4)∧c (σ 2)≠c (σ 4)):=by
  have hconst_le3:∀ T:Finset (Fin 7),T.card ≤ 3 →
      (∀ i∈T,∃ j∈T,i≠j∧c i=c j) → ∀ i∈T,∀ j∈T,c i=c j:=by
    intro T hT hTc i hi j hj
    by_contra hne
    obtain ⟨i',hi',hii',hcii'⟩:=hTc i hi
    obtain ⟨j',hj',hjj',hcjj'⟩:=hTc j hj
    have hij:i≠j:=fun h=>hne (h ▸ rfl)
    have hij':i≠j':=fun h=>hne (h ▸ hcjj'.symm)
    have hi'j:i'≠j:=fun h=>hne (hcii'.trans (h ▸ rfl))
    have hi'j':i'≠j':=fun h=>hne (hcii'.trans ((congrArg c h).trans hcjj'.symm))
    have h4:({i,i',j,j'}:Finset (Fin 7)).card=4:=by
      rw [card_insert_of_notMem,card_insert_of_notMem,card_pair hjj']
      · simp [hi'j,hi'j']
      · simp [hii',hij,hij']
    have hsub:({i,i',j,j'}:Finset (Fin 7))⊆T:=by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have:=card_le_card hsub
    omega
  have hge2_of_nonempty:∀ (T:Finset (Fin 7)),T.Nonempty →
      (∀ i∈T,∃ j∈T,i≠j∧c i=c j) → 2 ≤ T.card:=by
    intro T ⟨i,hi⟩ hTc
    obtain ⟨j,hj,hij,_⟩:=hTc i hi
    have hsub:({i,j}:Finset (Fin 7))⊆T:=by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hi
      · rwa [mem_singleton.mp hx]
    have h2:({i,j}:Finset (Fin 7)).card=2:=card_pair hij
    exact h2 ▸ card_le_card hsub
  have build2:∀ (k:ℕ) (hk:k ≤ 7) (A B:Finset (Fin 7)),
      Disjoint A B → A.card=k → B.card=7 - k →
      ∃ σ:Equiv.Perm (Fin 7),
        (∀ i:Fin 7,i.val < k → σ i∈A)∧(∀ i:Fin 7,k ≤ i.val → σ i∈B):=by
    intro k hk A B hAB hA hB
    let eA:Fin k ≃ A:=(Fintype.equivFinOfCardEq (by simpa using hA)).symm
    let eB:Fin (7 - k) ≃ B:=(Fintype.equivFinOfCardEq (by simpa using hB)).symm
    let f:Fin 7 → Fin 7:=fun i =>
      if hi:i.val < k then (eA ⟨i.val,hi⟩).val else (eB ⟨i.val - k,by omega⟩).val
    have hf_inj:Function.Injective f:=by
      intro i j hij
      dsimp [f] at hij
      split_ifs at hij with hi hj hj
      · have hval:=congrArg Fin.val (eA.injective (Subtype.ext hij))
        dsimp at hval;exact Fin.ext hval
      · exact (Finset.disjoint_left.mp hAB (eA ⟨i.val,hi⟩).property
          (hij ▸ (eB ⟨j.val - k,by omega⟩).property)).elim
      · exact (Finset.disjoint_left.mp hAB (eA ⟨j.val,hj⟩).property
          (hij.symm ▸ (eB ⟨i.val - k,by omega⟩).property)).elim
      · have hval:=congrArg Fin.val (eB.injective (Subtype.ext hij))
        dsimp at hval;exact Fin.ext (by omega)
    let σ:Equiv.Perm (Fin 7) :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj,rfl⟩)
    refine ⟨σ,fun i hi=>?_,fun i hi=>?_⟩
    · change f i∈A;dsimp [f];rw [dif_pos hi];exact (eA ⟨i.val,hi⟩).property
    · change f i∈B;dsimp [f];rw [dif_neg (by omega)];exact (eB ⟨i.val - k,by omega⟩).property
  have build3_223:∀ (A B C:Finset (Fin 7)),
      Disjoint A B → Disjoint A C → Disjoint B C →
      A.card=2 → B.card=2 → C.card=3 →
      ∃ σ:Equiv.Perm (Fin 7),
        σ 0∈A∧σ 1∈A∧σ 2∈B∧σ 3∈B∧σ 4∈C∧σ 5∈C∧σ 6∈C:=by
    intro A B C hAB hAC hBC hA hB hC
    let e0:Fin 2 ≃ A:=(Fintype.equivFinOfCardEq (by simpa using hA)).symm
    let e1:Fin 2 ≃ B:=(Fintype.equivFinOfCardEq (by simpa using hB)).symm
    let e2:Fin 3 ≃ C:=(Fintype.equivFinOfCardEq (by simpa using hC)).symm
    let f:Fin 7 → Fin 7:=fun i =>
      if h0:i.val < 2 then (e0 ⟨i.val,h0⟩).val
      else if h1:i.val < 4 then (e1 ⟨i.val - 2,by omega⟩).val
      else (e2 ⟨i.val - 4,by omega⟩).val
    have hf_inj:Function.Injective f:=by
      intro i j hij
      dsimp [f] at hij
      split_ifs at hij with hi0 hj0 hj1 hj0 hi1 hj1 hi1 hj1
      · have hv:=congrArg Fin.val (e0.injective (Subtype.ext hij));dsimp at hv;exact Fin.ext hv
      · exact (Finset.disjoint_left.mp hAB (e0 _).property (hij ▸ (e1 _).property)).elim
      · exact (Finset.disjoint_left.mp hAC (e0 _).property (hij ▸ (e2 _).property)).elim
      · exact (Finset.disjoint_left.mp hAB (e0 _).property (hij.symm ▸ (e1 _).property)).elim
      · have hv:=congrArg Fin.val (e1.injective (Subtype.ext hij));dsimp at hv;exact Fin.ext (by omega)
      · exact (Finset.disjoint_left.mp hBC (e1 _).property (hij ▸ (e2 _).property)).elim
      · exact (Finset.disjoint_left.mp hAC (e0 _).property (hij.symm ▸ (e2 _).property)).elim
      · exact (Finset.disjoint_left.mp hBC (e1 _).property (hij.symm ▸ (e2 _).property)).elim
      · have hv:=congrArg Fin.val (e2.injective (Subtype.ext hij));dsimp at hv;exact Fin.ext (by omega)
    let σ:Equiv.Perm (Fin 7) :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj,rfl⟩)
    refine ⟨σ,
      by change f 0∈A;simp [f],
      by change f 1∈A;simp [f],
      by change f 2∈B;simp [f],
      by change f 3∈B;simp [f],
      by change f 4∈C;simp [f],
      by change f 5∈C;simp [f],
      by change f 6∈C;simp [f]⟩
  by_cases hall:∀ i,c i=c 0
  · exact Or.inl hall
  let S₀:Finset (Fin 7):=univ.filter fun i=>c i=c 0
  let S₁:Finset (Fin 7):=univ.filter fun i=>c i≠c 0
  have hdisj01:Disjoint S₀ S₁:=by
    rw [Finset.disjoint_left]
    intro i hi0 hi1;exact (mem_filter.mp hi1).2 (mem_filter.mp hi0).2
  have hunion01:S₀ ∪ S₁=univ:=by
    ext i;simp only [S₀,S₁,mem_union,mem_filter,mem_univ,true_and,iff_true];exact em _
  have hsum01:S₀.card+S₁.card=7:=by
    rw [← card_union_of_disjoint hdisj01,hunion01,card_univ,Fintype.card_fin]
  have hS0_comp:∀ i∈S₀,∃ j∈S₀,i≠j∧c i=c j:=fun i hi=>by
    obtain ⟨j,hij,hcij⟩:=hcomp i
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hcij.symm.trans (mem_filter.mp hi).2⟩,hij,hcij⟩
  have hS1_comp:∀ i∈S₁,∃ j∈S₁,i≠j∧c i=c j:=fun i hi=>by
    obtain ⟨j,hij,hcij⟩:=hcomp i
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hcij ▸ (mem_filter.mp hi).2⟩,hij,hcij⟩
  have hS0_ge2:2 ≤ S₀.card:=hge2_of_nonempty S₀ ⟨0,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩ hS0_comp
  have hS1_ne:S₁.Nonempty:=by
    have:∃ i,c i≠c 0:=by by_contra! h;exact hall h
    obtain ⟨i,hi⟩:=this
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hS1_ge2:2 ≤ S₁.card:=hge2_of_nonempty S₁ hS1_ne hS1_comp
  have hS0_const:∀ i∈S₀,∀ j∈S₀,c i=c j:=fun i hi j hj =>
    (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have hS01_ne:∀ i∈S₀,∀ j∈S₁,c i≠c j:=fun i hi j hj h =>
    (mem_filter.mp hj).2 (h.symm.trans (mem_filter.mp hi).2)
  rcases (show S₀.card=5∨S₀.card=4∨S₀.card=3∨S₀.card=2 by omega) with h5 | h4 | h3 | h2
  ·
    have hS1_const:=hconst_le3 S₁ (by omega) hS1_comp
    obtain ⟨σ,hA,hB⟩:=build2 2 (by omega) S₁ S₀ hdisj01.symm (by omega) (by omega)
    refine Or.inr (Or.inl ⟨σ,?_,?_,?_,?_,?_,?_⟩)
    · exact hS1_const _ (hA 0 (by decide)) _ (hA 1 (by decide))
    · exact hS0_const _ (hB 2 (by decide)) _ (hB 3 (by decide))
    · exact hS0_const _ (hB 3 (by decide)) _ (hB 4 (by decide))
    · exact hS0_const _ (hB 4 (by decide)) _ (hB 5 (by decide))
    · exact hS0_const _ (hB 5 (by decide)) _ (hB 6 (by decide))
    · exact (hS01_ne _ (hB 2 (by decide)) _ (hA 0 (by decide))).symm
  ·
    have hS1_const:=hconst_le3 S₁ (by omega) hS1_comp
    obtain ⟨σ,hA,hB⟩:=build2 3 (by omega) S₁ S₀ hdisj01.symm (by omega) (by omega)
    refine Or.inr (Or.inr (Or.inl ⟨σ,?_,?_,?_,?_,?_,?_⟩))
    · exact hS1_const _ (hA 0 (by decide)) _ (hA 1 (by decide))
    · exact hS1_const _ (hA 1 (by decide)) _ (hA 2 (by decide))
    · exact hS0_const _ (hB 3 (by decide)) _ (hB 4 (by decide))
    · exact hS0_const _ (hB 4 (by decide)) _ (hB 5 (by decide))
    · exact hS0_const _ (hB 5 (by decide)) _ (hB 6 (by decide))
    · exact (hS01_ne _ (hB 3 (by decide)) _ (hA 0 (by decide))).symm
  ·
    obtain ⟨u,hu⟩:=hS1_ne
    let T₀:Finset (Fin 7):=S₁.filter fun i=>c i=c u
    let T₁:Finset (Fin 7):=S₁.filter fun i=>c i≠c u
    have hdisjT:Disjoint T₀ T₁:=by
      rw [Finset.disjoint_left]
      intro i hi0 hi1;exact (mem_filter.mp hi1).2 (mem_filter.mp hi0).2
    have hunionT:T₀ ∪ T₁=S₁:=by
      ext i;simp only [T₀,T₁,mem_union,mem_filter]
      constructor
      · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
      · intro h;by_cases hc:c i=c u
        · exact Or.inl ⟨h,hc⟩
        · exact Or.inr ⟨h,hc⟩
    have hsumT:T₀.card+T₁.card=4:=by
      rw [← card_union_of_disjoint hdisjT,hunionT];omega
    have hT0_comp:∀ i∈T₀,∃ j∈T₀,i≠j∧c i=c j:=fun i hi=>by
      obtain ⟨j,hj1,hij,hcij⟩:=hS1_comp i (mem_filter.mp hi).1
      exact ⟨j,mem_filter.mpr ⟨hj1,hcij.symm.trans (mem_filter.mp hi).2⟩,hij,hcij⟩
    have hT1_comp:∀ i∈T₁,∃ j∈T₁,i≠j∧c i=c j:=fun i hi=>by
      obtain ⟨j,hj1,hij,hcij⟩:=hS1_comp i (mem_filter.mp hi).1
      exact ⟨j,mem_filter.mpr ⟨hj1,hcij ▸ (mem_filter.mp hi).2⟩,hij,hcij⟩
    have hT0_ge2:2 ≤ T₀.card:=hge2_of_nonempty T₀ ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩ hT0_comp
    by_cases hT1e:T₁=∅
    · have hS1_const:∀ i∈S₁,∀ j∈S₁,c i=c j:=by
        intro i hi j hj
        have hT0eq:T₀=S₁:=by rw [← hunionT,hT1e,union_empty]
        rw [← hT0eq] at hi hj
        exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      obtain ⟨σ,hA,hB⟩:=build2 3 (by omega) S₀ S₁ hdisj01 h3 (by omega)
      refine Or.inr (Or.inr (Or.inl ⟨σ,?_,?_,?_,?_,?_,?_⟩))
      · exact hS0_const _ (hA 0 (by decide)) _ (hA 1 (by decide))
      · exact hS0_const _ (hA 1 (by decide)) _ (hA 2 (by decide))
      · exact hS1_const _ (hB 3 (by decide)) _ (hB 4 (by decide))
      · exact hS1_const _ (hB 4 (by decide)) _ (hB 5 (by decide))
      · exact hS1_const _ (hB 5 (by decide)) _ (hB 6 (by decide))
      · exact hS01_ne _ (hA 0 (by decide)) _ (hB 3 (by decide))
    · have hT1_ge2:2 ≤ T₁.card:=hge2_of_nonempty T₁ (nonempty_iff_ne_empty.mpr hT1e) hT1_comp
      have hT0_const:∀ i∈T₀,∀ j∈T₀,c i=c j:=fun i hi j hj =>
        (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      have hT1_const:=hconst_le3 T₁ (by omega) hT1_comp
      have hT0_sub:T₀⊆S₁:=filter_subset _ _
      have hT1_sub:T₁⊆S₁:=filter_subset _ _
      obtain ⟨σ,h0m,h1m,h2m,h3m,h4m,h5m,h6m⟩:=build3_223 T₀ T₁ S₀ hdisjT
        (hdisj01.symm.mono_left hT0_sub) (hdisj01.symm.mono_left hT1_sub) (by omega) (by omega) h3
      refine Or.inr (Or.inr (Or.inr ⟨σ,hT0_const _ h0m _ h1m,hT1_const _ h2m _ h3m,
        hS0_const _ h4m _ h5m,hS0_const _ h5m _ h6m,
        fun h=>(mem_filter.mp h2m).2 (h.symm.trans (mem_filter.mp h0m).2),
        (hS01_ne _ h4m _ (hT0_sub h0m)).symm,(hS01_ne _ h4m _ (hT1_sub h2m)).symm⟩))
  ·
    obtain ⟨u,hu⟩:=hS1_ne
    let T₀:Finset (Fin 7):=S₁.filter fun i=>c i=c u
    let T₁:Finset (Fin 7):=S₁.filter fun i=>c i≠c u
    have hdisjT:Disjoint T₀ T₁:=by
      rw [Finset.disjoint_left]
      intro i hi0 hi1;exact (mem_filter.mp hi1).2 (mem_filter.mp hi0).2
    have hunionT:T₀ ∪ T₁=S₁:=by
      ext i;simp only [T₀,T₁,mem_union,mem_filter]
      constructor
      · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
      · intro h;by_cases hc:c i=c u
        · exact Or.inl ⟨h,hc⟩
        · exact Or.inr ⟨h,hc⟩
    have hsumT:T₀.card+T₁.card=5:=by
      rw [← card_union_of_disjoint hdisjT,hunionT];omega
    have hT0_comp:∀ i∈T₀,∃ j∈T₀,i≠j∧c i=c j:=fun i hi=>by
      obtain ⟨j,hj1,hij,hcij⟩:=hS1_comp i (mem_filter.mp hi).1
      exact ⟨j,mem_filter.mpr ⟨hj1,hcij.symm.trans (mem_filter.mp hi).2⟩,hij,hcij⟩
    have hT1_comp:∀ i∈T₁,∃ j∈T₁,i≠j∧c i=c j:=fun i hi=>by
      obtain ⟨j,hj1,hij,hcij⟩:=hS1_comp i (mem_filter.mp hi).1
      exact ⟨j,mem_filter.mpr ⟨hj1,hcij ▸ (mem_filter.mp hi).2⟩,hij,hcij⟩
    have hT0_ge2:2 ≤ T₀.card:=hge2_of_nonempty T₀ ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩ hT0_comp
    by_cases hT1e:T₁=∅
    · have hS1_const:∀ i∈S₁,∀ j∈S₁,c i=c j:=by
        intro i hi j hj
        have hT0eq:T₀=S₁:=by rw [← hunionT,hT1e,union_empty]
        rw [← hT0eq] at hi hj
        exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      obtain ⟨σ,hA,hB⟩:=build2 2 (by omega) S₀ S₁ hdisj01 h2 (by omega)
      refine Or.inr (Or.inl ⟨σ,?_,?_,?_,?_,?_,?_⟩)
      · exact hS0_const _ (hA 0 (by decide)) _ (hA 1 (by decide))
      · exact hS1_const _ (hB 2 (by decide)) _ (hB 3 (by decide))
      · exact hS1_const _ (hB 3 (by decide)) _ (hB 4 (by decide))
      · exact hS1_const _ (hB 4 (by decide)) _ (hB 5 (by decide))
      · exact hS1_const _ (hB 5 (by decide)) _ (hB 6 (by decide))
      · exact hS01_ne _ (hA 0 (by decide)) _ (hB 2 (by decide))
    · have hT1_ge2:2 ≤ T₁.card:=hge2_of_nonempty T₁ (nonempty_iff_ne_empty.mpr hT1e) hT1_comp
      have hT0_const:∀ i∈T₀,∀ j∈T₀,c i=c j:=fun i hi j hj =>
        (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      have hT1_const:=hconst_le3 T₁ (by omega) hT1_comp
      have hT0_sub:T₀⊆S₁:=filter_subset _ _
      have hT1_sub:T₁⊆S₁:=filter_subset _ _
      rcases (show T₀.card=2∨T₀.card=3 by omega) with hT02 | hT03
      · obtain ⟨σ,h0m,h1m,h2m,h3m,h4m,h5m,h6m⟩:=build3_223 S₀ T₀ T₁
          (hdisj01.mono_right hT0_sub) (hdisj01.mono_right hT1_sub) hdisjT h2 hT02 (by omega)
        refine Or.inr (Or.inr (Or.inr ⟨σ,hS0_const _ h0m _ h1m,hT0_const _ h2m _ h3m,
          hT1_const _ h4m _ h5m,hT1_const _ h5m _ h6m,
          hS01_ne _ h0m _ (hT0_sub h2m),hS01_ne _ h0m _ (hT1_sub h4m),
          fun h=>(mem_filter.mp h4m).2 (h.symm.trans (mem_filter.mp h2m).2)⟩))
      · obtain ⟨σ,h0m,h1m,h2m,h3m,h4m,h5m,h6m⟩:=build3_223 S₀ T₁ T₀
          (hdisj01.mono_right hT1_sub) (hdisj01.mono_right hT0_sub) hdisjT.symm h2 (by omega) hT03
        refine Or.inr (Or.inr (Or.inr ⟨σ,hS0_const _ h0m _ h1m,hT1_const _ h2m _ h3m,
          hT0_const _ h4m _ h5m,hT0_const _ h5m _ h6m,
          hS01_ne _ h0m _ (hT1_sub h2m),hS01_ne _ h0m _ (hT0_sub h4m),
          fun h=>(mem_filter.mp h2m).2 (h.trans (mem_filter.mp h4m).2)⟩))
private theorem ratioSlots_123_unique :
    ∀ p q:Fin 3 × Fin 3,p.1≠p.2 → q.1≠q.2 →
      (p.1.val+1) * (q.2.val+1)=(q.1.val+1) * (p.2.val+1) → p=q:=by
  decide +kernel
private theorem ratioSlots_345_unique :
    ∀ p q:Fin 3 × Fin 3,p.1≠p.2 → q.1≠q.2 →
      (p.1.val+3) * (q.2.val+3)=(q.1.val+3) * (p.2.val+3) → p=q:=by
  decide +kernel
private theorem exists_perm_three_of_le_one {G:Type*} [Group G] [DecidableEq G] (shift:ℕ)
    (a:Fin 3 → G)
    (hle:∀ p:Fin 3 × Fin 3,p.1 < p.2 →
      ((univ:Finset (Fin 3 × Fin 3)).filter fun q =>
        q.1≠q.2∧a p.1^(q.1.val+shift)=a p.2^(q.2.val+shift)).card ≤ 1) :
    ∃ σ:Equiv.Perm (Fin 3),Function.Injective (fun i:Fin 3=>a (σ i)^(i.val+shift)):=by
  classical
  let slots (p:Fin 3 × Fin 3):Finset (Fin 3 × Fin 3) :=
    univ.filter fun q=>q.1≠q.2∧a p.1^(q.1.val+shift)=a p.2^(q.2.val+shift)
  let incPairs:Finset (Fin 3 × Fin 3):=univ.filter fun p=>p.1 < p.2
  let fixed3 (p q:Fin 3 × Fin 3):Finset (Equiv.Perm (Fin 3)) :=
    univ.filter fun σ=>σ p.1=q.1∧σ p.2=q.2
  have hfix3:∀ p q:Fin 3 × Fin 3,p.1≠p.2 → q.1≠q.2 → (fixed3 p q).card=1:=by
    decide +kernel
  let bad:Finset (Equiv.Perm (Fin 3)) :=
    incPairs.biUnion fun p=>(slots p).biUnion (fixed3 p)
  have hbad_le:bad.card ≤ 3:=by
    calc
      bad.card ≤ ∑ p∈incPairs,((slots p).biUnion (fixed3 p)).card:=card_biUnion_le
      _ ≤ ∑ p∈incPairs,∑ q∈slots p,(fixed3 p q).card :=
          sum_le_sum fun p _=>card_biUnion_le
      _=∑ p∈incPairs,(slots p).card:=by
          refine sum_congr rfl fun p hp=>?_
          have hp':p.1 < p.2:=(mem_filter.mp hp).2
          rw [sum_congr rfl fun q hq=>hfix3 p q hp'.ne (mem_filter.mp hq).2.1,
            sum_const,smul_eq_mul,mul_one]
      _ ≤ ∑ _p∈incPairs,1:=sum_le_sum fun p hp=>hle p (mem_filter.mp hp).2
      _=3:=by simp [incPairs];decide +kernel
  have hall:(univ:Finset (Equiv.Perm (Fin 3))).card=6:=by
    rw [card_univ,Fintype.card_perm,Fintype.card_fin];decide
  have hsome:∃ σ:Equiv.Perm (Fin 3),σ∉bad:=by
    by_contra! hf
    have:=card_le_card (show (univ:Finset (Equiv.Perm (Fin 3)))⊆bad from fun σ _=>hf σ)
    omega
  obtain ⟨σ,hσ⟩:=hsome
  refine ⟨σ.symm,?_⟩
  intro i j h
  have hgood (u v:Fin 3) (huv:u < v) :
      a u^((σ u).val+shift)≠a v^((σ v).val+shift):=by
    intro hcol
    apply hσ
    refine mem_biUnion.mpr ⟨(u,v),mem_filter.mpr ⟨mem_univ _,huv⟩,mem_biUnion.mpr ?_⟩
    exact ⟨(σ u,σ v),mem_filter.mpr ⟨mem_univ _,σ.injective.ne huv.ne,hcol⟩,
      mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩⟩
  rcases lt_trichotomy (σ.symm i) (σ.symm j) with hij | hij | hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h)).elim
  · exact σ.symm.injective hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h.symm)).elim
private theorem exists_perm_three_slots123 {G:Type*} [CommGroup G] [Finite G]
    (hsmall:∀ g:G,orderOf g∉Icc 2 8) (a:Fin 3 → G) (ha:Function.Injective a)
    (hclass:∀ i,zpowers (a i)=zpowers (a 0)) :
    ∃ σ:Equiv.Perm (Fin 3),Function.Injective (fun i:Fin 3=>a (σ i)^(i.val+1)):=by
  classical
  have hmem (i:Fin 3):a i∈zpowers (a 0):=(hclass i) ▸ mem_zpowers (a i)
  have hbase:a 0≠1:=by
    intro hx
    have h:=hmem 1
    rw [hx,zpowers_one_eq_bot,mem_bot] at h
    exact ha.ne (show (0:Fin 3)≠1 by decide) (hx.trans h.symm)
  have hord (i:Fin 3):11 ≤ orderOf (a i):=by
    have heq:orderOf (a i)=orderOf (a 0):=Nat.dvd_antisymm
      (orderOf_dvd_of_mem_zpowers (hmem i))
      (orderOf_dvd_of_mem_zpowers ((hclass i).symm ▸ mem_zpowers (a 0)))
    rw [heq];exact order_ge_eleven hsmall hbase
  apply exists_perm_three_of_le_one 1 a
  intro p _
  rw [Finset.card_le_one]
  intro q₁ hq₁ q₂ hq₂
  have hq₁':=(mem_filter.mp hq₁).2
  have hq₂':=(mem_filter.mp hq₂).2
  have hpow:a p.1^((q₁.1.val+1) * (q₂.2.val+1)) =
      a p.1^((q₂.1.val+1) * (q₁.2.val+1)):=by
    calc
      _=(a p.1^(q₁.1.val+1))^(q₂.2.val+1):=pow_mul ..
      _=(a p.2^(q₁.2.val+1))^(q₂.2.val+1):=congrArg (·^_) hq₁'.2
      _=(a p.2^(q₂.2.val+1))^(q₁.2.val+1):=pow_right_comm ..
      _=(a p.1^(q₂.1.val+1))^(q₁.2.val+1):=congrArg (·^_) hq₂'.2.symm
      _=_:=(pow_mul ..).symm
  have hm:=pow_eq_pow_iff_modEq.mp hpow
  have hL:1 ≤ (q₁.1.val+1) * (q₂.2.val+1)∧(q₁.1.val+1) * (q₂.2.val+1) ≤ 9:=by
    have:=q₁.1.isLt;have:=q₂.2.isLt;constructor <;> nlinarith
  have hR:1 ≤ (q₂.1.val+1) * (q₁.2.val+1)∧(q₂.1.val+1) * (q₁.2.val+1) ≤ 9:=by
    have:=q₂.1.isLt;have:=q₁.2.isLt;constructor <;> nlinarith
  have ho:=hord p.1
  have hrat:(q₁.1.val+1) * (q₂.2.val+1)=(q₂.1.val+1) * (q₁.2.val+1):=by
    rcases lt_trichotomy ((q₁.1.val+1) * (q₂.2.val+1)) ((q₂.1.val+1) * (q₁.2.val+1)) with
      hlt | heq | hgt
    · have:=Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hm.dvd';omega
    · exact heq
    · have:=Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hm.symm.dvd';omega
  exact ratioSlots_123_unique q₁ q₂ hq₁'.1 hq₂'.1 hrat
private theorem triple_slots345_certificate :
    ∀ d:Fin 14,(d.val=11∨d.val=13) →
    ∀ x y:Fin d.val,1 < x.val → x.val < y.val →
      let r:Fin 3 → ℕ:=fun i=>if i=0 then 1 else if i=1 then x.val else y.val
      ∃ σ∈permList3,
        ∀ i j:Fin 3,(r (σ i) * (i.val+3)) % d.val=(r (σ j) * (j.val+3)) % d.val → i=j:=by
  decide +kernel
private theorem exists_perm_three_slots345 {G:Type*} [CommGroup G] [Finite G]
    (hsmall:∀ g:G,orderOf g∉Icc 2 8) (a:Fin 3 → G) (ha:Function.Injective a)
    (hclass:∀ i,zpowers (a i)=zpowers (a 0)) :
    ∃ σ:Equiv.Perm (Fin 3),Function.Injective (fun i:Fin 3=>a (σ i)^(i.val+3)):=by
  classical
  have hmem (i:Fin 3):a i∈zpowers (a 0):=(hclass i) ▸ mem_zpowers (a i)
  have hbase:a 0≠1:=by
    intro hx
    have h:=hmem 1
    rw [hx,zpowers_one_eq_bot,mem_bot] at h
    exact ha.ne (show (0:Fin 3)≠1 by decide) (hx.trans h.symm)
  have hord_eq (i:Fin 3):orderOf (a i)=orderOf (a 0):=Nat.dvd_antisymm
    (orderOf_dvd_of_mem_zpowers (hmem i))
    (orderOf_dvd_of_mem_zpowers ((hclass i).symm ▸ mem_zpowers (a 0)))
  by_cases hbig:16 < orderOf (a 0)
  · apply exists_perm_three_of_le_one 3 a
    intro p _
    rw [Finset.card_le_one]
    intro q₁ hq₁ q₂ hq₂
    have hq₁':=(mem_filter.mp hq₁).2
    have hq₂':=(mem_filter.mp hq₂).2
    have hpow:a p.1^((q₁.1.val+3) * (q₂.2.val+3)) =
        a p.1^((q₂.1.val+3) * (q₁.2.val+3)):=by
      calc
        _=(a p.1^(q₁.1.val+3))^(q₂.2.val+3):=pow_mul ..
        _=(a p.2^(q₁.2.val+3))^(q₂.2.val+3):=congrArg (·^_) hq₁'.2
        _=(a p.2^(q₂.2.val+3))^(q₁.2.val+3):=pow_right_comm ..
        _=(a p.1^(q₂.1.val+3))^(q₁.2.val+3):=congrArg (·^_) hq₂'.2.symm
        _=_:=(pow_mul ..).symm
    have hm:=pow_eq_pow_iff_modEq.mp hpow
    have hL:9 ≤ (q₁.1.val+3) * (q₂.2.val+3)∧(q₁.1.val+3) * (q₂.2.val+3) ≤ 25:=by
      have:=q₁.1.isLt;have:=q₂.2.isLt;constructor <;> nlinarith
    have hR:9 ≤ (q₂.1.val+3) * (q₁.2.val+3)∧(q₂.1.val+3) * (q₁.2.val+3) ≤ 25:=by
      have:=q₂.1.isLt;have:=q₁.2.isLt;constructor <;> nlinarith
    have ho:16 < orderOf (a p.1):=(hord_eq p.1).symm ▸ hbig
    have hrat:(q₁.1.val+3) * (q₂.2.val+3)=(q₂.1.val+3) * (q₁.2.val+3):=by
      rcases lt_trichotomy ((q₁.1.val+3) * (q₂.2.val+3)) ((q₂.1.val+3) * (q₁.2.val+3)) with
        hlt | heq | hgt
      · have:=Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hm.dvd';omega
      · exact heq
      · have:=Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hm.symm.dvd';omega
    exact ratioSlots_345_unique q₁ q₂ hq₁'.1 hq₂'.1 hrat
  · set d:=orderOf (a 0)
    have hde:d=11∨d=13:=by
      rcases order_cases_seven hsmall hbase with h | h
      · simp only [smallPrimes7,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with h | h | h | h | h | h | h | h | h | h | h <;> omega
      · omega
    have hd1:1 < d:=by omega
    let e:Fin d ≃ zpowers (a 0) :=
      (finCongr rfl).trans (finEquivZPowers (isOfFinOrder_of_finite (a 0)))
    let r:Fin 3 → Fin d:=fun i=>e.symm ⟨a i,hmem i⟩
    have hrep (i:Fin 3):a 0^(r i).val=a i :=
      congrArg Subtype.val (e.apply_symm_apply ⟨a i,hmem i⟩)
    have hbase_r:(r 0).val=1:=by
      have:r 0=⟨1,hd1⟩:=by
        apply e.injective;apply Subtype.ext
        change a 0^(r 0).val=a 0^(1:ℕ);rw [hrep,pow_one]
      exact congrArg Fin.val this
    have hr_inj:Function.Injective (fun i:Fin 3=>(r i).val):=fun i j h=>by
      dsimp only at h;apply ha;rw [← hrep i,← hrep j,h]
    have hr_pos (i:Fin 3):0 < (r i).val:=by
      by_contra h0
      have hv:(r i).val=0:=by omega
      have ha1:a i=1:=by rw [← hrep i,hv,pow_zero]
      have h0m:a 0∈zpowers (a i):=(hclass i).symm ▸ mem_zpowers (a 0)
      rw [ha1,zpowers_one_eq_bot,mem_bot] at h0m
      exact hbase h0m
    have hne12:(r 1).val≠(r 2).val:=hr_inj.ne (by decide)
    have hgt1 (i:Fin 3) (hi:i≠0):1 < (r i).val:=by
      have hne:(r i).val≠1:=by rw [← hbase_r];exact hr_inj.ne hi
      have:=hr_pos i;omega
    let τ:Equiv.Perm (Fin 3):=if (r 1).val < (r 2).val then Equiv.refl _ else Equiv.swap 1 2
    have hτ0:τ 0=0:=by dsimp [τ];split_ifs <;> decide
    have hτ_lt:(r (τ 1)).val < (r (τ 2)).val:=by
      dsimp [τ];split_ifs with h
      · exact h
      · simp only [Equiv.swap_apply_left,Equiv.swap_apply_right];omega
    have hτ_gt1:1 < (r (τ 1)).val:=hgt1 (τ 1) (by
      intro h;exact (by decide:(1:Fin 3)≠0) (τ.injective (h.trans hτ0.symm)))
    obtain ⟨σ,_,hσ⟩:=triple_slots345_certificate ⟨d,by omega⟩ hde (r (τ 1)) (r (τ 2))
      hτ_gt1 hτ_lt
    refine ⟨σ.trans τ,?_⟩
    intro i j h
    apply hσ i j
    have hin (k:Fin 3) :
        (if k=0 then 1 else if k=1 then (r (τ 1)).val else (r (τ 2)).val)=(r (τ k)).val:=by
      fin_cases k
      · simp [hτ0,hbase_r]
      · simp
      · simp
    change (if σ i=0 then 1 else if σ i=1 then (r (τ 1)).val else (r (τ 2)).val) *
        (i.val+3) % d =
      (if σ j=0 then 1 else if σ j=1 then (r (τ 1)).val else (r (τ 2)).val) *
        (j.val+3) % d
    rw [hin (σ i),hin (σ j)]
    change a (τ (σ i))^(i.val+3)=a (τ (σ j))^(j.val+3) at h
    rw [← hrep (τ (σ i)),← hrep (τ (σ j)),← pow_mul,← pow_mul] at h
    exact pow_eq_pow_iff_modEq.mp h
private theorem ratioSlots_4567_unique :
    ∀ p q:Fin 4 × Fin 4,p.1≠p.2 → q.1≠q.2 →
      (p.1.val+4) * (q.2.val+4)=(q.1.val+4) * (p.2.val+4) → p=q:=by
  decide +kernel
private theorem quad_slots4567_small_cert :
    ∀ d:Fin 14,(d.val=11∨d.val=13) →
    ∀ x y z:Fin d.val,1 < x.val → x.val < y.val → y.val < z.val →
      let r:Fin 4 → ℕ:=fun i =>
        if i=0 then 1 else if i=1 then x.val else if i=2 then y.val else z.val
      ∃ σ∈permList4,
        ∀ i j:Fin 4,(r (σ i) * (i.val+4)) % d.val=(r (σ j) * (j.val+4)) % d.val → i=j:=by
  decide +kernel
private theorem slots4567_mid_max_le_two :
    ∀ d:Fin 32,(d.val=17∨d.val=19∨d.val=23∨d.val=29∨d.val=31) →
    ∀ a b:Fin d.val,0 < a.val → 0 < b.val → a.val≠b.val →
      ((univ:Finset (Fin 4 × Fin 4)).filter fun q =>
        q.1≠q.2∧(a.val * (q.1.val+4)) % d.val=(b.val * (q.2.val+4)) % d.val).card ≤ 2:=by
  decide +kernel
private def pair4567Double (d a b:ℕ):Bool :=
  2 ≤ ((List.range 4).flatMap fun i=>(List.range 4).filter fun j =>
    i≠j∧(a * (i+4)) % d=(b * (j+4)) % d).length
private def nbrs4567 (d:ℕ):List ℕ :=
  (List.range d).filter fun w=>decide (1 < w) && pair4567Double d 1 w
private def noK4InNbrs4567 (d:ℕ):Bool :=
  let ns:=nbrs4567 d
  ns.all fun x=>ns.all fun y=>ns.all fun z =>
    !(decide (x < y && y < z) && pair4567Double d x y && pair4567Double d x z && pair4567Double d y z)
private theorem slots4567_mid_no_K4_fast :
    noK4InNbrs4567 17 && noK4InNbrs4567 19 && noK4InNbrs4567 23 &&
    noK4InNbrs4567 29 && noK4InNbrs4567 31=true:=by
  decide +kernel
private theorem slots4567_mid_no_K4 (d:ℕ) (hd:d=17∨d=19∨d=23∨d=29∨d=31)
    (x y z:Fin d) (hx:1 < x.val) (hxy:x.val < y.val) (hyz:y.val < z.val)
    (h1x:pair4567Double d 1 x.val=true) (h1y:pair4567Double d 1 y.val=true)
    (h1z:pair4567Double d 1 z.val=true) (hxy':pair4567Double d x.val y.val=true)
    (hxz':pair4567Double d x.val z.val=true) (hyz':pair4567Double d y.val z.val=true) :
    False:=by
  have hcert:noK4InNbrs4567 d=true:=by
    have h:=slots4567_mid_no_K4_fast
    simp only [Bool.and_eq_true] at h
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact h.1.1.1.1
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  have hx_m:x.val∈nbrs4567 d :=
    List.mem_filter.mpr ⟨List.mem_range.mpr x.isLt,by simp [hx,h1x]⟩
  have hy_m:y.val∈nbrs4567 d :=
    List.mem_filter.mpr ⟨List.mem_range.mpr y.isLt,by simp [show 1 < y.val by omega,h1y]⟩
  have hz_m:z.val∈nbrs4567 d :=
    List.mem_filter.mpr ⟨List.mem_range.mpr z.isLt,by simp [show 1 < z.val by omega,h1z]⟩
  unfold noK4InNbrs4567 at hcert
  have h1:=List.all_eq_true.mp hcert x.val hx_m
  have h2:=List.all_eq_true.mp h1 y.val hy_m
  have h3:=List.all_eq_true.mp h2 z.val hz_m
  simp only [hxy,hyz,hxy',hxz',hyz',decide_true,Bool.and_self,Bool.not_true,
    Bool.false_eq_true] at h3
private theorem pair4567Double_iff (d a b:ℕ) :
    pair4567Double d a b=true ↔
      2 ≤ ((univ:Finset (Fin 4 × Fin 4)).filter fun q =>
        q.1≠q.2∧(a * (q.1.val+4)) % d=(b * (q.2.val+4)) % d).card:=by
  have hrow (i:Fin 4) :
      ((List.range 4).filter fun j =>
        decide (i.val≠j∧(a * (i.val+4)) % d=(b * (j+4)) % d)).length =
      ((univ:Finset (Fin 4)).filter fun j =>
        i≠j∧(a * (i.val+4)) % d=(b * (j.val+4)) % d).card:=by
    have h:=range_filter_length_eq_fin_card 4
      (fun j=>decide (i≠j∧(a * (i.val+4)) % d=(b * (j.val+4)) % d))
    have hcongr :
        ((List.range 4).filter fun j =>
          decide (i.val≠j∧(a * (i.val+4)) % d=(b * (j+4)) % d)) =
        ((List.range 4).filter fun j =>
          if hj:j < 4 then decide (i≠⟨j,hj⟩∧(a * (i.val+4)) % d=(b * (j+4)) % d)
          else false):=by
      apply List.filter_congr
      intro j hj
      have hj4:j < 4:=List.mem_range.mp hj
      simp [hj4,Fin.ext_iff]
    rw [hcongr,h];simp
  have hcard :
      ((List.range 4).flatMap fun i=>(List.range 4).filter fun j =>
        decide (i≠j∧(a * (i+4)) % d=(b * (j+4)) % d)).length =
      ((univ:Finset (Fin 4 × Fin 4)).filter fun q =>
        q.1≠q.2∧(a * (q.1.val+4)) % d=(b * (q.2.val+4)) % d).card:=by
    rw [Finset.card_filter,Fintype.sum_prod_type]
    have hsum:∑ i:Fin 4,∑ j:Fin 4,
          (if i≠j∧(a * (i.val+4)) % d=(b * (j.val+4)) % d then 1 else 0) =
        ∑ i:Fin 4,((univ:Finset (Fin 4)).filter fun j =>
          i≠j∧(a * (i.val+4)) % d=(b * (j.val+4)) % d).card:=by
      refine Finset.sum_congr rfl fun i _=>?_;rw [Finset.card_filter]
    rw [hsum,Fin.sum_univ_four,← hrow 0,← hrow 1,← hrow 2,← hrow 3]
    simp [List.range_succ,List.range_zero];omega
  unfold pair4567Double
  rw [decide_eq_true_eq,hcard]
private theorem exists_perm_four_of_sum_le_11 {G:Type*} [Group G] [DecidableEq G] (shift:ℕ)
    (a:Fin 4 → G)
    (hsum:∑ p∈(univ:Finset (Fin 4 × Fin 4)).filter (fun p=>p.1 < p.2),
      ((univ:Finset (Fin 4 × Fin 4)).filter fun q =>
        q.1≠q.2∧a p.1^(q.1.val+shift)=a p.2^(q.2.val+shift)).card ≤ 11) :
    ∃ σ:Equiv.Perm (Fin 4),Function.Injective (fun i:Fin 4=>a (σ i)^(i.val+shift)):=by
  classical
  let slots (p:Fin 4 × Fin 4):Finset (Fin 4 × Fin 4) :=
    univ.filter fun q=>q.1≠q.2∧a p.1^(q.1.val+shift)=a p.2^(q.2.val+shift)
  let incPairs:Finset (Fin 4 × Fin 4):=univ.filter fun p=>p.1 < p.2
  have hsum':∑ p∈incPairs,(slots p).card ≤ 11:=hsum
  let fixed4 (p q:Fin 4 × Fin 4):Finset (Equiv.Perm (Fin 4)) :=
    univ.filter fun σ=>σ p.1=q.1∧σ p.2=q.2
  have hfix4:∀ p q:Fin 4 × Fin 4,p.1≠p.2 → q.1≠q.2 → (fixed4 p q).card=2:=by
    decide +kernel
  let bad:Finset (Equiv.Perm (Fin 4)) :=
    incPairs.biUnion fun p=>(slots p).biUnion (fixed4 p)
  have hbad_le:bad.card ≤ 22:=by
    calc
      bad.card ≤ ∑ p∈incPairs,((slots p).biUnion (fixed4 p)).card:=card_biUnion_le
      _ ≤ ∑ p∈incPairs,∑ q∈slots p,(fixed4 p q).card :=
          sum_le_sum fun p _=>card_biUnion_le
      _=∑ p∈incPairs,2 * (slots p).card:=by
          refine sum_congr rfl fun p hp=>?_
          have hp':p.1 < p.2:=(mem_filter.mp hp).2
          rw [sum_congr rfl fun q hq=>hfix4 p q hp'.ne (mem_filter.mp hq).2.1,
            sum_const,smul_eq_mul,mul_comm]
      _=2 * ∑ p∈incPairs,(slots p).card:=by rw [← mul_sum]
      _ ≤ 22:=by omega
  have hall:(univ:Finset (Equiv.Perm (Fin 4))).card=24:=by
    rw [card_univ,Fintype.card_perm,Fintype.card_fin];decide
  have hsome:∃ σ:Equiv.Perm (Fin 4),σ∉bad:=by
    by_contra! hf
    have:=card_le_card (show (univ:Finset (Equiv.Perm (Fin 4)))⊆bad from fun σ _=>hf σ)
    omega
  obtain ⟨σ,hσ⟩:=hsome
  refine ⟨σ.symm,?_⟩
  intro i j h
  have hgood (u v:Fin 4) (huv:u < v) :
      a u^((σ u).val+shift)≠a v^((σ v).val+shift):=by
    intro hcol
    apply hσ
    refine mem_biUnion.mpr ⟨(u,v),mem_filter.mpr ⟨mem_univ _,huv⟩,mem_biUnion.mpr ?_⟩
    exact ⟨(σ u,σ v),mem_filter.mpr ⟨mem_univ _,σ.injective.ne huv.ne,hcol⟩,
      mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩⟩
  rcases lt_trichotomy (σ.symm i) (σ.symm j) with hij | hij | hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h)).elim
  · exact σ.symm.injective hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h.symm)).elim
private theorem exists_perm_four_slots4567 {G:Type*} [CommGroup G] [Finite G]
    (hsmall:∀ g:G,orderOf g∉Icc 2 8) (a:Fin 4 → G) (ha:Function.Injective a)
    (hclass:∀ i,zpowers (a i)=zpowers (a 0)) :
    ∃ σ:Equiv.Perm (Fin 4),Function.Injective (fun i:Fin 4=>a (σ i)^(i.val+4)):=by
  classical
  have hmem (i:Fin 4):a i∈zpowers (a 0):=(hclass i) ▸ mem_zpowers (a i)
  have hbase:a 0≠1:=by
    intro hx
    have h:=hmem 1
    rw [hx,zpowers_one_eq_bot,mem_bot] at h
    exact ha.ne (show (0:Fin 4)≠1 by decide) (hx.trans h.symm)
  have hord_eq (i:Fin 4):orderOf (a i)=orderOf (a 0):=Nat.dvd_antisymm
    (orderOf_dvd_of_mem_zpowers (hmem i))
    (orderOf_dvd_of_mem_zpowers ((hclass i).symm ▸ mem_zpowers (a 0)))
  by_cases hbig:33 < orderOf (a 0)
  · apply exists_perm_four_of_sum_le_11 4 a
    let incPairs:Finset (Fin 4 × Fin 4):=univ.filter fun p=>p.1 < p.2
    have hle1 (p:Fin 4 × Fin 4) :
        ((univ:Finset (Fin 4 × Fin 4)).filter fun q =>
          q.1≠q.2∧a p.1^(q.1.val+4)=a p.2^(q.2.val+4)).card ≤ 1:=by
      rw [Finset.card_le_one]
      intro q₁ hq₁ q₂ hq₂
      have hq₁':=(mem_filter.mp hq₁).2
      have hq₂':=(mem_filter.mp hq₂).2
      have hpow:a p.1^((q₁.1.val+4) * (q₂.2.val+4)) =
          a p.1^((q₂.1.val+4) * (q₁.2.val+4)):=by
        calc
          _=(a p.1^(q₁.1.val+4))^(q₂.2.val+4):=pow_mul ..
          _=(a p.2^(q₁.2.val+4))^(q₂.2.val+4):=congrArg (·^_) hq₁'.2
          _=(a p.2^(q₂.2.val+4))^(q₁.2.val+4):=pow_right_comm ..
          _=(a p.1^(q₂.1.val+4))^(q₁.2.val+4):=congrArg (·^_) hq₂'.2.symm
          _=_:=(pow_mul ..).symm
      have hm:=pow_eq_pow_iff_modEq.mp hpow
      have hL:16 ≤ (q₁.1.val+4) * (q₂.2.val+4)∧(q₁.1.val+4) * (q₂.2.val+4) ≤ 49:=by
        have:=q₁.1.isLt;have:=q₂.2.isLt;constructor <;> nlinarith
      have hR:16 ≤ (q₂.1.val+4) * (q₁.2.val+4)∧(q₂.1.val+4) * (q₁.2.val+4) ≤ 49:=by
        have:=q₂.1.isLt;have:=q₁.2.isLt;constructor <;> nlinarith
      have ho:33 < orderOf (a p.1):=(hord_eq p.1).symm ▸ hbig
      have hrat:(q₁.1.val+4) * (q₂.2.val+4)=(q₂.1.val+4) * (q₁.2.val+4):=by
        rcases lt_trichotomy ((q₁.1.val+4) * (q₂.2.val+4)) ((q₂.1.val+4) * (q₁.2.val+4)) with
          hlt | heq | hgt
        · have:=Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hm.dvd';omega
        · exact heq
        · have:=Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hm.symm.dvd';omega
      exact ratioSlots_4567_unique q₁ q₂ hq₁'.1 hq₂'.1 hrat
    calc
      ∑ p∈incPairs,_ ≤ ∑ _p∈incPairs,1:=sum_le_sum fun p _=>hle1 p
      _=6:=by simp [incPairs];decide +kernel
      _ ≤ 11:=by decide
  · set d:=orderOf (a 0)
    have hd_cases:(d=11∨d=13)∨(d=17∨d=19∨d=23∨d=29∨d=31):=by
      rcases order_cases_seven hsmall hbase with h | h
      · simp only [smallPrimes7,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with h | h | h | h | h | h | h | h | h | h | h <;> omega
      · omega
    have hd1:1 < d:=by rcases hd_cases with h | h <;> omega
    let e:Fin d ≃ zpowers (a 0) :=
      (finCongr rfl).trans (finEquivZPowers (isOfFinOrder_of_finite (a 0)))
    let r:Fin 4 → Fin d:=fun i=>e.symm ⟨a i,hmem i⟩
    have hrep (i:Fin 4):a 0^(r i).val=a i :=
      congrArg Subtype.val (e.apply_symm_apply ⟨a i,hmem i⟩)
    have hbase_r:(r 0).val=1:=by
      have:r 0=⟨1,hd1⟩:=by
        apply e.injective;apply Subtype.ext
        change a 0^(r 0).val=a 0^(1:ℕ);rw [hrep,pow_one]
      exact congrArg Fin.val this
    have hr_inj:Function.Injective (fun i:Fin 4=>(r i).val):=fun i j h=>by
      dsimp only at h;apply ha;rw [← hrep i,← hrep j,h]
    have hr_pos (i:Fin 4):0 < (r i).val:=by
      by_contra h0
      have hv:(r i).val=0:=by omega
      have ha1:a i=1:=by rw [← hrep i,hv,pow_zero]
      have h0m:a 0∈zpowers (a i):=(hclass i).symm ▸ mem_zpowers (a 0)
      rw [ha1,zpowers_one_eq_bot,mem_bot] at h0m
      exact hbase h0m
    let t1:Equiv.Perm (Fin 4):=if (r 1).val < (r 2).val then 1 else Equiv.swap 1 2
    let r1:Fin 4 → Fin d:=r ∘ t1
    let t2:Equiv.Perm (Fin 4):=if (r1 2).val < (r1 3).val then 1 else Equiv.swap 2 3
    let r2:Fin 4 → Fin d:=r1 ∘ t2
    let t3:Equiv.Perm (Fin 4):=if (r2 1).val < (r2 2).val then 1 else Equiv.swap 1 2
    let τ:Equiv.Perm (Fin 4):=t3.trans (t2.trans t1)
    have hτ0:τ 0=0:=by
      have ht1:t1 0=0:=by dsimp [t1];split_ifs <;> decide
      have ht2:t2 0=0:=by dsimp [t2];split_ifs <;> decide
      have ht3:t3 0=0:=by dsimp [t3];split_ifs <;> decide
      simp [τ,ht3,ht2,ht1]
    have hr1_lt:(r1 1).val < (r1 2).val:=by
      have hne:(r 1).val≠(r 2).val:=hr_inj.ne (by decide)
      dsimp [r1,t1];split_ifs with h
      · exact h
      · simp only [Equiv.swap_apply_left,Equiv.swap_apply_right];omega
    have hr2_13:(r2 1).val < (r2 3).val:=by
      have hne:(r1 2).val≠(r1 3).val:=(hr_inj.comp t1.injective).ne (by decide)
      dsimp [r2,t2];split_ifs with h
      · simp only [Equiv.Perm.one_apply];omega
      · have h1:(Equiv.swap (2:Fin 4) 3) 1=1:=by decide
        rw [h1,Equiv.swap_apply_right];exact hr1_lt
    have hr2_23:(r2 2).val < (r2 3).val:=by
      have hne:(r1 2).val≠(r1 3).val:=(hr_inj.comp t1.injective).ne (by decide)
      dsimp [r2,t2];split_ifs with h
      · exact h
      · simp only [Equiv.swap_apply_left,Equiv.swap_apply_right];omega
    have hτ12:(r (τ 1)).val < (r (τ 2)).val:=by
      have hne:(r2 1).val≠(r2 2).val :=
        ((hr_inj.comp t1.injective).comp t2.injective).ne (by decide)
      change (r2 (t3 1)).val < (r2 (t3 2)).val
      dsimp [t3];split_ifs with h
      · exact h
      · simp only [Equiv.swap_apply_left,Equiv.swap_apply_right];omega
    have hτ23:(r (τ 2)).val < (r (τ 3)).val:=by
      have h3:t3 3=3:=by dsimp [t3];split_ifs <;> decide
      change (r2 (t3 2)).val < (r2 (t3 3)).val
      rw [h3]
      dsimp [t3];split_ifs with h
      · exact hr2_23
      · rw [Equiv.swap_apply_right];exact hr2_13
    have hτ1_gt1:1 < (r (τ 1)).val:=by
      have hne:(r (τ 1)).val≠1:=by
        rw [← hbase_r]
        exact hr_inj.ne (fun h=>(by decide:(1:Fin 4)≠0) (τ.injective (h.trans hτ0.symm)))
      have:=hr_pos (τ 1);omega
    rcases hd_cases with hde | hde
    · obtain ⟨σ,_,hσ⟩:=quad_slots4567_small_cert ⟨d,by omega⟩ hde (r (τ 1)) (r (τ 2)) (r (τ 3))
        hτ1_gt1 hτ12 hτ23
      refine ⟨σ.trans τ,?_⟩
      intro i j h
      apply hσ i j
      have hin (k:Fin 4) :
          (if k=0 then 1 else if k=1 then (r (τ 1)).val
            else if k=2 then (r (τ 2)).val else (r (τ 3)).val)=(r (τ k)).val:=by
        fin_cases k
        · simp [hτ0,hbase_r]
        · simp
        · simp
        · simp
      change (if σ i=0 then 1 else if σ i=1 then (r (τ 1)).val
          else if σ i=2 then (r (τ 2)).val else (r (τ 3)).val) * (i.val+4) % d =
        (if σ j=0 then 1 else if σ j=1 then (r (τ 1)).val
          else if σ j=2 then (r (τ 2)).val else (r (τ 3)).val) * (j.val+4) % d
      rw [hin (σ i),hin (σ j)]
      change a (τ (σ i))^(i.val+4)=a (τ (σ j))^(j.val+4) at h
      rw [← hrep (τ (σ i)),← hrep (τ (σ j)),← pow_mul,← pow_mul] at h
      exact pow_eq_pow_iff_modEq.mp h
    · apply exists_perm_four_of_sum_le_11 4 a
      let slots (p:Fin 4 × Fin 4):Finset (Fin 4 × Fin 4) :=
        univ.filter fun q=>q.1≠q.2∧a p.1^(q.1.val+4)=a p.2^(q.2.val+4)
      let incPairs:Finset (Fin 4 × Fin 4):=univ.filter fun p=>p.1 < p.2
      have hslot_eq (i j:Fin 4) :
          slots (i,j)=univ.filter fun q:Fin 4 × Fin 4 =>
            q.1≠q.2∧((r i).val * (q.1.val+4)) % d=((r j).val * (q.2.val+4)) % d:=by
        ext q
        simp only [slots,mem_filter,mem_univ,true_and]
        constructor <;> rintro ⟨hne,heq⟩ <;> refine ⟨hne,?_⟩
        · rw [← hrep i,← hrep j,← pow_mul,← pow_mul] at heq
          exact pow_eq_pow_iff_modEq.mp heq
        · rw [← hrep i,← hrep j,← pow_mul,← pow_mul]
          exact pow_eq_pow_iff_modEq.mpr heq
      have hle2 (p:Fin 4 × Fin 4) (hp:p.1 < p.2):(slots p).card ≤ 2:=by
        rw [hslot_eq p.1 p.2]
        exact slots4567_mid_max_le_two ⟨d,by omega⟩ hde (r p.1) (r p.2)
          (hr_pos p.1) (hr_pos p.2) (hr_inj.ne hp.ne)
      have hex_le1:∃ p∈incPairs,(slots p).card ≤ 1:=by
        by_contra! hall2
        have hsymm (i j:Fin 4) (hij:i≠j):2 ≤ (slots (i,j)).card:=by
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact hall2 (i,j) (mem_filter.mpr ⟨mem_univ _,hlt⟩)
          · have h2:=hall2 (j,i) (mem_filter.mpr ⟨mem_univ _,hgt⟩)
            have hcard:(slots (i,j)).card=(slots (j,i)).card:=by
              refine Finset.card_bij (fun q _=>(q.2,q.1)) ?_ ?_ ?_
              · intro q hq;have hq':=(mem_filter.mp hq).2
                exact mem_filter.mpr ⟨mem_univ _,hq'.1.symm,hq'.2.symm⟩
              · intro q₁ _ q₂ _ h;exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
              · intro q hq;have hq':=(mem_filter.mp hq).2
                exact ⟨(q.2,q.1),mem_filter.mpr ⟨mem_univ _,hq'.1.symm,hq'.2.symm⟩,rfl⟩
            omega
        have hdbl (i j:Fin 4) (hij:i≠j) :
            pair4567Double d (r (τ i)).val (r (τ j)).val=true:=by
          rw [pair4567Double_iff]
          have:=hsymm (τ i) (τ j) (τ.injective.ne hij)
          rwa [hslot_eq] at this
        have h0val:(r (τ 0)).val=1:=by rw [hτ0,hbase_r]
        exact slots4567_mid_no_K4 d hde (r (τ 1)) (r (τ 2)) (r (τ 3)) hτ1_gt1 hτ12 hτ23
          (by simpa [h0val] using hdbl 0 1 (by decide))
          (by simpa [h0val] using hdbl 0 2 (by decide))
          (by simpa [h0val] using hdbl 0 3 (by decide))
          (hdbl 1 2 (by decide)) (hdbl 1 3 (by decide)) (hdbl 2 3 (by decide))
      obtain ⟨p₀,hp₀,hlow⟩:=hex_le1
      have hrest:∑ p∈incPairs.erase p₀,(slots p).card ≤ (incPairs.erase p₀).card * 2:=by
        simpa using (sum_le_sum (fun p hp=>hle2 p (mem_filter.mp (mem_of_mem_erase hp)).2) :
          ∑ p∈incPairs.erase p₀,(slots p).card ≤ ∑ _p∈incPairs.erase p₀,2)
      have hc:(incPairs.erase p₀).card=5:=by
        rw [card_erase_of_mem hp₀,show incPairs.card=6 by decide +kernel]
      rw [hc] at hrest
      change ∑ p∈incPairs,(slots p).card ≤ 11
      rw [← sum_erase_add _ _ hp₀]
      omega
private theorem fixedSlots5_card (p q:Fin 5 × Fin 5) (hp:p.1≠p.2) (hq:q.1≠q.2) :
    ((univ:Finset (Equiv.Perm (Fin 5))).filter fun σ=>σ p.1=q.1∧σ p.2=q.2).card=6:=by
  classical
  have mk_pair:∀ (x y:Fin 5),x≠y → ∃ α:Equiv.Perm (Fin 5),α 0=x∧α 1=y:=by
    intro x y hxy
    let α₁:Equiv.Perm (Fin 5):=Equiv.swap 0 x
    have hα₁0:α₁ 0=x:=Equiv.swap_apply_left 0 x
    have hne0:α₁.symm y≠0:=by
      intro h;apply hxy;rw [← hα₁0,← h,Equiv.apply_symm_apply]
    let α:Equiv.Perm (Fin 5):=(Equiv.swap 1 (α₁.symm y)).trans α₁
    refine ⟨α,?_,?_⟩
    · change α₁ (Equiv.swap 1 (α₁.symm y) 0)=x
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) hne0.symm,hα₁0]
    · change α₁ (Equiv.swap 1 (α₁.symm y) 1)=y
      rw [Equiv.swap_apply_left,Equiv.apply_symm_apply]
  obtain ⟨α,hα0,hα1⟩:=mk_pair p.1 p.2 hp
  obtain ⟨β,hβ0,hβ1⟩:=mk_pair q.1 q.2 hq
  have hbij1 :
      ((univ:Finset (Equiv.Perm (Fin 5))).filter fun σ=>σ p.1=q.1∧σ p.2=q.2).card =
      ((univ:Finset (Equiv.Perm (Fin 5))).filter fun σ=>σ 0=0∧σ 1=1).card:=by
    refine Finset.card_bij (fun σ _=>α.trans (σ.trans β.symm)) ?_ ?_ ?_
    · intro σ hσ
      have ⟨h1,h2⟩:=(mem_filter.mp hσ).2
      refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
      · simp [hα0,h1,← hβ0]
      · simp [hα1,h2,← hβ1]
    · intro σ₁ _ σ₂ _ h
      have h':σ₁=α.symm.trans ((α.trans (σ₁.trans β.symm)).trans β):=by ext x;simp
      have h'':σ₂=α.symm.trans ((α.trans (σ₂.trans β.symm)).trans β):=by ext x;simp
      rw [h',h'',h]
    · intro τ hτ
      have ⟨h1,h2⟩:=(mem_filter.mp hτ).2
      refine ⟨α.symm.trans (τ.trans β),mem_filter.mpr ⟨mem_univ _,?_,?_⟩,?_⟩
      · simp [← hα0,h1,hβ0]
      · simp [← hα1,h2,hβ1]
      · ext x;simp
  rw [hbij1]
  decide +kernel
private theorem exists_perm_five_of_sum_le_19 {G:Type*} [Group G] [DecidableEq G] (shift:ℕ)
    (a:Fin 5 → G)
    (hsum:∑ p∈(univ:Finset (Fin 5 × Fin 5)).filter (fun p=>p.1 < p.2),
      ((univ:Finset (Fin 5 × Fin 5)).filter fun q =>
        q.1≠q.2∧a p.1^(q.1.val+shift)=a p.2^(q.2.val+shift)).card ≤ 19) :
    ∃ σ:Equiv.Perm (Fin 5),Function.Injective (fun i:Fin 5=>a (σ i)^(i.val+shift)):=by
  classical
  let slots (p:Fin 5 × Fin 5):Finset (Fin 5 × Fin 5) :=
    univ.filter fun q=>q.1≠q.2∧a p.1^(q.1.val+shift)=a p.2^(q.2.val+shift)
  let incPairs:Finset (Fin 5 × Fin 5):=univ.filter fun p=>p.1 < p.2
  have hsum':∑ p∈incPairs,(slots p).card ≤ 19:=hsum
  let fixed5 (p q:Fin 5 × Fin 5):Finset (Equiv.Perm (Fin 5)) :=
    univ.filter fun σ=>σ p.1=q.1∧σ p.2=q.2
  let bad:Finset (Equiv.Perm (Fin 5)) :=
    incPairs.biUnion fun p=>(slots p).biUnion (fixed5 p)
  have hbad_le:bad.card ≤ 114:=by
    calc
      bad.card ≤ ∑ p∈incPairs,((slots p).biUnion (fixed5 p)).card:=card_biUnion_le
      _ ≤ ∑ p∈incPairs,∑ q∈slots p,(fixed5 p q).card :=
          sum_le_sum fun p _=>card_biUnion_le
      _=∑ p∈incPairs,6 * (slots p).card:=by
          refine sum_congr rfl fun p hp=>?_
          have hp':p.1 < p.2:=(mem_filter.mp hp).2
          rw [sum_congr rfl fun q hq=>fixedSlots5_card p q hp'.ne (mem_filter.mp hq).2.1,
            sum_const,smul_eq_mul,mul_comm]
      _=6 * ∑ p∈incPairs,(slots p).card:=by rw [← mul_sum]
      _ ≤ 114:=by omega
  have hall:(univ:Finset (Equiv.Perm (Fin 5))).card=120:=by
    rw [card_univ,Fintype.card_perm,Fintype.card_fin];decide
  have hsome:∃ σ:Equiv.Perm (Fin 5),σ∉bad:=by
    by_contra! hf
    have:=card_le_card (show (univ:Finset (Equiv.Perm (Fin 5)))⊆bad from fun σ _=>hf σ)
    omega
  obtain ⟨σ,hσ⟩:=hsome
  refine ⟨σ.symm,?_⟩
  intro i j h
  have hgood (u v:Fin 5) (huv:u < v) :
      a u^((σ u).val+shift)≠a v^((σ v).val+shift):=by
    intro hcol
    apply hσ
    refine mem_biUnion.mpr ⟨(u,v),mem_filter.mpr ⟨mem_univ _,huv⟩,mem_biUnion.mpr ?_⟩
    exact ⟨(σ u,σ v),mem_filter.mpr ⟨mem_univ _,σ.injective.ne huv.ne,hcol⟩,
      mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩⟩
  rcases lt_trichotomy (σ.symm i) (σ.symm j) with hij | hij | hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h)).elim
  · exact σ.symm.injective hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h.symm)).elim
private theorem ratioSlots_23456_card_le :
    let rs:=fun p:Fin 5 × Fin 5 =>
      (univ:Finset (Fin 5 × Fin 5)).filter fun q =>
        q.1≠q.2∧(p.1.val+2) * (q.2.val+2)=(q.1.val+2) * (p.2.val+2)
    ∀ p:Fin 5 × Fin 5,p.1≠p.2 → (rs p).card ≤ 2:=by
  dsimp only
  decide +kernel
private theorem ratioSlots_23456_double :
    let rs:=fun p:Fin 5 × Fin 5 =>
      (univ:Finset (Fin 5 × Fin 5)).filter fun q =>
        q.1≠q.2∧(p.1.val+2) * (q.2.val+2)=(q.1.val+2) * (p.2.val+2)
    ∀ p:Fin 5 × Fin 5,p.1≠p.2 → 2 ≤ (rs p).card →
      ((0,2):Fin 5 × Fin 5)∈rs p∨((2,0):Fin 5 × Fin 5)∈rs p ∨
      ((0,1):Fin 5 × Fin 5)∈rs p∨((1,0):Fin 5 × Fin 5)∈rs p:=by
  dsimp only
  decide +kernel
private theorem five_slots23456_small_cert :
    ∀ d:Fin 14,(d.val=11∨d.val=13) →
    ∀ w x y z:Fin d.val,1 < w.val → w.val < x.val → x.val < y.val → y.val < z.val →
      let r:Fin 5 → ℕ:=fun i =>
        if i=0 then 1 else if i=1 then w.val else if i=2 then x.val
        else if i=3 then y.val else z.val
      ∃ σ∈permList5,
        ∀ i j:Fin 5,(r (σ i) * (i.val+2)) % d.val=(r (σ j) * (j.val+2)) % d.val → i=j:=by
  decide +kernel
private theorem slots23456_mid_max_le_two :
    ∀ d:Fin 32,(d.val=17∨d.val=19∨d.val=23∨d.val=29∨d.val=31) →
    ∀ a b:Fin d.val,0 < a.val → 0 < b.val → a.val≠b.val →
      ((univ:Finset (Fin 5 × Fin 5)).filter fun q =>
        q.1≠q.2∧(a.val * (q.1.val+2)) % d.val=(b.val * (q.2.val+2)) % d.val).card ≤ 2:=by
  decide +kernel
private def pair23456Double (d a b:ℕ):Bool :=
  2 ≤ ((List.range 5).flatMap fun i=>(List.range 5).filter fun j =>
    i≠j∧(a * (i+2)) % d=(b * (j+2)) % d).length
private def nbrs23456 (d:ℕ):List ℕ :=
  (List.range d).filter fun w=>decide (1 < w) && pair23456Double d 1 w
private def noK4InNbrs23456 (d:ℕ):Bool :=
  let ns:=nbrs23456 d
  ns.all fun x=>ns.all fun y=>ns.all fun z =>
    !(decide (x < y && y < z) && pair23456Double d x y && pair23456Double d x z && pair23456Double d y z)
private theorem slots23456_mid_no_K4_fast :
    noK4InNbrs23456 17 && noK4InNbrs23456 19 && noK4InNbrs23456 23 &&
    noK4InNbrs23456 29 && noK4InNbrs23456 31=true:=by
  decide +kernel
private theorem slots23456_mid_no_K4 (d:ℕ) (hd:d=17∨d=19∨d=23∨d=29∨d=31)
    (x y z:Fin d) (hx:1 < x.val) (hxy:x.val < y.val) (hyz:y.val < z.val)
    (h1x:pair23456Double d 1 x.val=true) (h1y:pair23456Double d 1 y.val=true)
    (h1z:pair23456Double d 1 z.val=true) (hxy':pair23456Double d x.val y.val=true)
    (hxz':pair23456Double d x.val z.val=true) (hyz':pair23456Double d y.val z.val=true) :
    False:=by
  have hcert:noK4InNbrs23456 d=true:=by
    have h:=slots23456_mid_no_K4_fast
    simp only [Bool.and_eq_true] at h
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact h.1.1.1.1
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  have hx_m:x.val∈nbrs23456 d :=
    List.mem_filter.mpr ⟨List.mem_range.mpr x.isLt,by simp [hx,h1x]⟩
  have hy_m:y.val∈nbrs23456 d :=
    List.mem_filter.mpr ⟨List.mem_range.mpr y.isLt,by simp [show 1 < y.val by omega,h1y]⟩
  have hz_m:z.val∈nbrs23456 d :=
    List.mem_filter.mpr ⟨List.mem_range.mpr z.isLt,by simp [show 1 < z.val by omega,h1z]⟩
  unfold noK4InNbrs23456 at hcert
  have h1:=List.all_eq_true.mp hcert x.val hx_m
  have h2:=List.all_eq_true.mp h1 y.val hy_m
  have h3:=List.all_eq_true.mp h2 z.val hz_m
  simp only [hxy,hyz,hxy',hxz',hyz',decide_true,Bool.and_self,Bool.not_true,
    Bool.false_eq_true] at h3
private theorem pair23456Double_iff (d a b:ℕ) :
    pair23456Double d a b=true ↔
      2 ≤ ((univ:Finset (Fin 5 × Fin 5)).filter fun q =>
        q.1≠q.2∧(a * (q.1.val+2)) % d=(b * (q.2.val+2)) % d).card:=by
  have hrow (i:Fin 5) :
      ((List.range 5).filter fun j =>
        decide (i.val≠j∧(a * (i.val+2)) % d=(b * (j+2)) % d)).length =
      ((univ:Finset (Fin 5)).filter fun j =>
        i≠j∧(a * (i.val+2)) % d=(b * (j.val+2)) % d).card:=by
    have h:=range_filter_length_eq_fin_card 5
      (fun j=>decide (i≠j∧(a * (i.val+2)) % d=(b * (j.val+2)) % d))
    have hcongr :
        ((List.range 5).filter fun j =>
          decide (i.val≠j∧(a * (i.val+2)) % d=(b * (j+2)) % d)) =
        ((List.range 5).filter fun j =>
          if hj:j < 5 then decide (i≠⟨j,hj⟩∧(a * (i.val+2)) % d=(b * (j+2)) % d)
          else false):=by
      apply List.filter_congr
      intro j hj
      have hj5:j < 5:=List.mem_range.mp hj
      simp [hj5,Fin.ext_iff]
    rw [hcongr,h];simp
  have hcard :
      ((List.range 5).flatMap fun i=>(List.range 5).filter fun j =>
        decide (i≠j∧(a * (i+2)) % d=(b * (j+2)) % d)).length =
      ((univ:Finset (Fin 5 × Fin 5)).filter fun q =>
        q.1≠q.2∧(a * (q.1.val+2)) % d=(b * (q.2.val+2)) % d).card:=by
    rw [Finset.card_filter,Fintype.sum_prod_type]
    have hsum:∑ i:Fin 5,∑ j:Fin 5,
          (if i≠j∧(a * (i.val+2)) % d=(b * (j.val+2)) % d then 1 else 0) =
        ∑ i:Fin 5,((univ:Finset (Fin 5)).filter fun j =>
          i≠j∧(a * (i.val+2)) % d=(b * (j.val+2)) % d).card:=by
      refine Finset.sum_congr rfl fun i _=>?_;rw [Finset.card_filter]
    rw [hsum,Fin.sum_univ_five,← hrow 0,← hrow 1,← hrow 2,← hrow 3,← hrow 4]
    simp [List.range_succ,List.range_zero];omega
  unfold pair23456Double
  rw [decide_eq_true_eq,hcard]
private theorem exists_perm_five_slots23456 {G:Type*} [CommGroup G] [Finite G]
    (hsmall:∀ g:G,orderOf g∉Icc 2 8) (a:Fin 5 → G) (ha:Function.Injective a)
    (hclass:∀ i,zpowers (a i)=zpowers (a 0)) :
    ∃ σ:Equiv.Perm (Fin 5),Function.Injective (fun i:Fin 5=>a (σ i)^(i.val+2)):=by
  classical
  have hmem (i:Fin 5):a i∈zpowers (a 0):=(hclass i) ▸ mem_zpowers (a i)
  have hbase:a 0≠1:=by
    intro hx
    have h:=hmem 1
    rw [hx,zpowers_one_eq_bot,mem_bot] at h
    exact ha.ne (show (0:Fin 5)≠1 by decide) (hx.trans h.symm)
  have hord_eq (i:Fin 5):orderOf (a i)=orderOf (a 0):=Nat.dvd_antisymm
    (orderOf_dvd_of_mem_zpowers (hmem i))
    (orderOf_dvd_of_mem_zpowers ((hclass i).symm ▸ mem_zpowers (a 0)))
  by_cases hbig:32 < orderOf (a 0)
  · apply exists_perm_five_of_sum_le_19 2 a
    let slots (p:Fin 5 × Fin 5):Finset (Fin 5 × Fin 5) :=
      univ.filter fun q=>q.1≠q.2∧a p.1^(q.1.val+2)=a p.2^(q.2.val+2)
    let incPairs:Finset (Fin 5 × Fin 5):=univ.filter fun p=>p.1 < p.2
    have hpow2_inj:=pow_injective_of_coprime hsmall (k:=2) (by decide) (by decide)
    have hclassify (x y:G) (hx:32 < orderOf x) :
        let cols:=(univ:Finset (Fin 5 × Fin 5)).filter fun q =>
          q.1≠q.2∧x^(q.1.val+2)=y^(q.2.val+2)
        cols.card ≤ 2 ∧
        (2 ≤ cols.card → x^2=y∨y^2=x∨x^3=y^2∨y^3=x^2):=by
      dsimp only
      let cols:=(univ:Finset (Fin 5 × Fin 5)).filter fun q =>
        q.1≠q.2∧x^(q.1.val+2)=y^(q.2.val+2)
      let rs:=fun p:Fin 5 × Fin 5 =>
        (univ:Finset (Fin 5 × Fin 5)).filter fun q =>
          q.1≠q.2∧(p.1.val+2) * (q.2.val+2)=(q.1.val+2) * (p.2.val+2)
      change cols.card ≤ 2∧(2 ≤ cols.card → _)
      by_cases hc:cols.Nonempty
      · obtain ⟨p,hp⟩:=hc
        have hp':=(mem_filter.mp hp).2
        have hsub:cols⊆rs p:=by
          intro q hq
          have hq':=(mem_filter.mp hq).2
          have hpow:x^((p.1.val+2) * (q.2.val+2))=x^((q.1.val+2) * (p.2.val+2)):=by
            calc
              _=(x^(p.1.val+2))^(q.2.val+2):=pow_mul ..
              _=(y^(p.2.val+2))^(q.2.val+2):=congrArg (·^_) hp'.2
              _=(y^(q.2.val+2))^(p.2.val+2):=pow_right_comm ..
              _=(x^(q.1.val+2))^(p.2.val+2):=congrArg (·^_) hq'.2.symm
              _=_:=(pow_mul ..).symm
          have hm:=pow_eq_pow_iff_modEq.mp hpow
          have hL:4 ≤ (p.1.val+2) * (q.2.val+2)∧(p.1.val+2) * (q.2.val+2) ≤ 36:=by
            have:=p.1.isLt;have:=q.2.isLt;constructor <;> nlinarith
          have hR:4 ≤ (q.1.val+2) * (p.2.val+2)∧(q.1.val+2) * (p.2.val+2) ≤ 36:=by
            have:=q.1.isLt;have:=p.2.isLt;constructor <;> nlinarith
          refine mem_filter.mpr ⟨mem_univ _,hq'.1,?_⟩
          rcases lt_trichotomy ((p.1.val+2) * (q.2.val+2)) ((q.1.val+2) * (p.2.val+2)) with
            hlt | heq | hgt
          · have:=Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hm.dvd';omega
          · exact heq
          · have:=Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hm.symm.dvd';omega
        have hrc:(rs p).card ≤ 2:=ratioSlots_23456_card_le p hp'.1
        refine ⟨(card_le_card hsub).trans hrc,fun h2=>?_⟩
        have heq:=eq_of_subset_of_card_le hsub (hrc.trans h2)
        have hmem_col:∀ q∈cols,x^(q.1.val+2)=y^(q.2.val+2):=fun q hq =>
          (mem_filter.mp hq).2.2
        rcases ratioSlots_23456_double p hp'.1 (h2.trans (card_le_card hsub)) with h | h | h | h
        · change (0,2)∈rs p at h;rw [← heq] at h
          have h24:x^2=y^4:=by simpa using hmem_col _ h
          exact Or.inr (Or.inl (hpow2_inj (by
            change (y^2)^2=x^2;rw [← pow_mul];exact h24.symm)))
        · change (2,0)∈rs p at h;rw [← heq] at h
          have h42:x^4=y^2:=by simpa using hmem_col _ h
          exact Or.inl (hpow2_inj (by
            change (x^2)^2=y^2;rw [← pow_mul];exact h42))
        · change (0,1)∈rs p at h;rw [← heq] at h
          exact Or.inr (Or.inr (Or.inr (by simpa using (hmem_col _ h).symm)))
        · change (1,0)∈rs p at h;rw [← heq] at h
          exact Or.inr (Or.inr (Or.inl (by simpa using hmem_col _ h)))
      · rw [not_nonempty_iff_eq_empty.mp hc];simp
    have hle2 (p:Fin 5 × Fin 5):(slots p).card ≤ 2 :=
      (hclassify (a p.1) (a p.2) ((hord_eq p.1).symm ▸ hbig)).1
    have hex_le1:∃ p∈incPairs,(slots p).card ≤ 1:=by
      by_contra! hall2
      have hrel (u v:Fin 5) (huv:u < v) :
          a u^2=a v∨a v^2=a u∨a u^3=a v^2∨a v^3=a u^2 :=
        (hclassify (a u) (a v) ((hord_eq u).symm ▸ hbig)).2
          (hall2 (u,v) (mem_filter.mpr ⟨mem_univ _,huv⟩))
      have h01:=hrel 0 1 (by decide)
      have h12:=hrel 1 2 (by decide)
      have h02:=hrel 0 2 (by decide)
      have hkill (p q:ℕ) (hneq:p≠q) (hdiff:(if p < q then q - p else p - q) ≤ 32)
          (heq:a 0^p=a 0^q):False:=by
        have hm:=pow_eq_pow_iff_modEq.mp heq
        split_ifs at hdiff with hlt
        · have:=Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hm.dvd';omega
        · have hgt:q < p:=by omega
          have:=Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hm.symm.dvd';omega
      have hrat_pair:∀ (x y:G),(x^2=y∨y^2=x∨x^3=y^2∨y^3=x^2) →
          ∃ p q:ℕ,((p=2∧q=1)∨(p=1∧q=2)∨(p=3∧q=2)∨(p=2∧q=3)) ∧
            x^p=y^q:=by
        rintro x y (h | h | h | h)
        · exact ⟨2,1,Or.inl ⟨rfl,rfl⟩,by simpa using h⟩
        · exact ⟨1,2,Or.inr (Or.inl ⟨rfl,rfl⟩),by simpa using h.symm⟩
        · exact ⟨3,2,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)),h⟩
        · exact ⟨2,3,Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)),h.symm⟩
      obtain ⟨p1,q1,hp1,he1⟩:=hrat_pair (a 0) (a 1) h01
      obtain ⟨p2,q2,hp2,he2⟩:=hrat_pair (a 1) (a 2) h12
      obtain ⟨p3,q3,hp3,he3⟩:=hrat_pair (a 0) (a 2) h02
      have hprod:a 0^(p1 * p2 * q3)=a 0^(q1 * q2 * p3):=by
        calc
          a 0^(p1 * p2 * q3)=((a 0^p1)^p2)^q3:=by rw [pow_mul,pow_mul]
          _=((a 1^q1)^p2)^q3:=by rw [he1]
          _=((a 1^p2)^q1)^q3:=by rw [pow_right_comm (a 1) q1 p2]
          _=((a 2^q2)^q1)^q3:=by rw [he2]
          _=(a 2^q3)^(q1 * q2):=by rw [← pow_mul,← pow_mul,← pow_mul];congr 1;ring
          _=(a 0^p3)^(q1 * q2):=by rw [← he3]
          _=a 0^(q1 * q2 * p3):=by rw [← pow_mul];congr 1;ring
      have hnot_eq:p1 * p2 * q3≠q1 * q2 * p3 ∧
          (if p1 * p2 * q3 < q1 * q2 * p3 then q1 * q2 * p3 - p1 * p2 * q3
            else p1 * p2 * q3 - q1 * q2 * p3) ≤ 32:=by
        rcases hp1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        rcases hp2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        rcases hp3 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
      exact hkill _ _ hnot_eq.1 hnot_eq.2 hprod
    obtain ⟨p₀,hp₀,hlow⟩:=hex_le1
    have hrest:∑ p∈incPairs.erase p₀,(slots p).card ≤ (incPairs.erase p₀).card * 2:=by
      simpa using (sum_le_sum (fun p _=>hle2 p) :
        ∑ p∈incPairs.erase p₀,(slots p).card ≤ ∑ _p∈incPairs.erase p₀,2)
    have hc:(incPairs.erase p₀).card=9:=by
      rw [card_erase_of_mem hp₀,show incPairs.card=10 by decide +kernel]
    rw [hc] at hrest
    change ∑ p∈incPairs,(slots p).card ≤ 19
    rw [← sum_erase_add _ _ hp₀]
    omega
  · set d:=orderOf (a 0)
    have hd_cases:(d=11∨d=13)∨(d=17∨d=19∨d=23∨d=29∨d=31):=by
      rcases order_cases_seven hsmall hbase with h | h
      · simp only [smallPrimes7,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with h | h | h | h | h | h | h | h | h | h | h <;> omega
      · omega
    have hd1:1 < d:=by rcases hd_cases with h | h <;> omega
    let e:Fin d ≃ zpowers (a 0) :=
      (finCongr rfl).trans (finEquivZPowers (isOfFinOrder_of_finite (a 0)))
    let r:Fin 5 → Fin d:=fun i=>e.symm ⟨a i,hmem i⟩
    have hrep (i:Fin 5):a 0^(r i).val=a i :=
      congrArg Subtype.val (e.apply_symm_apply ⟨a i,hmem i⟩)
    have hbase_r:(r 0).val=1:=by
      have:r 0=⟨1,hd1⟩:=by
        apply e.injective;apply Subtype.ext
        change a 0^(r 0).val=a 0^(1:ℕ);rw [hrep,pow_one]
      exact congrArg Fin.val this
    have hr_inj:Function.Injective (fun i:Fin 5=>(r i).val):=fun i j h=>by
      dsimp only at h;apply ha;rw [← hrep i,← hrep j,h]
    have hr_pos (i:Fin 5):0 < (r i).val:=by
      by_contra h0
      have hv:(r i).val=0:=by omega
      have ha1:a i=1:=by rw [← hrep i,hv,pow_zero]
      have h0m:a 0∈zpowers (a i):=(hclass i).symm ▸ mem_zpowers (a 0)
      rw [ha1,zpowers_one_eq_bot,mem_bot] at h0m
      exact hbase h0m
    let S4:Finset ℕ:=((univ:Finset (Fin 5)).erase 0).image (fun i=>(r i).val)
    have hS4_card:S4.card=4:=by
      rw [card_image_of_injective _ hr_inj,card_erase_of_mem (mem_univ _),card_univ,
        Fintype.card_fin]
    let emb:Fin 4 ↪o ℕ:=S4.orderEmbOfFin hS4_card
    have hemb_mem (k:Fin 4):∃ i:Fin 5,i≠0∧(r i).val=emb k:=by
      have hm:=S4.orderEmbOfFin_mem hS4_card k
      obtain ⟨i,hi,heq⟩:=mem_image.mp hm
      exact ⟨i,(mem_erase.mp hi).1,heq⟩
    let τf:Fin 5 → Fin 5:=fun i =>
      if h:i=0 then 0 else (hemb_mem ⟨i.val - 1,by omega⟩).choose
    have hτf_spec (k:Fin 4):(r (τf ⟨k.val+1,by omega⟩)).val=emb k:=by
      have hne0:(⟨k.val+1,by omega⟩:Fin 5)≠0:=by
        intro h;have:=congrArg Fin.val h;dsimp at this;omega
      simp only [τf,dif_neg hne0,Nat.add_sub_cancel,Fin.eta]
      exact (hemb_mem k).choose_spec.2
    have hτf_inj:Function.Injective τf:=by
      intro i j hij
      by_cases hi:i=0
      · by_cases hj:j=0
        · exact hi.trans hj.symm
        · exfalso
          have hspec:=(hemb_mem ⟨j.val - 1,by omega⟩).choose_spec.1
          have h0:τf j=0:=by rw [← hij,hi];simp [τf]
          simp only [τf,dif_neg hj] at h0
          exact hspec h0
      · by_cases hj:j=0
        · exfalso
          have hspec:=(hemb_mem ⟨i.val - 1,by omega⟩).choose_spec.1
          have h0:τf i=0:=by rw [hij,hj];simp [τf]
          simp only [τf,dif_neg hi] at h0
          exact hspec h0
        · have hi_eq:i=⟨(i.val - 1)+1,by omega⟩:=Fin.ext (by dsimp;omega)
          have hj_eq:j=⟨(j.val - 1)+1,by omega⟩:=Fin.ext (by dsimp;omega)
          have h1:emb ⟨i.val - 1,by omega⟩=emb ⟨j.val - 1,by omega⟩:=by
            rw [← hτf_spec ⟨i.val - 1,by omega⟩,← hτf_spec ⟨j.val - 1,by omega⟩,
              ← hi_eq,← hj_eq,hij]
          have hv:=congrArg Fin.val (emb.injective h1)
          dsimp at hv;exact Fin.ext (by omega)
    let τ:Equiv.Perm (Fin 5) :=
      Equiv.ofBijective τf ((Fintype.bijective_iff_injective_and_card τf).mpr ⟨hτf_inj,rfl⟩)
    have hτ0:τ 0=0:=by change τf 0=0;simp [τf]
    have hτ12:(r (τ 1)).val < (r (τ 2)).val:=by
      change (r (τf ⟨(0:Fin 4).val+1,by omega⟩)).val < (r (τf ⟨(1:Fin 4).val+1,by omega⟩)).val
      rw [hτf_spec 0,hτf_spec 1];exact emb.strictMono (by decide)
    have hτ23:(r (τ 2)).val < (r (τ 3)).val:=by
      change (r (τf ⟨(1:Fin 4).val+1,by omega⟩)).val < (r (τf ⟨(2:Fin 4).val+1,by omega⟩)).val
      rw [hτf_spec 1,hτf_spec 2];exact emb.strictMono (by decide)
    have hτ34:(r (τ 3)).val < (r (τ 4)).val:=by
      change (r (τf ⟨(2:Fin 4).val+1,by omega⟩)).val < (r (τf ⟨(3:Fin 4).val+1,by omega⟩)).val
      rw [hτf_spec 2,hτf_spec 3];exact emb.strictMono (by decide)
    have hτ1_gt1:1 < (r (τ 1)).val:=by
      have hne:(r (τ 1)).val≠1:=by
        rw [← hbase_r]
        exact hr_inj.ne (fun h=>(by decide:(1:Fin 5)≠0) (τ.injective (h.trans hτ0.symm)))
      have:=hr_pos (τ 1);omega
    rcases hd_cases with hde | hde
    · obtain ⟨σ,_,hσ⟩:=five_slots23456_small_cert ⟨d,by omega⟩ hde
        (r (τ 1)) (r (τ 2)) (r (τ 3)) (r (τ 4)) hτ1_gt1 hτ12 hτ23 hτ34
      refine ⟨σ.trans τ,?_⟩
      intro i j h
      apply hσ i j
      have hin (k:Fin 5) :
          (if k=0 then 1 else if k=1 then (r (τ 1)).val else if k=2 then (r (τ 2)).val
            else if k=3 then (r (τ 3)).val else (r (τ 4)).val)=(r (τ k)).val:=by
        fin_cases k
        · simp [hτ0,hbase_r]
        · simp
        · simp
        · simp
        · simp
      change (if σ i=0 then 1 else if σ i=1 then (r (τ 1)).val
          else if σ i=2 then (r (τ 2)).val else if σ i=3 then (r (τ 3)).val
          else (r (τ 4)).val) * (i.val+2) % d =
        (if σ j=0 then 1 else if σ j=1 then (r (τ 1)).val
          else if σ j=2 then (r (τ 2)).val else if σ j=3 then (r (τ 3)).val
          else (r (τ 4)).val) * (j.val+2) % d
      rw [hin (σ i),hin (σ j)]
      change a (τ (σ i))^(i.val+2)=a (τ (σ j))^(j.val+2) at h
      rw [← hrep (τ (σ i)),← hrep (τ (σ j)),← pow_mul,← pow_mul] at h
      exact pow_eq_pow_iff_modEq.mp h
    · apply exists_perm_five_of_sum_le_19 2 a
      let slots (p:Fin 5 × Fin 5):Finset (Fin 5 × Fin 5) :=
        univ.filter fun q=>q.1≠q.2∧a p.1^(q.1.val+2)=a p.2^(q.2.val+2)
      let incPairs:Finset (Fin 5 × Fin 5):=univ.filter fun p=>p.1 < p.2
      have hslot_eq (i j:Fin 5) :
          slots (i,j)=univ.filter fun q:Fin 5 × Fin 5 =>
            q.1≠q.2∧((r i).val * (q.1.val+2)) % d=((r j).val * (q.2.val+2)) % d:=by
        ext q
        simp only [slots,mem_filter,mem_univ,true_and]
        constructor <;> rintro ⟨hne,heq⟩ <;> refine ⟨hne,?_⟩
        · rw [← hrep i,← hrep j,← pow_mul,← pow_mul] at heq
          exact pow_eq_pow_iff_modEq.mp heq
        · rw [← hrep i,← hrep j,← pow_mul,← pow_mul]
          exact pow_eq_pow_iff_modEq.mpr heq
      have hle2 (p:Fin 5 × Fin 5) (hp:p.1 < p.2):(slots p).card ≤ 2:=by
        rw [hslot_eq p.1 p.2]
        exact slots23456_mid_max_le_two ⟨d,by omega⟩ hde (r p.1) (r p.2)
          (hr_pos p.1) (hr_pos p.2) (hr_inj.ne hp.ne)
      have hex_le1:∃ p∈incPairs,(slots p).card ≤ 1:=by
        by_contra! hall2
        have hsymm (i j:Fin 5) (hij:i≠j):2 ≤ (slots (i,j)).card:=by
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact hall2 (i,j) (mem_filter.mpr ⟨mem_univ _,hlt⟩)
          · have h2:=hall2 (j,i) (mem_filter.mpr ⟨mem_univ _,hgt⟩)
            have hcard:(slots (i,j)).card=(slots (j,i)).card:=by
              refine Finset.card_bij (fun q _=>(q.2,q.1)) ?_ ?_ ?_
              · intro q hq;have hq':=(mem_filter.mp hq).2
                exact mem_filter.mpr ⟨mem_univ _,hq'.1.symm,hq'.2.symm⟩
              · intro q₁ _ q₂ _ h;exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
              · intro q hq;have hq':=(mem_filter.mp hq).2
                exact ⟨(q.2,q.1),mem_filter.mpr ⟨mem_univ _,hq'.1.symm,hq'.2.symm⟩,rfl⟩
            omega
        have hdbl (i j:Fin 5) (hij:i≠j) :
            pair23456Double d (r (τ i)).val (r (τ j)).val=true:=by
          rw [pair23456Double_iff]
          have:=hsymm (τ i) (τ j) (τ.injective.ne hij)
          rwa [hslot_eq] at this
        have h0val:(r (τ 0)).val=1:=by rw [hτ0,hbase_r]
        exact slots23456_mid_no_K4 d hde (r (τ 1)) (r (τ 2)) (r (τ 3)) hτ1_gt1 hτ12 hτ23
          (by simpa [h0val] using hdbl 0 1 (by decide))
          (by simpa [h0val] using hdbl 0 2 (by decide))
          (by simpa [h0val] using hdbl 0 3 (by decide))
          (hdbl 1 2 (by decide)) (hdbl 1 3 (by decide)) (hdbl 2 3 (by decide))
      obtain ⟨p₀,hp₀,hlow⟩:=hex_le1
      have hrest:∑ p∈incPairs.erase p₀,(slots p).card ≤ (incPairs.erase p₀).card * 2:=by
        simpa using (sum_le_sum (fun p hp=>hle2 p (mem_filter.mp (mem_of_mem_erase hp)).2) :
          ∑ p∈incPairs.erase p₀,(slots p).card ≤ ∑ _p∈incPairs.erase p₀,2)
      have hc:(incPairs.erase p₀).card=9:=by
        rw [card_erase_of_mem hp₀,show incPairs.card=10 by decide +kernel]
      rw [hc] at hrest
      change ∑ p∈incPairs,(slots p).card ≤ 19
      rw [← sum_erase_add _ _ hp₀]
      omega
private theorem fixedSlots7_card (p q:Fin 7 × Fin 7) (hp:p.1≠p.2) (hq:q.1≠q.2) :
    ((univ:Finset (Equiv.Perm (Fin 7))).filter fun σ=>σ p.1=q.1∧σ p.2=q.2).card=120:=by
  classical
  have mk_pair:∀ (x y:Fin 7),x≠y → ∃ α:Equiv.Perm (Fin 7),α 0=x∧α 1=y:=by
    intro x y hxy
    let α₁:Equiv.Perm (Fin 7):=Equiv.swap 0 x
    have hα₁0:α₁ 0=x:=Equiv.swap_apply_left 0 x
    have hne0:α₁.symm y≠0:=by
      intro h;apply hxy;rw [← hα₁0,← h,Equiv.apply_symm_apply]
    let α:Equiv.Perm (Fin 7):=(Equiv.swap 1 (α₁.symm y)).trans α₁
    refine ⟨α,?_,?_⟩
    · change α₁ (Equiv.swap 1 (α₁.symm y) 0)=x
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) hne0.symm,hα₁0]
    · change α₁ (Equiv.swap 1 (α₁.symm y) 1)=y
      rw [Equiv.swap_apply_left,Equiv.apply_symm_apply]
  obtain ⟨α,hα0,hα1⟩:=mk_pair p.1 p.2 hp
  obtain ⟨β,hβ0,hβ1⟩:=mk_pair q.1 q.2 hq
  have hbij1 :
      ((univ:Finset (Equiv.Perm (Fin 7))).filter fun σ=>σ p.1=q.1∧σ p.2=q.2).card =
      ((univ:Finset (Equiv.Perm (Fin 7))).filter fun σ=>σ 0=0∧σ 1=1).card:=by
    refine Finset.card_bij (fun σ _=>α.trans (σ.trans β.symm)) ?_ ?_ ?_
    · intro σ hσ
      have ⟨h1,h2⟩:=(mem_filter.mp hσ).2
      refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
      · simp [hα0,h1,← hβ0]
      · simp [hα1,h2,← hβ1]
    · intro σ₁ _ σ₂ _ h
      have h':σ₁=α.symm.trans ((α.trans (σ₁.trans β.symm)).trans β):=by ext x;simp
      have h'':σ₂=α.symm.trans ((α.trans (σ₂.trans β.symm)).trans β):=by ext x;simp
      rw [h',h'',h]
    · intro τ hτ
      have ⟨h1,h2⟩:=(mem_filter.mp hτ).2
      refine ⟨α.symm.trans (τ.trans β),mem_filter.mpr ⟨mem_univ _,?_,?_⟩,?_⟩
      · simp [← hα0,h1,hβ0]
      · simp [← hα1,h2,hβ1]
      · ext x;simp
  rw [hbij1]
  let liftFn (τ:Equiv.Perm (Fin 5)) (i:Fin 7):Fin 7 :=
    if h:i.val < 2 then i else ⟨(τ ⟨i.val - 2,by omega⟩).val+2,by omega⟩
  let lift (τ:Equiv.Perm (Fin 5)):Equiv.Perm (Fin 7) :=
    ⟨liftFn τ,liftFn τ.symm,
      fun i=>by
        dsimp [liftFn]
        by_cases h1:i.val < 2
        · simp [h1]
        · have h2:¬ ((τ ⟨i.val - 2,by omega⟩).val+2 < 2):=by omega
          simp only [h1,↓reduceDIte,Fin.val_mk,h2,Nat.add_sub_cancel,Fin.eta,
            Equiv.symm_apply_apply]
          exact Fin.ext (by dsimp;omega),
      fun i=>by
        dsimp [liftFn]
        by_cases h1:i.val < 2
        · simp [h1]
        · have h2:¬ ((τ.symm ⟨i.val - 2,by omega⟩).val+2 < 2):=by omega
          simp only [h1,↓reduceDIte,Fin.val_mk,h2,Nat.add_sub_cancel,Fin.eta,
            Equiv.apply_symm_apply]
          exact Fin.ext (by dsimp;omega)⟩
  have hbij2 :
      ((univ:Finset (Equiv.Perm (Fin 5))).card) =
      ((univ:Finset (Equiv.Perm (Fin 7))).filter fun σ=>σ 0=0∧σ 1=1).card:=by
    refine Finset.card_bij (fun τ _=>lift τ) ?_ ?_ ?_
    · intro τ _
      refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩ <;> simp [lift,liftFn]
    · intro τ₁ _ τ₂ _ h
      ext k
      have hk:=congrArg (fun σ:Equiv.Perm (Fin 7)=>(σ ⟨k.val+2,by omega⟩).val) h
      simp only [lift,liftFn,Equiv.coe_fn_mk,show ¬(k.val+2 < 2) by omega,↓reduceDIte,
        Nat.add_sub_cancel,Fin.eta] at hk
      omega
    · intro σ hσ
      have ⟨h0,h1⟩:=(mem_filter.mp hσ).2
      have hge2 (i:Fin 7) (hi:2 ≤ i.val):2 ≤ (σ i).val:=by
        by_contra hlt
        have:σ i=0∨σ i=1:=by omega
        rcases this with hs | hs
        · have:=σ.injective (hs.trans h0.symm);omega
        · have:=σ.injective (hs.trans h1.symm);omega
      have hge2s (i:Fin 7) (hi:2 ≤ i.val):2 ≤ (σ.symm i).val:=by
        by_contra hlt
        have:σ.symm i=0∨σ.symm i=1:=by omega
        rcases this with hs | hs
        · have:i=0:=by rw [← σ.apply_symm_apply i,hs,h0]
          omega
        · have:i=1:=by rw [← σ.apply_symm_apply i,hs,h1]
          omega
      let τ:Equiv.Perm (Fin 5) :=
        ⟨fun k=>⟨(σ ⟨k.val+2,by omega⟩).val - 2,by omega⟩,
         fun k=>⟨(σ.symm ⟨k.val+2,by omega⟩).val - 2,by omega⟩,
         fun k=>by
           have hg:=hge2 ⟨k.val+2,by omega⟩ (by dsimp;omega)
           ext;dsimp
           have hmk:(⟨(σ ⟨k.val+2,by omega⟩).val - 2+2,by omega⟩:Fin 7) =
               σ ⟨k.val+2,by omega⟩:=Fin.ext (by dsimp;omega)
           rw [hmk,Equiv.symm_apply_apply];dsimp;omega,
         fun k=>by
           have hg:=hge2s ⟨k.val+2,by omega⟩ (by dsimp;omega)
           ext;dsimp
           have hmk:(⟨(σ.symm ⟨k.val+2,by omega⟩).val - 2+2,by omega⟩:Fin 7) =
               σ.symm ⟨k.val+2,by omega⟩:=Fin.ext (by dsimp;omega)
           rw [hmk,Equiv.apply_symm_apply];dsimp;omega⟩
      refine ⟨τ,mem_univ _,?_⟩
      ext i
      change (liftFn τ i).val=(σ i).val
      dsimp [liftFn]
      split_ifs with hi
      · have:i=0∨i=1:=by omega
        rcases this with rfl | rfl
        · exact congrArg Fin.val h0.symm
        · exact congrArg Fin.val h1.symm
      · have hg:=hge2 i (by omega)
        dsimp [τ]
        have hmk:(⟨i.val - 2+2,by omega⟩:Fin 7)=i:=Fin.ext (by dsimp;omega)
        rw [hmk];omega
  rw [← hbij2,card_univ,Fintype.card_perm,Fintype.card_fin]
  decide
private theorem exists_perm_seven_of_sum_le_41 {G:Type*} [Group G] [DecidableEq G] (a:Fin 7 → G)
    (hsum:∑ p∈(univ:Finset (Fin 7 × Fin 7)).filter (fun p=>p.1 < p.2),
      ((univ:Finset (Fin 7 × Fin 7)).filter fun q =>
        q.1≠q.2∧a p.1^(q.1.val+1)=a p.2^(q.2.val+1)).card ≤ 41) :
    ∃ σ:Equiv.Perm (Fin 7),Function.Injective (fun i:Fin 7=>a (σ i)^(i.val+1)):=by
  classical
  let slots (p:Fin 7 × Fin 7):Finset (Fin 7 × Fin 7) :=
    univ.filter fun q=>q.1≠q.2∧a p.1^(q.1.val+1)=a p.2^(q.2.val+1)
  let incPairs:Finset (Fin 7 × Fin 7):=univ.filter fun p=>p.1 < p.2
  have hsum':∑ p∈incPairs,(slots p).card ≤ 41:=hsum
  let fixed7 (p q:Fin 7 × Fin 7):Finset (Equiv.Perm (Fin 7)) :=
    univ.filter fun σ=>σ p.1=q.1∧σ p.2=q.2
  let bad:Finset (Equiv.Perm (Fin 7)) :=
    incPairs.biUnion fun p=>(slots p).biUnion (fixed7 p)
  have hbad_le:bad.card ≤ 4920:=by
    calc
      bad.card ≤ ∑ p∈incPairs,((slots p).biUnion (fixed7 p)).card:=card_biUnion_le
      _ ≤ ∑ p∈incPairs,∑ q∈slots p,(fixed7 p q).card :=
          sum_le_sum fun p _=>card_biUnion_le
      _=∑ p∈incPairs,120 * (slots p).card:=by
          refine sum_congr rfl fun p hp=>?_
          have hp':p.1 < p.2:=(mem_filter.mp hp).2
          rw [sum_congr rfl fun q hq=>fixedSlots7_card p q hp'.ne (mem_filter.mp hq).2.1,
            sum_const,smul_eq_mul,mul_comm]
      _=120 * ∑ p∈incPairs,(slots p).card:=by rw [← mul_sum]
      _ ≤ 4920:=by omega
  have hall:(univ:Finset (Equiv.Perm (Fin 7))).card=5040:=by
    rw [card_univ,Fintype.card_perm,Fintype.card_fin];decide
  have hsome:∃ σ:Equiv.Perm (Fin 7),σ∉bad:=by
    by_contra! hf
    have:=card_le_card (show (univ:Finset (Equiv.Perm (Fin 7)))⊆bad from fun σ _=>hf σ)
    omega
  obtain ⟨σ,hσ⟩:=hsome
  refine ⟨σ.symm,?_⟩
  intro i j h
  have hgood (u v:Fin 7) (huv:u < v):a u^((σ u).val+1)≠a v^((σ v).val+1):=by
    intro hcol
    apply hσ
    refine mem_biUnion.mpr ⟨(u,v),mem_filter.mpr ⟨mem_univ _,huv⟩,mem_biUnion.mpr ?_⟩
    exact ⟨(σ u,σ v),mem_filter.mpr ⟨mem_univ _,σ.injective.ne huv.ne,hcol⟩,
      mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩⟩
  rcases lt_trichotomy (σ.symm i) (σ.symm j) with hij | hij | hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h)).elim
  · exact σ.symm.injective hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h.symm)).elim
private def distinct7 (a0 a1 a2 a3 a4 a5 a6:ℕ):Bool :=
  a0 != a1 && a0 != a2 && a0 != a3 && a0 != a4 && a0 != a5 && a0 != a6 &&
  a1 != a2 && a1 != a3 && a1 != a4 && a1 != a5 && a1 != a6 &&
  a2 != a3 && a2 != a4 && a2 != a5 && a2 != a6 &&
  a3 != a4 && a3 != a5 && a3 != a6 &&
  a4 != a5 && a4 != a6 &&
  a5 != a6
private theorem distinct7_sound (f:Fin 7 → ℕ)
    (h:distinct7 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6)=true) :
    Function.Injective f:=by
  simp only [distinct7,Bool.and_eq_true,bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h01,h02⟩,h03⟩,h04⟩,h05⟩,h06⟩,
    h12⟩,h13⟩,h14⟩,h15⟩,h16⟩,
    h23⟩,h24⟩,h25⟩,h26⟩,
    h34⟩,h35⟩,h36⟩,
    h45⟩,h46⟩,
    h56⟩:=h
  intro i j hij
  by_contra hne
  fin_cases i <;> fin_cases j <;>
    first | exact hne rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)
private def checkTuple7 (d r0 r1 r2 r3 r4 r5 r6:ℕ):Bool :=
  distinct7 ((r0 * 1) % d) ((r5 * 2) % d) ((r4 * 3) % d) ((r3 * 4) % d) ((r6 * 5) % d) ((r2 * 6) % d) ((r1 * 7) % d) ||
  distinct7 ((r5 * 1) % d) ((r6 * 2) % d) ((r4 * 3) % d) ((r1 * 4) % d) ((r2 * 5) % d) ((r0 * 6) % d) ((r3 * 7) % d) ||
  distinct7 ((r5 * 1) % d) ((r3 * 2) % d) ((r1 * 3) % d) ((r2 * 4) % d) ((r4 * 5) % d) ((r6 * 6) % d) ((r0 * 7) % d) ||
  distinct7 ((r0 * 1) % d) ((r3 * 2) % d) ((r6 * 3) % d) ((r5 * 4) % d) ((r1 * 5) % d) ((r2 * 6) % d) ((r4 * 7) % d) ||
  distinct7 ((r1 * 1) % d) ((r5 * 2) % d) ((r0 * 3) % d) ((r4 * 4) % d) ((r6 * 5) % d) ((r3 * 6) % d) ((r2 * 7) % d) ||
  distinct7 ((r6 * 1) % d) ((r0 * 2) % d) ((r5 * 3) % d) ((r4 * 4) % d) ((r2 * 5) % d) ((r3 * 6) % d) ((r1 * 7) % d) ||
  distinct7 ((r3 * 1) % d) ((r1 * 2) % d) ((r0 * 3) % d) ((r5 * 4) % d) ((r2 * 5) % d) ((r6 * 6) % d) ((r4 * 7) % d) ||
  distinct7 ((r4 * 1) % d) ((r5 * 2) % d) ((r3 * 3) % d) ((r2 * 4) % d) ((r1 * 5) % d) ((r0 * 6) % d) ((r6 * 7) % d) ||
  distinct7 ((r1 * 1) % d) ((r0 * 2) % d) ((r6 * 3) % d) ((r5 * 4) % d) ((r2 * 5) % d) ((r3 * 6) % d) ((r4 * 7) % d) ||
  distinct7 ((r0 * 1) % d) ((r3 * 2) % d) ((r2 * 3) % d) ((r5 * 4) % d) ((r1 * 5) % d) ((r4 * 6) % d) ((r6 * 7) % d) ||
  distinct7 ((r1 * 1) % d) ((r0 * 2) % d) ((r4 * 3) % d) ((r6 * 4) % d) ((r3 * 5) % d) ((r2 * 6) % d) ((r5 * 7) % d) ||
  distinct7 ((r3 * 1) % d) ((r6 * 2) % d) ((r0 * 3) % d) ((r2 * 4) % d) ((r1 * 5) % d) ((r5 * 6) % d) ((r4 * 7) % d) ||
  distinct7 ((r0 * 1) % d) ((r3 * 2) % d) ((r5 * 3) % d) ((r6 * 4) % d) ((r2 * 5) % d) ((r4 * 6) % d) ((r1 * 7) % d)
private def checkList7 (d:ℕ):List ℕ → Bool
  | [r0,r1,r2,r3,r4,r5,r6]=>checkTuple7 d r0 r1 r2 r3 r4 r5 r6
  | _=>false
private theorem checkTuple7_sound (d:ℕ) (r:Fin 7 → ℕ)
    (h:checkTuple7 d (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6)=true) :
    ∃ σ:Equiv.Perm (Fin 7),
      ∀ i j:Fin 7,(r (σ i) * (i.val+1)) % d=(r (σ j) * (j.val+1)) % d → i=j:=by
  unfold checkTuple7 at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((((((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12)
  · refine ⟨perm7OfPair (fn7 0 5 4 3 6 2 1) (fn7 0 6 5 3 2 1 4) (by decide) (by decide),?_⟩
    exact distinct7_sound (fun i:Fin 7=>(r (fn7 0 5 4 3 6 2 1 i) * (i.val+1)) % d) h0
  · refine ⟨perm7OfPair (fn7 5 6 4 1 2 0 3) (fn7 5 3 4 6 2 0 1) (by decide) (by decide),?_⟩
    exact distinct7_sound (fun i:Fin 7=>(r (fn7 5 6 4 1 2 0 3 i) * (i.val+1)) % d) h1
  · refine ⟨perm7OfPair (fn7 5 3 1 2 4 6 0) (fn7 6 2 3 1 4 0 5) (by decide) (by decide),?_⟩
    exact distinct7_sound (fun i:Fin 7=>(r (fn7 5 3 1 2 4 6 0 i) * (i.val+1)) % d) h2
  · refine ⟨perm7OfPair (fn7 0 3 6 5 1 2 4) (fn7 0 4 5 1 6 3 2) (by decide) (by decide),?_⟩
    exact distinct7_sound (fun i:Fin 7=>(r (fn7 0 3 6 5 1 2 4 i) * (i.val+1)) % d) h3
  · refine ⟨perm7OfPair (fn7 1 5 0 4 6 3 2) (fn7 2 0 6 5 3 1 4) (by decide) (by decide),?_⟩
    exact distinct7_sound (fun i:Fin 7=>(r (fn7 1 5 0 4 6 3 2 i) * (i.val+1)) % d) h4
  · refine ⟨perm7OfPair (fn7 6 0 5 4 2 3 1) (fn7 1 6 4 5 3 2 0) (by decide) (by decide),?_⟩
    exact distinct7_sound (fun i:Fin 7=>(r (fn7 6 0 5 4 2 3 1 i) * (i.val+1)) % d) h5
  · refine ⟨perm7OfPair (fn7 3 1 0 5 2 6 4) (fn7 2 1 4 0 6 3 5) (by decide) (by decide),?_⟩
    exact distinct7_sound (fun i:Fin 7=>(r (fn7 3 1 0 5 2 6 4 i) * (i.val+1)) % d) h6
  · refine ⟨perm7OfPair (fn7 4 5 3 2 1 0 6) (fn7 5 4 3 2 0 1 6) (by decide) (by decide),?_⟩
    exact distinct7_sound (fun i:Fin 7=>(r (fn7 4 5 3 2 1 0 6 i) * (i.val+1)) % d) h7
  · refine ⟨perm7OfPair (fn7 1 0 6 5 2 3 4) (fn7 1 0 4 5 6 3 2) (by decide) (by decide),?_⟩
    exact distinct7_sound (fun i:Fin 7=>(r (fn7 1 0 6 5 2 3 4 i) * (i.val+1)) % d) h8
  · refine ⟨perm7OfPair (fn7 0 3 2 5 1 4 6) (fn7 0 4 2 1 5 3 6) (by decide) (by decide),?_⟩
    exact distinct7_sound (fun i:Fin 7=>(r (fn7 0 3 2 5 1 4 6 i) * (i.val+1)) % d) h9
  · refine ⟨perm7OfPair (fn7 1 0 4 6 3 2 5) (fn7 1 0 5 4 2 6 3) (by decide) (by decide),?_⟩
    exact distinct7_sound (fun i:Fin 7=>(r (fn7 1 0 4 6 3 2 5 i) * (i.val+1)) % d) h10
  · refine ⟨perm7OfPair (fn7 3 6 0 2 1 5 4) (fn7 2 4 3 0 6 5 1) (by decide) (by decide),?_⟩
    exact distinct7_sound (fun i:Fin 7=>(r (fn7 3 6 0 2 1 5 4 i) * (i.val+1)) % d) h11
  · refine ⟨perm7OfPair (fn7 0 3 5 6 2 4 1) (fn7 0 6 4 1 5 2 3) (by decide) (by decide),?_⟩
    exact distinct7_sound (fun i:Fin 7=>(r (fn7 0 3 5 6 2 4 1 i) * (i.val+1)) % d) h12
private theorem checkList7_sound (d:ℕ) (L:List ℕ) (hL:L.length=7)
    (hchk:checkList7 d L=true) :
    ∃ σ:Equiv.Perm (Fin 7),
      ∀ i j:Fin 7,
        (L[(σ i).val]'(by omega) * (i.val+1)) % d =
        (L[(σ j).val]'(by omega) * (j.val+1)) % d → i=j:=by
  rcases L with _ | ⟨r0,_ | ⟨r1,_ | ⟨r2,_ | ⟨r3,_ | ⟨r4,_ | ⟨r5,_ | ⟨r6,_ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hL)
  dsimp only [checkList7] at hchk
  let r:Fin 7 → ℕ:=fun i=>([r0,r1,r2,r3,r4,r5,r6])[i.val]'i.isLt
  exact checkTuple7_sound d r hchk
private def col7Count (d a b:ℕ):ℕ :=
  ((List.range 7).flatMap fun i=>(List.range 7).filter fun j =>
    decide (i≠j∧(a * (i+1)) % d=(b * (j+1)) % d)).length
private theorem col7Count_eq_card (d a b:ℕ) :
    col7Count d a b =
      ((univ:Finset (Fin 7 × Fin 7)).filter fun q =>
        q.1≠q.2∧(a * (q.1.val+1)) % d=(b * (q.2.val+1)) % d).card:=by
  have hrow (i:Fin 7) :
      ((List.range 7).filter fun j =>
        decide (i.val≠j∧(a * (i.val+1)) % d=(b * (j+1)) % d)).length =
      ((univ:Finset (Fin 7)).filter fun j =>
        i≠j∧(a * (i.val+1)) % d=(b * (j.val+1)) % d).card:=by
    have h:=range_filter_length_eq_fin_card 7
      (fun j=>decide (i≠j∧(a * (i.val+1)) % d=(b * (j.val+1)) % d))
    have hcongr :
        ((List.range 7).filter fun j =>
          decide (i.val≠j∧(a * (i.val+1)) % d=(b * (j+1)) % d)) =
        ((List.range 7).filter fun j =>
          if hj:j < 7 then decide (i≠⟨j,hj⟩∧(a * (i.val+1)) % d=(b * (j+1)) % d)
          else false):=by
      apply List.filter_congr
      intro j hj
      have hj7:j < 7:=List.mem_range.mp hj
      simp [hj7,Fin.ext_iff]
    rw [hcongr,h];simp
  unfold col7Count
  rw [Finset.card_filter,Fintype.sum_prod_type]
  have hsum:∑ i:Fin 7,∑ j:Fin 7,
        (if i≠j∧(a * (i.val+1)) % d=(b * (j.val+1)) % d then 1 else 0) =
      ∑ i:Fin 7,((univ:Finset (Fin 7)).filter fun j =>
        i≠j∧(a * (i.val+1)) % d=(b * (j.val+1)) % d).card:=by
    refine Finset.sum_congr rfl fun i _=>?_;rw [Finset.card_filter]
  rw [hsum,Fin.sum_univ_seven,← hrow 0,← hrow 1,← hrow 2,← hrow 3,← hrow 4,← hrow 5,
    ← hrow 6]
  simp [List.range_succ,List.range_zero];omega
private theorem col7Count_symm (d a b:ℕ):col7Count d a b=col7Count d b a:=by
  rw [col7Count_eq_card,col7Count_eq_card]
  refine Finset.card_bij (fun q _=>(q.2,q.1)) ?_ ?_ ?_
  · intro q hq;have hq':=(mem_filter.mp hq).2
    exact mem_filter.mpr ⟨mem_univ _,hq'.1.symm,hq'.2.symm⟩
  · intro q₁ _ q₂ _ h;exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  · intro q hq;have hq':=(mem_filter.mp hq).2
    exact ⟨(q.2,q.1),mem_filter.mpr ⟨mem_univ _,hq'.1.symm,hq'.2.symm⟩,rfl⟩
private theorem sum_incPairs7 (f:Fin 7 → Fin 7 → ℕ) :
    ∑ p∈(univ:Finset (Fin 7 × Fin 7)).filter (fun p=>p.1 < p.2),f p.1 p.2 =
      f 0 1+f 0 2+f 0 3+f 0 4+f 0 5+f 0 6 +
      f 1 2+f 1 3+f 1 4+f 1 5+f 1 6 +
      f 2 3+f 2 4+f 2 5+f 2 6 +
      f 3 4+f 3 5+f 3 6 +
      f 4 5+f 4 6 +
      f 5 6:=by
  have h:(univ:Finset (Fin 7 × Fin 7)).filter (fun p=>p.1 < p.2) =
      ({(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),
        (1,2),(1,3),(1,4),(1,5),(1,6),
        (2,3),(2,4),(2,5),(2,6),
        (3,4),(3,5),(3,6),
        (4,5),(4,6),
        (5,6)}:Finset (Fin 7 × Fin 7)):=by decide +kernel
  rw [h]
  simp only [Finset.sum_insert,Finset.sum_singleton,Finset.mem_insert,Finset.mem_singleton,
    Prod.mk.injEq,Fin.reduceEq,and_self,and_false,false_and,or_self,not_false_eq_true,
    Nat.add_assoc]
private theorem sum_incPairs7_perm (w:Fin 7 → Fin 7 → ℕ)
    (hsymm:∀ i j,w i j=w j i) (π:Equiv.Perm (Fin 7)) :
    ∑ p∈(univ:Finset (Fin 7 × Fin 7)).filter (fun p=>p.1 < p.2),w (π p.1) (π p.2) =
    ∑ p∈(univ:Finset (Fin 7 × Fin 7)).filter (fun p=>p.1 < p.2),w p.1 p.2:=by
  refine Finset.sum_bij
    (fun p _=>if π p.1 < π p.2 then (π p.1,π p.2) else (π p.2,π p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    have hlt:p.1 < p.2:=(mem_filter.mp hp).2
    have hne:π p.1≠π p.2:=π.injective.ne hlt.ne
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) hne.symm
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1:p₁.1 < p₁.2:=(mem_filter.mp hp₁).2
    have h2:p₂.1 < p₂.2:=(mem_filter.mp hp₂).2
    split_ifs at heq with ha hb hb
    · exact Prod.ext (π.injective (Prod.mk.inj heq).1) (π.injective (Prod.mk.inj heq).2)
    · have e1:=π.injective (Prod.mk.inj heq).1
      have e2:=π.injective (Prod.mk.inj heq).2
      omega
    · have e1:=π.injective (Prod.mk.inj heq).1
      have e2:=π.injective (Prod.mk.inj heq).2
      omega
    · exact Prod.ext (π.injective (Prod.mk.inj heq).2) (π.injective (Prod.mk.inj heq).1)
  · intro q hq
    have hqlt:q.1 < q.2:=(mem_filter.mp hq).2
    have hne:π.symm q.1≠π.symm q.2:=π.symm.injective.ne hqlt.ne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨(π.symm q.1,π.symm q.2),mem_filter.mpr ⟨mem_univ _,hlt⟩,?_⟩
      simp [hqlt]
    · refine ⟨(π.symm q.2,π.symm q.1),mem_filter.mpr ⟨mem_univ _,hgt⟩,?_⟩
      simp [not_lt.mpr hqlt.le]
  · intro p _
    split_ifs
    · rfl
    · exact hsymm _ _
private theorem mul_unit_mod_iff {d u uinv x y:ℕ} (hu:(u * uinv) % d=1) :
    (u * x) % d=(u * y) % d↔x % d=y % d:=by
  constructor
  · intro h
    have h1:(uinv * ((u * x) % d)) % d=(uinv * ((u * y) % d)) % d:=by rw [h]
    rw [Nat.mul_mod_mod,Nat.mul_mod_mod,← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm uinv u] at h1
    rw [Nat.mul_mod (u * uinv) x,Nat.mul_mod (u * uinv) y,hu,one_mul,one_mul,
      Nat.mod_mod,Nat.mod_mod] at h1
    exact h1
  · intro h
    rw [Nat.mul_mod,Nat.mul_mod u y,h]
private theorem col7Count_mul_unit {d u uinv a b:ℕ} (hu:(u * uinv) % d=1) :
    col7Count d ((u * a) % d) ((u * b) % d)=col7Count d a b:=by
  rw [col7Count_eq_card,col7Count_eq_card]
  congr 1;ext q
  simp only [mem_filter,mem_univ,true_and]
  apply and_congr_right;intro _
  rw [Nat.mod_mul_mod,Nat.mod_mul_mod,Nat.mul_assoc,Nat.mul_assoc]
  exact mul_unit_mod_iff hu
private theorem tri_step_nat (n:ℕ):n+n * (n - 1) / 2=(n+1) * n / 2:=by
  cases n with
  | zero=>simp
  | succ k =>
    have hev:Even ((k+1) * k):=by
      rcases Nat.even_or_odd k with ⟨m,rfl⟩ | ⟨m,rfl⟩
      · exact ⟨(m+m+1) * m,by ring⟩
      · exact ⟨(m+1) * (2 * m+1),by ring⟩
    obtain ⟨t,ht⟩:=hev
    have h1:(k+1) * k / 2=t:=by omega
    have h2:(k+2) * (k+1)=2 * (t+k+1):=by linarith
    have h3:(k+2) * (k+1) / 2=t+k+1:=by omega
    simp only [Nat.add_sub_cancel,h1,h3]
    omega
private def powTab11 (k:ℕ):ℕ:=(if k ≤ 4 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 1 else 2) else 4) else (if k ≤ 3 then 8 else 5)) else (if k ≤ 7 then (if k ≤ 6 then (if k ≤ 5 then 10 else 9) else 7) else (if k ≤ 8 then 3 else 6)))
private def logTab11 (k:ℕ):ℕ:=(if k ≤ 5 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 0 else 0) else 1) else (if k ≤ 4 then (if k ≤ 3 then 8 else 2) else 4)) else (if k ≤ 8 then (if k ≤ 7 then (if k ≤ 6 then 9 else 7) else 3) else (if k ≤ 9 then 6 else 5)))
private def colExpTab11 (k:ℕ):ℕ:=(if k ≤ 4 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 0 else 5) else 5) else (if k ≤ 3 then 5 else 4)) else (if k ≤ 7 then (if k ≤ 6 then (if k ≤ 5 then 4 else 4) else 5) else (if k ≤ 8 then 5 else 5)))
private def powTab13 (k:ℕ):ℕ:=(if k ≤ 5 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 1 else 2) else 4) else (if k ≤ 4 then (if k ≤ 3 then 8 else 3) else 6)) else (if k ≤ 8 then (if k ≤ 7 then (if k ≤ 6 then 12 else 11) else 9) else (if k ≤ 10 then (if k ≤ 9 then 5 else 10) else 7)))
private def logTab13 (k:ℕ):ℕ:=(if k ≤ 6 then (if k ≤ 3 then (if k ≤ 1 then (if k ≤ 0 then 0 else 0) else (if k ≤ 2 then 1 else 4)) else (if k ≤ 5 then (if k ≤ 4 then 2 else 9) else 5)) else (if k ≤ 9 then (if k ≤ 8 then (if k ≤ 7 then 11 else 3) else 8) else (if k ≤ 11 then (if k ≤ 10 then 10 else 7) else 6)))
private def colExpTab13 (k:ℕ):ℕ:=(if k ≤ 5 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 0 else 4) else 4) else (if k ≤ 4 then (if k ≤ 3 then 4 else 4) else 4)) else (if k ≤ 8 then (if k ≤ 7 then (if k ≤ 6 then 2 else 4) else 4) else (if k ≤ 10 then (if k ≤ 9 then 4 else 4) else 4)))
private def powTab17 (k:ℕ):ℕ:=(if k ≤ 7 then (if k ≤ 3 then (if k ≤ 1 then (if k ≤ 0 then 1 else 3) else (if k ≤ 2 then 9 else 10)) else (if k ≤ 5 then (if k ≤ 4 then 13 else 5) else (if k ≤ 6 then 15 else 11))) else (if k ≤ 11 then (if k ≤ 9 then (if k ≤ 8 then 16 else 14) else (if k ≤ 10 then 8 else 7)) else (if k ≤ 13 then (if k ≤ 12 then 4 else 12) else (if k ≤ 14 then 2 else 6))))
private def logTab17 (k:ℕ):ℕ:=(if k ≤ 8 then (if k ≤ 4 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 0 else 0) else 14) else (if k ≤ 3 then 1 else 12)) else (if k ≤ 6 then (if k ≤ 5 then 5 else 15) else (if k ≤ 7 then 11 else 10))) else (if k ≤ 12 then (if k ≤ 10 then (if k ≤ 9 then 2 else 3) else (if k ≤ 11 then 7 else 13)) else (if k ≤ 14 then (if k ≤ 13 then 4 else 9) else (if k ≤ 15 then 6 else 8))))
private def colExpTab17 (k:ℕ):ℕ:=(if k ≤ 7 then (if k ≤ 3 then (if k ≤ 1 then (if k ≤ 0 then 0 else 4) else (if k ≤ 2 then 3 else 3)) else (if k ≤ 5 then (if k ≤ 4 then 3 else 3) else (if k ≤ 6 then 3 else 2))) else (if k ≤ 11 then (if k ≤ 9 then (if k ≤ 8 then 0 else 2) else (if k ≤ 10 then 3 else 3)) else (if k ≤ 13 then (if k ≤ 12 then 3 else 3) else (if k ≤ 14 then 3 else 4))))
private def powTab19 (k:ℕ):ℕ:=(if k ≤ 8 then (if k ≤ 4 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 1 else 2) else 4) else (if k ≤ 3 then 8 else 16)) else (if k ≤ 6 then (if k ≤ 5 then 13 else 7) else (if k ≤ 7 then 14 else 9))) else (if k ≤ 13 then (if k ≤ 11 then (if k ≤ 10 then (if k ≤ 9 then 18 else 17) else 15) else (if k ≤ 12 then 11 else 3)) else (if k ≤ 15 then (if k ≤ 14 then 6 else 12) else (if k ≤ 16 then 5 else 10))))
private def logTab19 (k:ℕ):ℕ:=(if k ≤ 9 then (if k ≤ 4 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 0 else 0) else 1) else (if k ≤ 3 then 13 else 2)) else (if k ≤ 7 then (if k ≤ 6 then (if k ≤ 5 then 16 else 14) else 6) else (if k ≤ 8 then 3 else 8))) else (if k ≤ 14 then (if k ≤ 12 then (if k ≤ 11 then (if k ≤ 10 then 17 else 12) else 15) else (if k ≤ 13 then 5 else 7)) else (if k ≤ 16 then (if k ≤ 15 then 11 else 4) else (if k ≤ 17 then 10 else 9))))
private def colExpTab19 (k:ℕ):ℕ:=(if k ≤ 8 then (if k ≤ 4 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 0 else 3) else 3) else (if k ≤ 3 then 2 else 3)) else (if k ≤ 6 then (if k ≤ 5 then 3 else 3) else (if k ≤ 7 then 2 else 2))) else (if k ≤ 13 then (if k ≤ 11 then (if k ≤ 10 then (if k ≤ 9 then 0 else 2) else 2) else (if k ≤ 12 then 3 else 3)) else (if k ≤ 15 then (if k ≤ 14 then 3 else 2) else (if k ≤ 16 then 3 else 3))))
private def powTab23 (k:ℕ):ℕ:=(if k ≤ 10 then (if k ≤ 5 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 1 else 5) else 2) else (if k ≤ 4 then (if k ≤ 3 then 10 else 4) else 20)) else (if k ≤ 8 then (if k ≤ 7 then (if k ≤ 6 then 8 else 17) else 16) else (if k ≤ 9 then 11 else 9))) else (if k ≤ 16 then (if k ≤ 13 then (if k ≤ 12 then (if k ≤ 11 then 22 else 18) else 21) else (if k ≤ 15 then (if k ≤ 14 then 13 else 19) else 3)) else (if k ≤ 19 then (if k ≤ 18 then (if k ≤ 17 then 15 else 6) else 7) else (if k ≤ 20 then 12 else 14))))
private def logTab23 (k:ℕ):ℕ:=(if k ≤ 11 then (if k ≤ 5 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 0 else 0) else 2) else (if k ≤ 4 then (if k ≤ 3 then 16 else 4) else 1)) else (if k ≤ 8 then (if k ≤ 7 then (if k ≤ 6 then 18 else 19) else 6) else (if k ≤ 10 then (if k ≤ 9 then 10 else 3) else 9))) else (if k ≤ 17 then (if k ≤ 14 then (if k ≤ 13 then (if k ≤ 12 then 20 else 14) else 21) else (if k ≤ 16 then (if k ≤ 15 then 17 else 8) else 7)) else (if k ≤ 20 then (if k ≤ 19 then (if k ≤ 18 then 12 else 15) else 5) else (if k ≤ 21 then 13 else 11))))
private def colExpTab23 (k:ℕ):ℕ:=(if k ≤ 10 then (if k ≤ 5 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 0 else 3) else 3) else (if k ≤ 4 then (if k ≤ 3 then 3 else 3) else 2)) else (if k ≤ 8 then (if k ≤ 7 then (if k ≤ 6 then 2 else 2) else 2) else (if k ≤ 9 then 0 else 1))) else (if k ≤ 16 then (if k ≤ 13 then (if k ≤ 12 then (if k ≤ 11 then 0 else 1) else 0) else (if k ≤ 15 then (if k ≤ 14 then 2 else 2) else 2)) else (if k ≤ 19 then (if k ≤ 18 then (if k ≤ 17 then 2 else 3) else 3) else (if k ≤ 20 then 3 else 3))))
private def powTab29 (k:ℕ):ℕ:=(if k ≤ 13 then (if k ≤ 6 then (if k ≤ 3 then (if k ≤ 1 then (if k ≤ 0 then 1 else 2) else (if k ≤ 2 then 4 else 8)) else (if k ≤ 5 then (if k ≤ 4 then 16 else 3) else 6)) else (if k ≤ 10 then (if k ≤ 8 then (if k ≤ 7 then 12 else 24) else (if k ≤ 9 then 19 else 9)) else (if k ≤ 12 then (if k ≤ 11 then 18 else 7) else 14))) else (if k ≤ 20 then (if k ≤ 17 then (if k ≤ 15 then (if k ≤ 14 then 28 else 27) else (if k ≤ 16 then 25 else 21)) else (if k ≤ 19 then (if k ≤ 18 then 13 else 26) else 23)) else (if k ≤ 24 then (if k ≤ 22 then (if k ≤ 21 then 17 else 5) else (if k ≤ 23 then 10 else 20)) else (if k ≤ 26 then (if k ≤ 25 then 11 else 22) else 15))))
private def logTab29 (k:ℕ):ℕ:=(if k ≤ 14 then (if k ≤ 7 then (if k ≤ 3 then (if k ≤ 1 then (if k ≤ 0 then 0 else 0) else (if k ≤ 2 then 1 else 5)) else (if k ≤ 5 then (if k ≤ 4 then 2 else 22) else (if k ≤ 6 then 6 else 12))) else (if k ≤ 11 then (if k ≤ 9 then (if k ≤ 8 then 3 else 10) else (if k ≤ 10 then 23 else 25)) else (if k ≤ 13 then (if k ≤ 12 then 7 else 18) else 13))) else (if k ≤ 21 then (if k ≤ 18 then (if k ≤ 16 then (if k ≤ 15 then 27 else 4) else (if k ≤ 17 then 21 else 11)) else (if k ≤ 20 then (if k ≤ 19 then 9 else 24) else 17)) else (if k ≤ 25 then (if k ≤ 23 then (if k ≤ 22 then 26 else 20) else (if k ≤ 24 then 8 else 16)) else (if k ≤ 27 then (if k ≤ 26 then 19 else 15) else 14))))
private def colExpTab29 (k:ℕ):ℕ:=(if k ≤ 13 then (if k ≤ 6 then (if k ≤ 3 then (if k ≤ 1 then (if k ≤ 0 then 0 else 3) else (if k ≤ 2 then 1 else 1)) else (if k ≤ 5 then (if k ≤ 4 then 2 else 2) else 3)) else (if k ≤ 10 then (if k ≤ 8 then (if k ≤ 7 then 2 else 1) else (if k ≤ 9 then 0 else 2)) else (if k ≤ 12 then (if k ≤ 11 then 2 else 2) else 0))) else (if k ≤ 20 then (if k ≤ 17 then (if k ≤ 15 then (if k ≤ 14 then 0 else 0) else (if k ≤ 16 then 2 else 2)) else (if k ≤ 19 then (if k ≤ 18 then 2 else 0) else 1)) else (if k ≤ 24 then (if k ≤ 22 then (if k ≤ 21 then 2 else 3) else (if k ≤ 23 then 2 else 2)) else (if k ≤ 26 then (if k ≤ 25 then 1 else 1) else 3))))
private def checkRangeFrom (lo:ℕ):ℕ → (ℕ → Bool) → Bool
  | 0,_=>true
  | k+1,f=>f lo && checkRangeFrom (lo+1) k f
private theorem checkRangeFrom_sound (lo k:ℕ) (f:ℕ → Bool)
    (h:checkRangeFrom lo k f=true) :
    ∀ e,lo ≤ e → e < lo+k → f e=true:=by
  induction k generalizing lo with
  | zero=>intro e h1 h2;omega
  | succ k ih =>
    simp only [checkRangeFrom,Bool.and_eq_true] at h
    intro e h1 h2
    by_cases he:e=lo
    · exact he ▸ h.1
    · exact ih (lo+1) h.2 e (by omega) (by omega)
private def addColE (m:ℕ) (colE:ℕ → ℕ) (e:ℕ):List ℕ → ℕ
  | []=>0
  | y :: ys=>colE ((e+m - y) % m)+addColE m colE e ys
private def pairSumE (m:ℕ) (colE:ℕ → ℕ):List ℕ → ℕ
  | []=>0
  | x :: xs=>addColE m colE x xs+pairSumE m colE xs
private theorem addColE_le (m maxW:ℕ) (hm:0 < m) (colE:ℕ → ℕ)
    (hmax:∀ k < m,colE k ≤ maxW) (e:ℕ) (ys:List ℕ) :
    addColE m colE e ys ≤ ys.length * maxW:=by
  induction ys with
  | nil=>simp [addColE]
  | cons y ys ih =>
    simp only [addColE,List.length_cons,Nat.add_mul,one_mul]
    have h1:=hmax ((e+m - y) % m) (Nat.mod_lt _ hm)
    omega
private theorem pairSumE_append_le (m maxW:ℕ) (hm:0 < m) (colE:ℕ → ℕ)
    (hmax:∀ k < m,colE k ≤ maxW) (L₁ L₂:List ℕ) :
    pairSumE m colE (L₁ ++ L₂) ≤
      pairSumE m colE L₂+(L₁.length * L₂.length+L₁.length * (L₁.length - 1) / 2) * maxW:=by
  induction L₁ with
  | nil=>simp
  | cons x xs ih =>
    simp only [List.cons_append,pairSumE,List.length_cons]
    have hadd:=addColE_le m maxW hm colE hmax x (xs ++ L₂)
    rw [List.length_append] at hadd
    have htri:=tri_step_nat xs.length
    have hmul:(xs.length+L₂.length) * maxW +
        (xs.length * L₂.length+xs.length * (xs.length - 1) / 2) * maxW =
        ((xs.length+1) * L₂.length+(xs.length+1) * xs.length / 2) * maxW:=by
      rw [← Nat.add_mul]
      congr 1
      have:(xs.length+1) * L₂.length=xs.length * L₂.length+L₂.length:=by ring
      omega
    simp only [Nat.add_sub_cancel]
    omega
private def gapChain (G:ℕ):ℕ → List ℕ → ℕ → Prop
  | last,[],e6=>last < e6∧e6 ≤ last+G
  | last,e :: rest,e6=>last < e∧e ≤ last+G∧gapChain G e rest e6
private theorem gapChain_bounds (G:ℕ) (es:List ℕ) :
    ∀ a b,gapChain G a es b → a+es.length < b∧b ≤ a+(es.length+1) * G:=by
  induction es with
  | nil =>
    intro a b h;simp only [gapChain,List.length_nil,Nat.add_zero,Nat.zero_add,one_mul] at h ⊢;exact h
  | cons e rest ih =>
    intro a b ⟨h1,h2,h3⟩
    obtain ⟨hb1,hb2⟩:=ih e b h3
    simp only [List.length_cons]
    constructor
    · omega
    · have:(rest.length+1+1) * G=G+(rest.length+1) * G:=by ring
      omega
private def checkGapLoop (p m G e6 maxW:ℕ) (powT colE:ℕ → ℕ) :
    ℕ → ℕ → List ℕ → ℕ → Bool
  | 0,_,chosen,tot =>
      if tot < 42 then true else checkList7 p (chosen.map powT)
  | rem+1,last,chosen,tot =>
      let remP:=(rem+1) * (7 - (rem+1))+(rem+1) * rem / 2
      if tot+remP * maxW < 42 then true
      else
        let lo:=max (last+1) (e6 - (rem+1) * G)
        let hi:=min (last+G) (e6 - (rem+1))
        checkRangeFrom lo (hi+1 - lo) fun e =>
          checkGapLoop p m G e6 maxW powT colE rem e (e :: chosen)
            (tot+addColE m colE e chosen)
private theorem checkGapLoop_sound (p m G e6 maxW:ℕ) (hm:0 < m) (powT colE:ℕ → ℕ)
    (hmax:∀ k < m,colE k ≤ maxW) (rem:ℕ) :
    ∀ (last:ℕ) (chosen:List ℕ) (tot:ℕ),
      chosen.length+rem=7 →
      tot=pairSumE m colE chosen →
      checkGapLoop p m G e6 maxW powT colE rem last chosen tot=true →
      ∀ (es:List ℕ),
        es.length=rem →
        gapChain G last es e6 →
        42 ≤ pairSumE m colE (es.reverse ++ chosen) →
        checkList7 p ((es.reverse ++ chosen).map powT)=true:=by
  induction rem with
  | zero =>
    intro last chosen tot _ htot hchk es hes _ hsum
    have hnil:es=[]:=List.eq_nil_of_length_eq_zero hes
    subst hnil
    simp only [List.reverse_nil,List.nil_append] at hsum ⊢
    unfold checkGapLoop at hchk
    rw [htot] at hchk
    split_ifs at hchk with hlt
    · omega
    · exact hchk
  | succ rem ih =>
    intro last chosen tot hlen htot hchk es hes hgap hsum
    rcases es with _ | ⟨e,rest⟩
    · simp at hes
    simp only [List.length_cons,Nat.add_right_cancel_iff] at hes
    have hrev:(e :: rest).reverse ++ chosen=rest.reverse ++ (e :: chosen):=by
      simp [List.reverse_cons,List.append_assoc]
    rw [hrev] at hsum ⊢
    unfold checkGapLoop at hchk
    dsimp only at hchk
    split_ifs at hchk with hprune
    · exfalso
      have hle:=pairSumE_append_le m maxW hm colE hmax (e :: rest).reverse chosen
      have hcl:chosen.length=7 - (rem+1):=by omega
      rw [hrev,List.length_reverse,List.length_cons,hes,hcl] at hle
      simp only [Nat.add_sub_cancel] at hle
      omega
    · obtain ⟨hlt_e,hle_e,hgap_rest⟩:=hgap
      obtain ⟨hb1,hb2⟩:=gapChain_bounds G rest e e6 hgap_rest
      rw [hes] at hb1 hb2
      let lo:=max (last+1) (e6 - (rem+1) * G)
      let hi:=min (last+G) (e6 - (rem+1))
      have hlo:lo ≤ e:=max_le (by omega) (by omega)
      have hhi:e ≤ hi:=le_min hle_e (by omega)
      have hsub_chk:=checkRangeFrom_sound lo (hi+1 - lo) _ hchk e hlo (by omega)
      have hlen':(e :: chosen).length+rem=7:=by simp only [List.length_cons];omega
      have htot':tot+addColE m colE e chosen=pairSumE m colE (e :: chosen):=by
        simp only [pairSumE,htot];omega
      exact ih e (e :: chosen) (tot+addColE m colE e chosen) hlen' htot' hsub_chk
        rest hes hgap_rest hsum
private def checkPrimeGapRange (p m maxW:ℕ) (powT colE:ℕ → ℕ) (gLo gCount:ℕ):Bool :=
  checkRangeFrom gLo gCount fun G =>
    let e6:=m - G
    if e6 < 6 || 6 * G < e6 then true
    else checkGapLoop p m G e6 maxW powT colE 5 0 [e6,0] (pairSumE m colE [e6,0])
private theorem exists_perm_seven_prim_core {G:Type*} [CommGroup G] [Finite G]
    (p m maxW:ℕ) (hm:m=p - 1) (hp11:11 ≤ p)
    (powT logT colE:ℕ → ℕ)
    (hlog:∀ x:Fin p,0 < x.val → logT x.val < m∧powT (logT x.val)=x.val)
    (hpow_mul:∀ a b:Fin m,(powT a.val * powT b.val) % p=powT ((a.val+b.val) % m))
    (hpow_inv:∀ b:Fin m,(powT b.val * powT ((m - b.val) % m)) % p=1)
    (hcolE_spec:∀ k:Fin m,colE k.val=col7Count p 1 (powT k.val))
    (hcolE_max:∀ k:Fin m,colE k.val ≤ maxW)
    (hcert:∀ G,G < m → 6 ≤ m - G → m - G ≤ 6 * G →
      checkGapLoop p m G (m - G) maxW powT colE 5 0 [m - G,0] (pairSumE m colE [m - G,0])=true)
    (a:Fin 7 → G) (ha:Function.Injective a)
    (hclass:∀ i,zpowers (a i)=zpowers (a 0)) (hord:orderOf (a 0)=p) :
    ∃ σ:Equiv.Perm (Fin 7),Function.Injective (fun i:Fin 7=>a (σ i)^(i.val+1)):=by
  classical
  have hm_pos:0 < m:=by omega
  have hmem (i:Fin 7):a i∈zpowers (a 0):=(hclass i) ▸ mem_zpowers (a i)
  have hbase:a 0≠1:=by
    intro hx;have:=orderOf_eq_one_iff.mpr hx;omega
  let eqZ:Fin p ≃ zpowers (a 0) :=
    (finCongr hord.symm).trans (finEquivZPowers (isOfFinOrder_of_finite (a 0)))
  let r:Fin 7 → Fin p:=fun i=>eqZ.symm ⟨a i,hmem i⟩
  have hrep (i:Fin 7):a 0^(r i).val=a i :=
    congrArg Subtype.val (eqZ.apply_symm_apply ⟨a i,hmem i⟩)
  have hr_inj:Function.Injective (fun i:Fin 7=>(r i).val):=fun i j h=>by
    dsimp only at h;apply ha;rw [← hrep i,← hrep j,h]
  have hr_pos (i:Fin 7):0 < (r i).val:=by
    by_contra h0
    have hv:(r i).val=0:=by omega
    have ha1:a i=1:=by rw [← hrep i,hv,pow_zero]
    have h0m:a 0∈zpowers (a i):=(hclass i).symm ▸ mem_zpowers (a 0)
    rw [ha1,zpowers_one_eq_bot,mem_bot] at h0m
    exact hbase h0m
  let slots (q:Fin 7 × Fin 7):Finset (Fin 7 × Fin 7) :=
    univ.filter fun s=>s.1≠s.2∧a q.1^(s.1.val+1)=a q.2^(s.2.val+1)
  let incPairs:Finset (Fin 7 × Fin 7):=univ.filter fun q=>q.1 < q.2
  by_cases hle41:∑ q∈incPairs,(slots q).card ≤ 41
  · exact exists_perm_seven_of_sum_le_41 a hle41
  have hge42:42 ≤ ∑ q∈incPairs,(slots q).card:=by omega
  have hslot_card (i j:Fin 7):(slots (i,j)).card=col7Count p (r i).val (r j).val:=by
    rw [col7Count_eq_card]
    congr 1;ext s
    simp only [slots,mem_filter,mem_univ,true_and]
    apply and_congr_right;intro _
    rw [← hrep i,← hrep j,← pow_mul,← pow_mul,pow_eq_pow_iff_modEq,hord]
    rfl
  let lg (i:Fin 7):ℕ:=logT (r i).val
  have hlg_lt (i:Fin 7):lg i < m:=(hlog (r i) (hr_pos i)).1
  have hpow_lg (i:Fin 7):powT (lg i)=(r i).val:=(hlog (r i) (hr_pos i)).2
  have hlg_inj:Function.Injective lg:=fun i j h =>
    hr_inj (by dsimp only;rw [← hpow_lg i,← hpow_lg j,h])
  have hcolE_pair (x y:ℕ) (hx:x < m) (hy:y < m) :
      colE ((x+m - y) % m)=col7Count p (powT x) (powT y):=by
    have hinv:=hpow_inv ⟨y,hy⟩
    have hmul_eq:(powT ((m - y) % m) * powT x) % p=powT ((x+m - y) % m):=by
      have:=hpow_mul ⟨(m - y) % m,Nat.mod_lt _ hm_pos⟩ ⟨x,hx⟩
      have harg:((m - y) % m+x) % m=(x+m - y) % m:=by
        rw [Nat.mod_add_mod,Nat.add_comm (m - y) x]
        congr 1;omega
      simpa [harg] using this
    have hmul_y:(powT ((m - y) % m) * powT y) % p=1:=by
      rw [Nat.mul_comm];exact hinv
    have hc:=col7Count_mul_unit (d:=p) (u:=powT ((m - y) % m)) (uinv:=powT y)
      (a:=powT x) (b:=powT y) (by rw [Nat.mul_comm];exact hinv)
    rw [hmul_eq,hmul_y] at hc
    rw [← hc,col7Count_symm,hcolE_spec ⟨(x+m - y) % m,Nat.mod_lt _ hm_pos⟩]
  let Slg:Finset ℕ:=univ.image lg
  have hSlg_card:Slg.card=7:=by
    rw [card_image_of_injective _ hlg_inj,card_univ,Fintype.card_fin]
  let emb:Fin 7 ↪o ℕ:=Slg.orderEmbOfFin hSlg_card
  have hemb_mem (k:Fin 7):∃ i:Fin 7,lg i=emb k:=by
    obtain ⟨i,_,hi⟩:=mem_image.mp (Slg.orderEmbOfFin_mem hSlg_card k)
    exact ⟨i,hi⟩
  let idxOf:Fin 7 → Fin 7:=fun k=>(hemb_mem k).choose
  have hlg_idxOf (k:Fin 7):lg (idxOf k)=emb k:=(hemb_mem k).choose_spec
  have hidxOf_inj:Function.Injective idxOf:=fun k₁ k₂ h =>
    emb.injective (by rw [← hlg_idxOf k₁,← hlg_idxOf k₂,h])
  let πSort:Equiv.Perm (Fin 7) :=
    Equiv.ofBijective idxOf ((Fintype.bijective_iff_injective_and_card idxOf).mpr ⟨hidxOf_inj,rfl⟩)
  have he_lt (k:Fin 7):emb k < m:=by rw [← hlg_idxOf k];exact hlg_lt _
  have he_mono:∀ {i j:Fin 7},i < j → emb i < emb j:=fun h=>emb.strictMono h
  let gap (k:Fin 7):ℕ :=
    if hk:k.val < 6 then emb ⟨k.val+1,by omega⟩ - emb k else emb 0+m - emb 6
  have hgap_pos (k:Fin 7):1 ≤ gap k:=by
    dsimp [gap];split_ifs with hk
    · have:=he_mono (show k < ⟨k.val+1,by omega⟩ from Fin.lt_def.mpr (by dsimp;omega))
      omega
    · have:=he_lt 6;omega
  have hgap_sum:∑ k:Fin 7,gap k=m:=by
    rw [Fin.sum_univ_seven]
    have h01:=he_mono (show (0:Fin 7) < 1 by decide)
    have h12:=he_mono (show (1:Fin 7) < 2 by decide)
    have h23:=he_mono (show (2:Fin 7) < 3 by decide)
    have h34:=he_mono (show (3:Fin 7) < 4 by decide)
    have h45:=he_mono (show (4:Fin 7) < 5 by decide)
    have h56:=he_mono (show (5:Fin 7) < 6 by decide)
    have h6m:=he_lt 6
    have hg0:gap 0=emb 1 - emb 0:=rfl
    have hg1:gap 1=emb 2 - emb 1:=rfl
    have hg2:gap 2=emb 3 - emb 2:=rfl
    have hg3:gap 3=emb 4 - emb 3:=rfl
    have hg4:gap 4=emb 5 - emb 4:=rfl
    have hg5:gap 5=emb 6 - emb 5:=rfl
    have hg6:gap 6=emb 0+m - emb 6:=rfl
    rw [hg0,hg1,hg2,hg3,hg4,hg5,hg6]
    omega
  obtain ⟨kmax,_,hkmax⟩:=Finset.exists_max_image (univ:Finset (Fin 7)) gap univ_nonempty
  let Gval:ℕ:=gap kmax
  have hG_le (k:Fin 7):gap k ≤ Gval:=hkmax k (mem_univ k)
  have hG_lt:Gval < m:=by
    have hsum_ge:Gval+6 ≤ ∑ k:Fin 7,gap k:=by
      rw [← Finset.add_sum_erase _ _ (mem_univ kmax)]
      have hrest:∑ k∈(univ:Finset (Fin 7)).erase kmax,1 ≤
          ∑ k∈(univ:Finset (Fin 7)).erase kmax,gap k :=
        sum_le_sum fun k _=>hgap_pos k
      have hcard:((univ:Finset (Fin 7)).erase kmax).card=6:=by
        rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
      simp only [sum_const,smul_eq_mul,mul_one,hcard] at hrest
      omega
    omega
  have hm_le_7G:m ≤ 7 * Gval:=by
    have hle:∑ k:Fin 7,gap k ≤ ∑ _k:Fin 7,Gval:=sum_le_sum fun k _=>hG_le k
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hle
    omega
  have he6_ge6:6 ≤ m - Gval:=by
    have hsum_ge:Gval+6 ≤ ∑ k:Fin 7,gap k:=by
      rw [← Finset.add_sum_erase _ _ (mem_univ kmax)]
      have hrest:∑ k∈(univ:Finset (Fin 7)).erase kmax,1 ≤
          ∑ k∈(univ:Finset (Fin 7)).erase kmax,gap k :=
        sum_le_sum fun k _=>hgap_pos k
      have hcard:((univ:Finset (Fin 7)).erase kmax).card=6:=by
        rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
      simp only [sum_const,smul_eq_mul,mul_one,hcard] at hrest
      omega
    omega
  let rotIdx (t:Fin 7):Fin 7:=⟨(kmax.val+1+t.val) % 7,Nat.mod_lt _ (by decide)⟩
  have hrot_inj:Function.Injective rotIdx:=by
    intro t₁ t₂ h
    have hv:=congrArg Fin.val h;dsimp [rotIdx] at hv
    have:=t₁.isLt;have:=t₂.isLt;have:=kmax.isLt
    exact Fin.ext (by omega)
  let πRot:Equiv.Perm (Fin 7) :=
    Equiv.ofBijective rotIdx ((Fintype.bijective_iff_injective_and_card rotIdx).mpr ⟨hrot_inj,rfl⟩)
  let base:ℕ:=emb (rotIdx 0)
  have hbase_lt:base < m:=he_lt _
  let f (t:Fin 7):ℕ:=(emb (rotIdx t)+m - base) % m
  have hf_lt (t:Fin 7):f t < m:=Nat.mod_lt _ hm_pos
  have hf0:f 0=0:=by
    dsimp [f,base]
    have:emb (rotIdx 0)+m - emb (rotIdx 0)=m:=by omega
    rw [this,Nat.mod_self]
  have hf_step (t:Fin 7) (ht:t.val < 6) :
      f ⟨t.val+1,by omega⟩=f t+gap (rotIdx t):=by
    have hshift (x:ℕ) (hx:x < m) :
        (x+m - base) % m=if base ≤ x then x - base else x+m - base:=by
      split_ifs with hle
      · have:x+m - base=(x - base)+m:=by omega
        rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    let u:=rotIdx t
    let v:=rotIdx ⟨t.val+1,by omega⟩
    have hu_ne:u≠kmax:=by
      intro h;have hv:=congrArg Fin.val h;dsimp [u,rotIdx] at hv
      have:=kmax.isLt;omega
    have hfu:f t=if base ≤ emb u then emb u - base else emb u+m - base :=
      hshift (emb u) (he_lt u)
    have hfv:f ⟨t.val+1,by omega⟩=if base ≤ emb v then emb v - base else emb v+m - base :=
      hshift (emb v) (he_lt v)
    rw [hfu,hfv]
    by_cases hu6:u.val < 6
    · have hv_eq:v=⟨u.val+1,by omega⟩:=by
        ext;dsimp [u,v,rotIdx] at hu6 ⊢;have:=kmax.isLt;omega
      have hgap_u:gap u=emb v - emb u:=by
        dsimp [gap];rw [dif_pos hu6,← hv_eq]
      have huv_lt:emb u < emb v:=he_mono (by rw [hv_eq];exact Fin.lt_def.mpr (by dsimp;omega))
      have hno_cross:¬ (emb u < base∧base ≤ emb v):=by
        rintro ⟨h1,h2⟩
        have hlt1:u < rotIdx 0:=emb.strictMono.lt_iff_lt.mp h1
        have hle2:rotIdx 0 ≤ v:=emb.strictMono.le_iff_le.mp h2
        have hv1:(rotIdx 0).val=(kmax.val+1) % 7:=by dsimp [rotIdx]
        have hu_lt:=Fin.lt_def.mp hlt1
        have hv_le:=Fin.le_def.mp hle2
        have hv_val:v.val=u.val+1:=congrArg Fin.val hv_eq
        have hklt:=kmax.isLt
        have hu_ne':u.val≠kmax.val:=fun h=>hu_ne (Fin.ext h)
        omega
      rw [hgap_u]
      split_ifs <;> omega
    · have hu_eq6:u=6:=Fin.ext (by have:=u.isLt;omega)
      have hv_eq0:v=0:=by
        ext;dsimp [u,v,rotIdx] at hu_eq6 ⊢
        have hu6':(kmax.val+1+t.val) % 7=6:=congrArg Fin.val hu_eq6
        have:=kmax.isLt;omega
      have hgap_u:gap u=emb 0+m - emb 6:=by
        dsimp [gap];rw [dif_neg hu6]
      have hk_lt6:kmax.val < 6:=by
        have:u.val≠kmax.val:=fun h=>hu_ne (Fin.ext h)
        have:=kmax.isLt;omega
      have hrot0_pos:0 < (rotIdx 0).val:=by
        dsimp [rotIdx];omega
      have hb_gt0:emb 0 < base:=he_mono (Fin.lt_def.mpr hrot0_pos)
      have hb_le6:base ≤ emb 6:=emb.monotone (Fin.le_def.mpr (by have:=(rotIdx 0).isLt;omega))
      rw [hgap_u,hu_eq6,hv_eq0,if_neg (by omega),if_pos hb_le6]
      have:=he_lt 6
      omega
  have hf6:f 6=m - Gval:=by
    have hs0:f 1=f 0+gap (rotIdx 0):=hf_step 0 (by decide)
    have hs1:f 2=f 1+gap (rotIdx 1):=hf_step 1 (by decide)
    have hs2:f 3=f 2+gap (rotIdx 2):=hf_step 2 (by decide)
    have hs3:f 4=f 3+gap (rotIdx 3):=hf_step 3 (by decide)
    have hs4:f 5=f 4+gap (rotIdx 4):=hf_step 4 (by decide)
    have hs5:f 6=f 5+gap (rotIdx 5):=hf_step 5 (by decide)
    have hsum_rot:∑ t:Fin 7,gap (rotIdx t)=m:=by
      have:∑ t:Fin 7,gap (πRot t)=∑ k:Fin 7,gap k:=Equiv.sum_comp πRot gap
      simpa [πRot] using this.trans hgap_sum
    rw [Fin.sum_univ_seven] at hsum_rot
    have hrot6:rotIdx 6=kmax:=by
      ext;dsimp [rotIdx];have:=kmax.isLt;omega
    have hg6:gap (rotIdx 6)=Gval:=by rw [hrot6]
    omega
  have hchain:gapChain Gval 0 [f 1,f 2,f 3,f 4,f 5] (m - Gval):=by
    have hs0:f 1=f 0+gap (rotIdx 0):=hf_step 0 (by decide)
    have hs1:f 2=f 1+gap (rotIdx 1):=hf_step 1 (by decide)
    have hs2:f 3=f 2+gap (rotIdx 2):=hf_step 2 (by decide)
    have hs3:f 4=f 3+gap (rotIdx 3):=hf_step 3 (by decide)
    have hs4:f 5=f 4+gap (rotIdx 4):=hf_step 4 (by decide)
    have hs5:f 6=f 5+gap (rotIdx 5):=hf_step 5 (by decide)
    have hp0:=hgap_pos (rotIdx 0);have hl0:=hG_le (rotIdx 0)
    have hp1:=hgap_pos (rotIdx 1);have hl1:=hG_le (rotIdx 1)
    have hp2:=hgap_pos (rotIdx 2);have hl2:=hG_le (rotIdx 2)
    have hp3:=hgap_pos (rotIdx 3);have hl3:=hG_le (rotIdx 3)
    have hp4:=hgap_pos (rotIdx 4);have hl4:=hG_le (rotIdx 4)
    have hp5:=hgap_pos (rotIdx 5);have hl5:=hG_le (rotIdx 5)
    simp only [gapChain]
    refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
      by omega,by omega,by omega,by omega⟩
  let ordPerm:Equiv.Perm (Fin 7) :=
    perm7OfPair (fn7 5 4 3 2 1 6 0) (fn7 6 4 3 2 1 0 5) (by decide) (by decide)
  let L:List ℕ:=[f 5,f 4,f 3,f 2,f 1,m - Gval,0]
  have hL_eq:L=[f 1,f 2,f 3,f 4,f 5].reverse ++ [m - Gval,0]:=rfl
  have hL_get (k:Fin 7):L[k.val]'(by simp [L])=f (ordPerm k):=by
    fin_cases k <;> simp [L,ordPerm,perm7OfPair,fn7,hf0,hf6]
  have hcol_rot (i j:Fin 7) :
      colE ((f i+m - f j) % m)=col7Count p (r (πSort (πRot i))).val (r (πSort (πRot j))).val:=by
    rw [hcolE_pair (f i) (f j) (hf_lt i) (hf_lt j)]
    have harg:(f i+m - f j) % m=(emb (rotIdx i)+m - emb (rotIdx j)) % m:=by
      have hi:=he_lt (rotIdx i);have hj:=he_lt (rotIdx j)
      have h1:(emb (rotIdx i)+m - base) % m+m - (emb (rotIdx j)+m - base) % m ≡
          emb (rotIdx i)+m - emb (rotIdx j) [MOD m]:=by
        by_cases hbi:base ≤ emb (rotIdx i) <;> by_cases hbj:base ≤ emb (rotIdx j)
        · have e1:(emb (rotIdx i)+m - base) % m=emb (rotIdx i) - base:=by
            have:emb (rotIdx i)+m - base=(emb (rotIdx i) - base)+m:=by omega
            rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
          have e2:(emb (rotIdx j)+m - base) % m=emb (rotIdx j) - base:=by
            have:emb (rotIdx j)+m - base=(emb (rotIdx j) - base)+m:=by omega
            rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
          rw [e1,e2]
          have:emb (rotIdx i) - base+m - (emb (rotIdx j) - base)=emb (rotIdx i)+m - emb (rotIdx j):=by omega
          rw [this]
        · have e1:(emb (rotIdx i)+m - base) % m=emb (rotIdx i) - base:=by
            have:emb (rotIdx i)+m - base=(emb (rotIdx i) - base)+m:=by omega
            rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
          have e2:(emb (rotIdx j)+m - base) % m=emb (rotIdx j)+m - base :=
            Nat.mod_eq_of_lt (by omega)
          rw [e1,e2]
          have hsub:emb (rotIdx i)+m - emb (rotIdx j) =
              (emb (rotIdx i) - base+m - (emb (rotIdx j)+m - base))+m:=by omega
          rw [hsub,Nat.ModEq,Nat.add_mod_right]
        · have e1:(emb (rotIdx i)+m - base) % m=emb (rotIdx i)+m - base :=
            Nat.mod_eq_of_lt (by omega)
          have e2:(emb (rotIdx j)+m - base) % m=emb (rotIdx j) - base:=by
            have:emb (rotIdx j)+m - base=(emb (rotIdx j) - base)+m:=by omega
            rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
          rw [e1,e2]
          have hsub:emb (rotIdx i)+m - base+m - (emb (rotIdx j) - base) =
              (emb (rotIdx i)+m - emb (rotIdx j))+m:=by omega
          rw [hsub,Nat.ModEq,Nat.add_mod_right]
        · have e1:(emb (rotIdx i)+m - base) % m=emb (rotIdx i)+m - base :=
            Nat.mod_eq_of_lt (by omega)
          have e2:(emb (rotIdx j)+m - base) % m=emb (rotIdx j)+m - base :=
            Nat.mod_eq_of_lt (by omega)
          rw [e1,e2]
          have:emb (rotIdx i)+m - base+m - (emb (rotIdx j)+m - base) =
              emb (rotIdx i)+m - emb (rotIdx j):=by omega
          rw [this]
      exact h1
    rw [← hcolE_pair (f i) (f j) (hf_lt i) (hf_lt j),harg,
      hcolE_pair (emb (rotIdx i)) (emb (rotIdx j)) (he_lt _) (he_lt _)]
    have hr1:powT (emb (rotIdx i))=(r (πSort (πRot i))).val:=by
      change powT (emb (rotIdx i))=(r (idxOf (rotIdx i))).val
      rw [← hlg_idxOf,hpow_lg]
    have hr2:powT (emb (rotIdx j))=(r (πSort (πRot j))).val:=by
      change powT (emb (rotIdx j))=(r (idxOf (rotIdx j))).val
      rw [← hlg_idxOf,hpow_lg]
    rw [hr1,hr2]
  have hpairSum_eq:pairSumE m colE L=∑ q∈incPairs,(slots q).card:=by
    let πAll:Equiv.Perm (Fin 7):=ordPerm.trans (πRot.trans πSort)
    have hperm_sum:=sum_incPairs7_perm (fun i j=>col7Count p (r i).val (r j).val)
      (fun i j=>col7Count_symm p _ _) πAll
    have htot_eq:∑ q∈incPairs,(slots q).card =
        ∑ q∈incPairs,col7Count p (r q.1).val (r q.2).val :=
      sum_congr rfl fun q _=>hslot_card q.1 q.2
    rw [htot_eq,← hperm_sum,sum_incPairs7 (fun u v=>col7Count p (r (πAll u)).val (r (πAll v)).val)]
    have hterm (u v:Fin 7) :
        col7Count p (r (πAll u)).val (r (πAll v)).val =
        colE ((f (ordPerm u)+m - f (ordPerm v)) % m) :=
      (hcol_rot (ordPerm u) (ordPerm v)).symm
    simp only [hterm,L,pairSumE,addColE,ordPerm,perm7OfPair,fn7,Equiv.coe_fn_mk,hf0,hf6]
    omega
  have hchk_list:checkList7 p (L.map powT)=true:=by
    rw [hL_eq]
    exact checkGapLoop_sound p m Gval (m - Gval) maxW hm_pos powT colE
      (fun k hk=>hcolE_max ⟨k,hk⟩) 5 0 [m - Gval,0] (pairSumE m colE [m - Gval,0])
      rfl rfl (hcert Gval hG_lt he6_ge6 (by omega))
      [f 1,f 2,f 3,f 4,f 5] rfl hchain (by rw [← hL_eq,hpairSum_eq];exact hge42)
  obtain ⟨σ,hσ⟩:=checkList7_sound p (L.map powT) (by simp [L]) hchk_list
  let πAll:Equiv.Perm (Fin 7):=ordPerm.trans (πRot.trans πSort)
  refine ⟨σ.trans πAll,?_⟩
  intro i j hij
  apply hσ i j
  have hget_map (k:Fin 7) :
      ((L.map powT)[k.val]'(by simp [L]))=powT (f (ordPerm k)):=by
    rw [List.getElem_map,hL_get]
  rw [hget_map (σ i),hget_map (σ j)]
  have hpow_shift (k:Fin 7) :
      (powT base * powT (f k)) % p=(r (πSort (πRot k))).val:=by
    have:=hpow_mul ⟨base,hbase_lt⟩ ⟨f k,hf_lt k⟩
    have harg:(base+f k) % m=emb (rotIdx k):=by
      have hk:=he_lt (rotIdx k)
      dsimp only [f]
      rw [Nat.add_mod_mod]
      have h1:base+(emb (rotIdx k)+m - base)=emb (rotIdx k)+m:=by omega
      rw [h1,Nat.add_mod_right,Nat.mod_eq_of_lt hk]
    rw [harg] at this
    have hrk:powT (emb (rotIdx k))=(r (πSort (πRot k))).val:=by
      change powT (emb (rotIdx k))=(r (idxOf (rotIdx k))).val
      rw [← hlg_idxOf,hpow_lg]
    exact this.trans hrk
  have hu:=hpow_inv ⟨base,hbase_lt⟩
  rw [← mul_unit_mod_iff hu]
  rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mod_mul_mod (powT base * _),
    ← Nat.mod_mul_mod (powT base * _),hpow_shift (ordPerm (σ i)),hpow_shift (ordPerm (σ j))]
  change a (πAll (σ i))^(i.val+1)=a (πAll (σ j))^(j.val+1) at hij
  rw [← hrep (πAll (σ i)),← hrep (πAll (σ j)),← pow_mul,← pow_mul,pow_eq_pow_iff_modEq,hord] at hij
  exact hij
private theorem prim_tables_11 :
    (∀ x:Fin 11,0 < x.val → logTab11 x.val < 10∧powTab11 (logTab11 x.val)=x.val) ∧
    (∀ a b:Fin 10,(powTab11 a.val * powTab11 b.val) % 11=powTab11 ((a.val+b.val) % 10)) ∧
    (∀ b:Fin 10,(powTab11 b.val * powTab11 ((10 - b.val) % 10)) % 11=1) ∧
    (∀ k:Fin 10,colExpTab11 k.val=col7Count 11 1 (powTab11 k.val)) ∧
    (∀ k:Fin 10,colExpTab11 k.val ≤ 5):=by decide +kernel
private theorem prim_tables_13 :
    (∀ x:Fin 13,0 < x.val → logTab13 x.val < 12∧powTab13 (logTab13 x.val)=x.val) ∧
    (∀ a b:Fin 12,(powTab13 a.val * powTab13 b.val) % 13=powTab13 ((a.val+b.val) % 12)) ∧
    (∀ b:Fin 12,(powTab13 b.val * powTab13 ((12 - b.val) % 12)) % 13=1) ∧
    (∀ k:Fin 12,colExpTab13 k.val=col7Count 13 1 (powTab13 k.val)) ∧
    (∀ k:Fin 12,colExpTab13 k.val ≤ 4):=by decide +kernel
private theorem prim_tables_17 :
    (∀ x:Fin 17,0 < x.val → logTab17 x.val < 16∧powTab17 (logTab17 x.val)=x.val) ∧
    (∀ a b:Fin 16,(powTab17 a.val * powTab17 b.val) % 17=powTab17 ((a.val+b.val) % 16)) ∧
    (∀ b:Fin 16,(powTab17 b.val * powTab17 ((16 - b.val) % 16)) % 17=1) ∧
    (∀ k:Fin 16,colExpTab17 k.val=col7Count 17 1 (powTab17 k.val)) ∧
    (∀ k:Fin 16,colExpTab17 k.val ≤ 4):=by decide +kernel
private theorem prim_tables_19 :
    (∀ x:Fin 19,0 < x.val → logTab19 x.val < 18∧powTab19 (logTab19 x.val)=x.val) ∧
    (∀ a b:Fin 18,(powTab19 a.val * powTab19 b.val) % 19=powTab19 ((a.val+b.val) % 18)) ∧
    (∀ b:Fin 18,(powTab19 b.val * powTab19 ((18 - b.val) % 18)) % 19=1) ∧
    (∀ k:Fin 18,colExpTab19 k.val=col7Count 19 1 (powTab19 k.val)) ∧
    (∀ k:Fin 18,colExpTab19 k.val ≤ 3):=by decide +kernel
private theorem prim_tables_23 :
    (∀ x:Fin 23,0 < x.val → logTab23 x.val < 22∧powTab23 (logTab23 x.val)=x.val) ∧
    (∀ a b:Fin 22,(powTab23 a.val * powTab23 b.val) % 23=powTab23 ((a.val+b.val) % 22)) ∧
    (∀ b:Fin 22,(powTab23 b.val * powTab23 ((22 - b.val) % 22)) % 23=1) ∧
    (∀ k:Fin 22,colExpTab23 k.val=col7Count 23 1 (powTab23 k.val)) ∧
    (∀ k:Fin 22,colExpTab23 k.val ≤ 3):=by decide +kernel
private theorem prim_tables_29 :
    (∀ x:Fin 29,0 < x.val → logTab29 x.val < 28∧powTab29 (logTab29 x.val)=x.val) ∧
    (∀ a b:Fin 28,(powTab29 a.val * powTab29 b.val) % 29=powTab29 ((a.val+b.val) % 28)) ∧
    (∀ b:Fin 28,(powTab29 b.val * powTab29 ((28 - b.val) % 28)) % 29=1) ∧
    (∀ k:Fin 28,colExpTab29 k.val=col7Count 29 1 (powTab29 k.val)) ∧
    (∀ k:Fin 28,colExpTab29 k.val ≤ 3):=by decide +kernel
private theorem prim_cert_11:checkPrimeGapRange 11 10 5 powTab11 colExpTab11 2 3=true:=by
  decide +kernel
private theorem prim_cert_13:checkPrimeGapRange 13 12 4 powTab13 colExpTab13 2 5=true:=by
  decide +kernel
private theorem prim_cert_17:checkPrimeGapRange 17 16 4 powTab17 colExpTab17 3 8=true:=by
  decide +kernel
private theorem prim_cert_19:checkPrimeGapRange 19 18 3 powTab19 colExpTab19 3 10=true:=by
  decide +kernel
private theorem prim_cert_23:checkPrimeGapRange 23 22 3 powTab23 colExpTab23 4 13=true:=by
  decide +kernel
private theorem prim_cert_29a:checkPrimeGapRange 29 28 3 powTab29 colExpTab29 4 5=true:=by
  decide +kernel
private theorem prim_cert_29b:checkPrimeGapRange 29 28 3 powTab29 colExpTab29 9 3=true:=by
  decide +kernel
private theorem prim_cert_29c:checkPrimeGapRange 29 28 3 powTab29 colExpTab29 12 11=true:=by
  decide +kernel
private theorem gap_range_extract {p m maxW gLo gCount:ℕ} {powT colE:ℕ → ℕ}
    (hcert:checkPrimeGapRange p m maxW powT colE gLo gCount=true)
    {G:ℕ} (h1:gLo ≤ G) (h2:G < gLo+gCount) (h3:6 ≤ m - G) (h4:m - G ≤ 6 * G) :
    checkGapLoop p m G (m - G) maxW powT colE 5 0 [m - G,0] (pairSumE m colE [m - G,0])=true:=by
  have h:=checkRangeFrom_sound gLo gCount _ hcert G h1 h2
  dsimp only at h
  have hf:(decide (m - G < 6) || decide (6 * G < m - G))=false:=by
    simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not];omega
  rw [hf] at h
  exact h
private def cands31:List ℕ:=[2,16,3,5,6,7,9,11,17,18,19,21,23,25,26,27,4,8,12,13,14,20,22,24,10,15,28,29,30]
private def invTab31 (k:ℕ):ℕ:=(if k ≤ 15 then (if k ≤ 7 then (if k ≤ 3 then (if k ≤ 1 then (if k ≤ 0 then 0 else 1) else (if k ≤ 2 then 16 else 21)) else (if k ≤ 5 then (if k ≤ 4 then 8 else 25) else (if k ≤ 6 then 26 else 9))) else (if k ≤ 11 then (if k ≤ 9 then (if k ≤ 8 then 4 else 7) else (if k ≤ 10 then 28 else 17)) else (if k ≤ 13 then (if k ≤ 12 then 13 else 12) else (if k ≤ 14 then 20 else 29)))) else (if k ≤ 23 then (if k ≤ 19 then (if k ≤ 17 then (if k ≤ 16 then 2 else 11) else (if k ≤ 18 then 19 else 18)) else (if k ≤ 21 then (if k ≤ 20 then 14 else 3) else (if k ≤ 22 then 24 else 27))) else (if k ≤ 27 then (if k ≤ 25 then (if k ≤ 24 then 22 else 5) else (if k ≤ 26 then 6 else 23)) else (if k ≤ 29 then (if k ≤ 28 then 10 else 15) else 30))))
private def col1Tab31 (k:ℕ):ℕ:=(if k ≤ 15 then (if k ≤ 7 then (if k ≤ 3 then (if k ≤ 1 then (if k ≤ 0 then 0 else 0) else (if k ≤ 2 then 3 else 2)) else (if k ≤ 5 then (if k ≤ 4 then 1 else 2) else (if k ≤ 6 then 2 else 2))) else (if k ≤ 11 then (if k ≤ 9 then (if k ≤ 8 then 1 else 2) else (if k ≤ 10 then 0 else 2)) else (if k ≤ 13 then (if k ≤ 12 then 1 else 1) else (if k ≤ 14 then 1 else 0)))) else (if k ≤ 23 then (if k ≤ 19 then (if k ≤ 17 then (if k ≤ 16 then 3 else 2) else (if k ≤ 18 then 2 else 2)) else (if k ≤ 21 then (if k ≤ 20 then 1 else 2) else (if k ≤ 22 then 1 else 2))) else (if k ≤ 27 then (if k ≤ 25 then (if k ≤ 24 then 1 else 2) else (if k ≤ 26 then 2 else 2)) else (if k ≤ 29 then (if k ≤ 28 then 0 else 0) else 0))))
private def cands37:List ℕ:=[2,19,3,6,7,11,13,16,20,22,25,27,31,32,4,5,8,10,14,15,21,23,26,28,29,30,9,12,17,18,24,33,34,35,36]
private def invTab37 (k:ℕ):ℕ:=(if k ≤ 18 then (if k ≤ 9 then (if k ≤ 4 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 0 else 1) else 19) else (if k ≤ 3 then 25 else 28)) else (if k ≤ 7 then (if k ≤ 6 then (if k ≤ 5 then 15 else 31) else 16) else (if k ≤ 8 then 14 else 33))) else (if k ≤ 14 then (if k ≤ 12 then (if k ≤ 11 then (if k ≤ 10 then 26 else 27) else 34) else (if k ≤ 13 then 20 else 8)) else (if k ≤ 16 then (if k ≤ 15 then 5 else 7) else (if k ≤ 17 then 24 else 35)))) else (if k ≤ 27 then (if k ≤ 23 then (if k ≤ 21 then (if k ≤ 20 then (if k ≤ 19 then 2 else 13) else 30) else (if k ≤ 22 then 32 else 29)) else (if k ≤ 25 then (if k ≤ 24 then 17 else 3) else (if k ≤ 26 then 10 else 11))) else (if k ≤ 32 then (if k ≤ 30 then (if k ≤ 29 then (if k ≤ 28 then 4 else 23) else 21) else (if k ≤ 31 then 6 else 22)) else (if k ≤ 34 then (if k ≤ 33 then 9 else 12) else (if k ≤ 35 then 18 else 36)))))
private def col1Tab37 (k:ℕ):ℕ:=(if k ≤ 18 then (if k ≤ 9 then (if k ≤ 4 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 0 else 0) else 3) else (if k ≤ 3 then 2 else 1)) else (if k ≤ 7 then (if k ≤ 6 then (if k ≤ 5 then 1 else 2) else 2) else (if k ≤ 8 then 1 else 0))) else (if k ≤ 14 then (if k ≤ 12 then (if k ≤ 11 then (if k ≤ 10 then 1 else 2) else 0) else (if k ≤ 13 then 2 else 1)) else (if k ≤ 16 then (if k ≤ 15 then 1 else 2) else (if k ≤ 17 then 0 else 0)))) else (if k ≤ 27 then (if k ≤ 23 then (if k ≤ 21 then (if k ≤ 20 then (if k ≤ 19 then 3 else 2) else 1) else (if k ≤ 22 then 2 else 1)) else (if k ≤ 25 then (if k ≤ 24 then 0 else 2) else (if k ≤ 26 then 1 else 2))) else (if k ≤ 32 then (if k ≤ 30 then (if k ≤ 29 then (if k ≤ 28 then 1 else 1) else 1) else (if k ≤ 31 then 2 else 2)) else (if k ≤ 34 then (if k ≤ 33 then 0 else 0) else (if k ≤ 35 then 0 else 0)))))
private def cands41:List ℕ:=[2,21,3,6,7,12,14,22,24,28,4,5,8,9,11,15,16,17,18,23,25,26,29,30,31,32,33,34,35,36,10,13,19,20,27,37,38,39,40]
private def invTab41 (k:ℕ):ℕ:=(if k ≤ 20 then (if k ≤ 10 then (if k ≤ 5 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 0 else 1) else 21) else (if k ≤ 4 then (if k ≤ 3 then 14 else 31) else 33)) else (if k ≤ 8 then (if k ≤ 7 then (if k ≤ 6 then 7 else 6) else 36) else (if k ≤ 9 then 32 else 37))) else (if k ≤ 15 then (if k ≤ 13 then (if k ≤ 12 then (if k ≤ 11 then 15 else 24) else 19) else (if k ≤ 14 then 3 else 11)) else (if k ≤ 18 then (if k ≤ 17 then (if k ≤ 16 then 18 else 29) else 16) else (if k ≤ 19 then 13 else 39)))) else (if k ≤ 30 then (if k ≤ 25 then (if k ≤ 23 then (if k ≤ 22 then (if k ≤ 21 then 2 else 28) else 25) else (if k ≤ 24 then 12 else 23)) else (if k ≤ 28 then (if k ≤ 27 then (if k ≤ 26 then 30 else 38) else 22) else (if k ≤ 29 then 17 else 26))) else (if k ≤ 35 then (if k ≤ 33 then (if k ≤ 32 then (if k ≤ 31 then 4 else 9) else 5) else (if k ≤ 34 then 35 else 34)) else (if k ≤ 38 then (if k ≤ 37 then (if k ≤ 36 then 8 else 10) else 27) else (if k ≤ 39 then 20 else 40)))))
private def col1Tab41 (k:ℕ):ℕ:=(if k ≤ 20 then (if k ≤ 10 then (if k ≤ 5 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 0 else 0) else 3) else (if k ≤ 4 then (if k ≤ 3 then 2 else 1) else 1)) else (if k ≤ 8 then (if k ≤ 7 then (if k ≤ 6 then 2 else 2) else 1) else (if k ≤ 9 then 1 else 0))) else (if k ≤ 15 then (if k ≤ 13 then (if k ≤ 12 then (if k ≤ 11 then 1 else 2) else 0) else (if k ≤ 14 then 2 else 1)) else (if k ≤ 18 then (if k ≤ 17 then (if k ≤ 16 then 1 else 1) else 1) else (if k ≤ 19 then 0 else 0)))) else (if k ≤ 30 then (if k ≤ 25 then (if k ≤ 23 then (if k ≤ 22 then (if k ≤ 21 then 3 else 2) else 1) else (if k ≤ 24 then 2 else 1)) else (if k ≤ 28 then (if k ≤ 27 then (if k ≤ 26 then 1 else 0) else 2) else (if k ≤ 29 then 1 else 1))) else (if k ≤ 35 then (if k ≤ 33 then (if k ≤ 32 then (if k ≤ 31 then 1 else 1) else 1) else (if k ≤ 34 then 1 else 1)) else (if k ≤ 38 then (if k ≤ 37 then (if k ≤ 36 then 1 else 0) else 0) else (if k ≤ 39 then 0 else 0)))))
private def cands43:List ℕ:=[2,22,3,7,15,23,25,29,31,37,4,5,6,8,9,10,11,12,13,16,18,19,24,26,27,30,33,34,35,36,14,17,20,21,28,32,38,39,40,41,42]
private def invTab43 (k:ℕ):ℕ:=(if k ≤ 21 then (if k ≤ 10 then (if k ≤ 5 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 0 else 1) else 22) else (if k ≤ 4 then (if k ≤ 3 then 29 else 11) else 26)) else (if k ≤ 8 then (if k ≤ 7 then (if k ≤ 6 then 36 else 37) else 27) else (if k ≤ 9 then 24 else 13))) else (if k ≤ 16 then (if k ≤ 13 then (if k ≤ 12 then (if k ≤ 11 then 4 else 18) else 10) else (if k ≤ 15 then (if k ≤ 14 then 40 else 23) else 35)) else (if k ≤ 19 then (if k ≤ 18 then (if k ≤ 17 then 38 else 12) else 34) else (if k ≤ 20 then 28 else 41)))) else (if k ≤ 32 then (if k ≤ 27 then (if k ≤ 24 then (if k ≤ 23 then (if k ≤ 22 then 2 else 15) else 9) else (if k ≤ 26 then (if k ≤ 25 then 31 else 5) else 8)) else (if k ≤ 30 then (if k ≤ 29 then (if k ≤ 28 then 20 else 3) else 33) else (if k ≤ 31 then 25 else 39))) else (if k ≤ 37 then (if k ≤ 35 then (if k ≤ 34 then (if k ≤ 33 then 30 else 19) else 16) else (if k ≤ 36 then 6 else 7)) else (if k ≤ 40 then (if k ≤ 39 then (if k ≤ 38 then 17 else 32) else 14) else (if k ≤ 41 then 21 else 42)))))
private def col1Tab43 (k:ℕ):ℕ:=(if k ≤ 21 then (if k ≤ 10 then (if k ≤ 5 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 0 else 0) else 3) else (if k ≤ 4 then (if k ≤ 3 then 2 else 1) else 1)) else (if k ≤ 8 then (if k ≤ 7 then (if k ≤ 6 then 1 else 2) else 1) else (if k ≤ 9 then 1 else 1))) else (if k ≤ 16 then (if k ≤ 13 then (if k ≤ 12 then (if k ≤ 11 then 1 else 1) else 1) else (if k ≤ 15 then (if k ≤ 14 then 0 else 2) else 1)) else (if k ≤ 19 then (if k ≤ 18 then (if k ≤ 17 then 0 else 1) else 1) else (if k ≤ 20 then 0 else 0)))) else (if k ≤ 32 then (if k ≤ 27 then (if k ≤ 24 then (if k ≤ 23 then (if k ≤ 22 then 3 else 2) else 1) else (if k ≤ 26 then (if k ≤ 25 then 2 else 1) else 1)) else (if k ≤ 30 then (if k ≤ 29 then (if k ≤ 28 then 0 else 2) else 1) else (if k ≤ 31 then 2 else 0))) else (if k ≤ 37 then (if k ≤ 35 then (if k ≤ 34 then (if k ≤ 33 then 1 else 1) else 1) else (if k ≤ 36 then 1 else 2)) else (if k ≤ 40 then (if k ≤ 39 then (if k ≤ 38 then 0 else 0) else 0) else (if k ≤ 41 then 0 else 0)))))
private def cands47:List ℕ:=[2,24,3,7,16,25,27,32,4,5,6,8,9,10,12,13,14,17,18,19,20,21,26,29,33,34,36,37,38,39,40,41,11,15,22,23,28,30,31,35,42,43,44,45,46]
private def invTab47 (k:ℕ):ℕ:=(if k ≤ 23 then (if k ≤ 11 then (if k ≤ 5 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 0 else 1) else 24) else (if k ≤ 4 then (if k ≤ 3 then 16 else 12) else 19)) else (if k ≤ 8 then (if k ≤ 7 then (if k ≤ 6 then 8 else 27) else 6) else (if k ≤ 10 then (if k ≤ 9 then 21 else 33) else 30))) else (if k ≤ 17 then (if k ≤ 14 then (if k ≤ 13 then (if k ≤ 12 then 4 else 29) else 37) else (if k ≤ 16 then (if k ≤ 15 then 22 else 3) else 36)) else (if k ≤ 20 then (if k ≤ 19 then (if k ≤ 18 then 34 else 5) else 40) else (if k ≤ 22 then (if k ≤ 21 then 9 else 15) else 45)))) else (if k ≤ 35 then (if k ≤ 29 then (if k ≤ 26 then (if k ≤ 25 then (if k ≤ 24 then 2 else 32) else 38) else (if k ≤ 28 then (if k ≤ 27 then 7 else 42) else 13)) else (if k ≤ 32 then (if k ≤ 31 then (if k ≤ 30 then 11 else 44) else 25) else (if k ≤ 34 then (if k ≤ 33 then 10 else 18) else 43))) else (if k ≤ 41 then (if k ≤ 38 then (if k ≤ 37 then (if k ≤ 36 then 17 else 14) else 26) else (if k ≤ 40 then (if k ≤ 39 then 41 else 20) else 39)) else (if k ≤ 44 then (if k ≤ 43 then (if k ≤ 42 then 28 else 35) else 31) else (if k ≤ 45 then 23 else 46)))))
private def col1Tab47 (k:ℕ):ℕ:=(if k ≤ 23 then (if k ≤ 11 then (if k ≤ 5 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 0 else 0) else 3) else (if k ≤ 4 then (if k ≤ 3 then 2 else 1) else 1)) else (if k ≤ 8 then (if k ≤ 7 then (if k ≤ 6 then 1 else 2) else 1) else (if k ≤ 10 then (if k ≤ 9 then 1 else 1) else 0))) else (if k ≤ 17 then (if k ≤ 14 then (if k ≤ 13 then (if k ≤ 12 then 1 else 1) else 1) else (if k ≤ 16 then (if k ≤ 15 then 0 else 2) else 1)) else (if k ≤ 20 then (if k ≤ 19 then (if k ≤ 18 then 1 else 1) else 1) else (if k ≤ 22 then (if k ≤ 21 then 1 else 0) else 0)))) else (if k ≤ 35 then (if k ≤ 29 then (if k ≤ 26 then (if k ≤ 25 then (if k ≤ 24 then 3 else 2) else 1) else (if k ≤ 28 then (if k ≤ 27 then 2 else 0) else 1)) else (if k ≤ 32 then (if k ≤ 31 then (if k ≤ 30 then 0 else 0) else 2) else (if k ≤ 34 then (if k ≤ 33 then 1 else 1) else 0))) else (if k ≤ 41 then (if k ≤ 38 then (if k ≤ 37 then (if k ≤ 36 then 1 else 1) else 1) else (if k ≤ 40 then (if k ≤ 39 then 1 else 1) else 1)) else (if k ≤ 44 then (if k ≤ 43 then (if k ≤ 42 then 0 else 0) else 0) else (if k ≤ 45 then 0 else 0)))))
private def colD (d:ℕ) (invT col1T:ℕ → ℕ) (a b:ℕ):ℕ :=
  col1T ((b * invT a) % d)
private def addColAndW3 (d:ℕ) (invT col1T:ℕ → ℕ) (x:ℕ):List ℕ → ℕ × ℕ
  | []=>(0,0)
  | y :: ys =>
      let w:=colD d invT col1T y x
      let r:=addColAndW3 d invT col1T x ys
      (w+r.1,(if w == 3 then 1 else 0)+r.2)
private def pairSumD (d:ℕ) (invT col1T:ℕ → ℕ):List ℕ → ℕ
  | []=>0
  | x :: xs=>(addColAndW3 d invT col1T x xs).1+pairSumD d invT col1T xs
private def w3SumD (d:ℕ) (invT col1T:ℕ → ℕ):List ℕ → ℕ
  | []=>0
  | x :: xs=>(addColAndW3 d invT col1T x xs).2+w3SumD d invT col1T xs
private def sumCol1 (col1T:ℕ → ℕ):List ℕ → ℕ
  | []=>0
  | x :: xs=>col1T x+sumCol1 col1T xs
private theorem addColAndW3_bounds (d:ℕ) (hd:0 < d) (invT col1T:ℕ → ℕ)
    (hle3:∀ k < d,col1T k ≤ 3) (x:ℕ) (ys:List ℕ) :
    (addColAndW3 d invT col1T x ys).1 ≤
      2 * ys.length+(addColAndW3 d invT col1T x ys).2 ∧
    (addColAndW3 d invT col1T x ys).2 ≤ ys.length:=by
  induction ys with
  | nil=>simp [addColAndW3]
  | cons y ys ih =>
    simp only [addColAndW3,List.length_cons]
    have hw:colD d invT col1T y x ≤ 3:=hle3 _ (Nat.mod_lt _ hd)
    by_cases h3:colD d invT col1T y x=3
    · simp only [h3,beq_self_eq_true,↓reduceIte];omega
    · have hb:(colD d invT col1T y x == 3)=false:=beq_false_of_ne h3
      simp only [hb,Bool.false_eq_true,↓reduceIte];omega
private theorem pairSumD_append_bounds (d:ℕ) (hd:0 < d) (invT col1T:ℕ → ℕ)
    (hle3:∀ k < d,col1T k ≤ 3) (L₁ L₂:List ℕ) :
    w3SumD d invT col1T L₂ ≤ w3SumD d invT col1T (L₁ ++ L₂) ∧
    w3SumD d invT col1T (L₁ ++ L₂) - w3SumD d invT col1T L₂ ≤
      L₁.length * L₂.length+L₁.length * (L₁.length - 1) / 2 ∧
    pairSumD d invT col1T (L₁ ++ L₂) ≤
      pairSumD d invT col1T L₂ +
      2 * (L₁.length * L₂.length+L₁.length * (L₁.length - 1) / 2) +
      (w3SumD d invT col1T (L₁ ++ L₂) - w3SumD d invT col1T L₂):=by
  induction L₁ with
  | nil=>simp
  | cons x xs ih =>
    simp only [List.cons_append,pairSumD,w3SumD,List.length_cons,Nat.add_sub_cancel]
    obtain ⟨hadd1,hadd2⟩:=addColAndW3_bounds d hd invT col1T hle3 x (xs ++ L₂)
    rw [List.length_append] at hadd1 hadd2
    have htri:=tri_step_nat xs.length
    have hmul:(xs.length+1) * L₂.length=xs.length * L₂.length+L₂.length:=by ring
    omega
private theorem sumCol1_le_of_le (col1T:ℕ → ℕ) (c0:ℕ) (L:List ℕ)
    (hle:∀ x∈L,col1T x ≤ c0):sumCol1 col1T L ≤ L.length * c0:=by
  induction L with
  | nil=>simp [sumCol1]
  | cons x xs ih =>
    simp only [sumCol1,List.length_cons,Nat.add_mul,one_mul]
    have hx:=hle x (List.mem_cons_self ..)
    have hxs:=ih (fun y hy=>hle y (List.mem_cons_of_mem _ hy))
    omega
private theorem sumCol1_append (col1T:ℕ → ℕ) (L₁ L₂:List ℕ) :
    sumCol1 col1T (L₁ ++ L₂)=sumCol1 col1T L₁+sumCol1 col1T L₂:=by
  induction L₁ with
  | nil=>simp [sumCol1]
  | cons x xs ih=>simp [sumCol1,ih,Nat.add_assoc]
private theorem sumCol1_reverse (col1T:ℕ → ℕ) (L:List ℕ) :
    sumCol1 col1T L.reverse=sumCol1 col1T L:=by
  induction L with
  | nil=>simp [sumCol1]
  | cons x xs ih=>simp [List.reverse_cons,sumCol1_append,sumCol1,ih,Nat.add_comm]
private def checkDeg13DFS (d:ℕ) (invT col1T:ℕ → ℕ) :
    ℕ → List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,chosen,tot,d1,_ =>
      if d1 < 13 || tot < 42 then true else checkList7 d chosen
  | _+1,[],_,_,_,_=>true
  | rem+1,x :: rest,chosen,tot,d1,w3 =>
      let c0:=col1T x
      if d1+(rem+1) * c0 < 13 then true
      else
        let remP:=(rem+1) * (7 - (rem+1))+(rem+1) * rem / 2
        if tot+2 * remP+min (7 - w3) remP < 42 then true
        else
          let r:=addColAndW3 d invT col1T x chosen
          let takeOk :=
            if w3+r.2 ≤ 7 then
              checkDeg13DFS d invT col1T rem rest (x :: chosen) (tot+r.1) (d1+c0) (w3+r.2)
            else true
          takeOk && checkDeg13DFS d invT col1T (rem+1) rest chosen tot d1 w3
private theorem checkDeg13DFS_sound (d:ℕ) (hd:0 < d) (invT col1T:ℕ → ℕ)
    (hle3:∀ k < d,col1T k ≤ 3) (cs:List ℕ) :
    cs.Pairwise (fun a b=>col1T b ≤ col1T a) →
    ∀ (rem:ℕ) (chosen:List ℕ) (tot d1 w3:ℕ),
      chosen.length+rem=7 →
      tot=pairSumD d invT col1T chosen →
      d1=sumCol1 col1T chosen →
      w3=w3SumD d invT col1T chosen →
      checkDeg13DFS d invT col1T rem cs chosen tot d1 w3=true →
      ∀ (S:List ℕ),
        S.Sublist cs →
        S.length=rem →
        13 ≤ sumCol1 col1T (S.reverse ++ chosen) →
        42 ≤ pairSumD d invT col1T (S.reverse ++ chosen) →
        w3SumD d invT col1T (S.reverse ++ chosen) ≤ 7 →
        checkList7 d (S.reverse ++ chosen)=true:=by
  induction cs with
  | nil =>
    intro _ rem chosen tot d1 w3 _ htot hd1 _ hchk S hsub hSlen h13 h42 _
    have hSnil:S=[]:=List.sublist_nil.mp hsub
    subst hSnil
    have hrem0:rem=0:=by simpa using hSlen.symm
    subst hrem0
    simp only [List.reverse_nil,List.nil_append] at h13 h42 ⊢
    unfold checkDeg13DFS at hchk
    rw [htot,hd1] at hchk
    have hf:(decide (sumCol1 col1T chosen < 13) || decide (pairSumD d invT col1T chosen < 42))=false:=by
      simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not];omega
    rw [hf] at hchk
    exact hchk
  | cons x rest ih =>
    intro hpw rem chosen tot d1 w3 hlen htot hd1 hw3 hchk S hsub hSlen h13 h42 hw3_7
    cases rem with
    | zero =>
      have hSnil:S=[]:=List.eq_nil_of_length_eq_zero hSlen
      subst hSnil
      simp only [List.reverse_nil,List.nil_append] at h13 h42 ⊢
      unfold checkDeg13DFS at hchk
      rw [htot,hd1] at hchk
      have hf:(decide (sumCol1 col1T chosen < 13) || decide (pairSumD d invT col1T chosen < 42))=false:=by
        simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not];omega
      rw [hf] at hchk
      exact hchk
    | succ rem =>
      obtain ⟨hx_ge,hpw_rest⟩:=List.pairwise_cons.mp hpw
      unfold checkDeg13DFS at hchk
      dsimp only at hchk
      by_cases hpr1:d1+(rem+1) * col1T x < 13
      · exfalso
        have hle_c0:∀ y∈S,col1T y ≤ col1T x:=fun y hy=>by
          rcases List.mem_cons.mp (hsub.subset hy) with rfl | hmem
          · exact le_rfl
          · exact hx_ge y hmem
        have hsc:=sumCol1_le_of_le col1T (col1T x) S hle_c0
        rw [hSlen] at hsc
        rw [sumCol1_append,sumCol1_reverse] at h13
        omega
      rw [if_neg hpr1] at hchk
      by_cases hpr2:tot+2 * ((rem+1) * (7 - (rem+1))+(rem+1) * rem / 2) +
          min (7 - w3) ((rem+1) * (7 - (rem+1))+(rem+1) * rem / 2) < 42
      · exfalso
        obtain ⟨hb1,hb2,hb3⟩:=pairSumD_append_bounds d hd invT col1T hle3 S.reverse chosen
        have hcl:chosen.length=7 - (rem+1):=by omega
        rw [List.length_reverse,hSlen,hcl] at hb2 hb3
        simp only [Nat.add_sub_cancel] at hb2 hb3
        have hmin:w3SumD d invT col1T (S.reverse ++ chosen) - w3SumD d invT col1T chosen ≤
            min (7 - w3) ((rem+1) * (7 - (rem+1))+(rem+1) * rem / 2) :=
          le_min (by omega) hb2
        omega
      rw [if_neg hpr2] at hchk
      simp only [Bool.and_eq_true] at hchk
      cases hsub with
      | cons _ hsub_rest =>
        exact ih hpw_rest (rem+1) chosen tot d1 w3 hlen htot hd1 hw3 hchk.2 S hsub_rest
          hSlen h13 h42 hw3_7
      | cons_cons _ hsub_rest =>
        rename_i S'
        simp only [List.length_cons,Nat.add_right_cancel_iff] at hSlen
        have hrev:(x :: S').reverse ++ chosen=S'.reverse ++ (x :: chosen):=by
          simp [List.reverse_cons,List.append_assoc]
        rw [hrev] at h13 h42 hw3_7 ⊢
        have hw3_cur:w3+(addColAndW3 d invT col1T x chosen).2 =
            w3SumD d invT col1T (x :: chosen):=by
          simp only [w3SumD,hw3];omega
        have hw3_le:w3+(addColAndW3 d invT col1T x chosen).2 ≤ 7:=by
          rw [hw3_cur]
          exact (pairSumD_append_bounds d hd invT col1T hle3 S'.reverse (x :: chosen)).1.trans hw3_7
        have htake:=hchk.1
        rw [if_pos hw3_le] at htake
        have hlen':(x :: chosen).length+rem=7:=by simp only [List.length_cons];omega
        have htot':tot+(addColAndW3 d invT col1T x chosen).1 =
            pairSumD d invT col1T (x :: chosen):=by
          simp only [pairSumD,htot];omega
        have hd1':d1+col1T x=sumCol1 col1T (x :: chosen):=by
          simp only [sumCol1,hd1];omega
        exact ih hpw_rest rem (x :: chosen) (tot+(addColAndW3 d invT col1T x chosen).1)
          (d1+col1T x) (w3+(addColAndW3 d invT col1T x chosen).2)
          hlen' htot' hd1' hw3_cur htake S' hsub_rest hSlen h13 h42 hw3_7
private def degIn (d:ℕ) (invT col1T:ℕ → ℕ) (v:ℕ):List ℕ → ℕ
  | []=>0
  | u :: us=>colD d invT col1T u v+degIn d invT col1T v us
private theorem degIn_append (d:ℕ) (invT col1T:ℕ → ℕ) (v:ℕ) (L₁ L₂:List ℕ) :
    degIn d invT col1T v (L₁ ++ L₂)=degIn d invT col1T v L₁+degIn d invT col1T v L₂:=by
  induction L₁ with
  | nil=>simp [degIn]
  | cons u us ih=>simp [degIn,ih,Nat.add_assoc]
private theorem degIn_reverse (d:ℕ) (invT col1T:ℕ → ℕ) (v:ℕ) (L:List ℕ) :
    degIn d invT col1T v L.reverse=degIn d invT col1T v L:=by
  induction L with
  | nil=>simp [degIn]
  | cons u us ih=>simp [List.reverse_cons,degIn_append,degIn,ih,Nat.add_comm]
private def stepDegs (d:ℕ) (invT col1T:ℕ → ℕ) (x maxMore:ℕ) :
    List (ℕ × ℕ) → Option (List (ℕ × ℕ) × ℕ × ℕ)
  | []=>some ([],0,0)
  | (y,dy) :: ys =>
      let w:=colD d invT col1T y x
      let ny:=dy+w
      if ny > 12 || ny+maxMore < 12 then none
      else
        match stepDegs d invT col1T x maxMore ys with
        | none=>none
        | some (nds,dx,add3)=>some ((y,ny) :: nds,w+dx,(if w == 3 then 1 else 0)+add3)
private theorem stepDegs_local (d:ℕ) (invT col1T:ℕ → ℕ) (x maxMore:ℕ)
    (ls:List (ℕ × ℕ))
    (hbound:∀ p∈ls,
      p.2+colD d invT col1T p.1 x ≤ 12∧12 ≤ p.2+colD d invT col1T p.1 x+maxMore) :
    ∃ nds,
      stepDegs d invT col1T x maxMore ls =
        some (nds,degIn d invT col1T x (ls.map Prod.fst),
              (addColAndW3 d invT col1T x (ls.map Prod.fst)).2) ∧
      nds.map Prod.fst=ls.map Prod.fst ∧
      ∀ p∈nds,∃ dy,(p.1,dy)∈ls∧p.2=dy+colD d invT col1T p.1 x:=by
  induction ls with
  | nil=>exact ⟨[],rfl,rfl,fun _ h=>by simp at h⟩
  | cons q qs ih =>
    rcases q with ⟨y,dy⟩
    obtain ⟨hb1,hb2⟩:=hbound (y,dy) (List.mem_cons_self ..)
    dsimp only at hb1 hb2
    obtain ⟨nds,hs,hm,hmem⟩:=ih (fun p hp=>hbound p (List.mem_cons_of_mem _ hp))
    refine ⟨(y,dy+colD d invT col1T y x) :: nds,?_,?_,?_⟩
    · simp only [stepDegs,List.map_cons,degIn,addColAndW3]
      have hf:(decide (dy+colD d invT col1T y x > 12) ||
          decide (dy+colD d invT col1T y x+maxMore < 12))=false:=by
        simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not];omega
      simp only [hf,Bool.false_eq_true,↓reduceIte,hs]
    · simp [hm]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨dy,List.mem_cons_self ..,rfl⟩
      · obtain ⟨dy',hmp,heqp⟩:=hmem p hp'
        exact ⟨dy',List.mem_cons_of_mem _ hmp,heqp⟩
private def checkReg12DFS (d:ℕ) (invT col1T:ℕ → ℕ) :
    ℕ → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → Bool
  | 0,_,chosenDegs,_,_ =>
      if chosenDegs.all (fun p=>p.2 == 12) then checkList7 d (chosenDegs.map Prod.fst) else true
  | _+1,[],_,_,_=>true
  | rem+1,x :: rest,chosenDegs,d1,w3 =>
      let c0:=col1T x
      if d1+(rem+1) * c0 < 12 then true
      else
        let maxMore:=2 * rem+min 2 rem
        let takeOk :=
          match stepDegs d invT col1T x maxMore chosenDegs with
          | none=>true
          | some (nds,dx,add3) =>
              if dx ≤ 12 && 12 ≤ dx+maxMore && w3+add3 ≤ 7 then
                checkReg12DFS d invT col1T rem rest ((x,dx) :: nds) (d1+c0) (w3+add3)
              else true
        takeOk && checkReg12DFS d invT col1T (rem+1) rest chosenDegs d1 w3
private theorem checkReg12DFS_sound (d:ℕ) (invT col1T:ℕ → ℕ)
    (hdiag:∀ v,0 < v → v < d → colD d invT col1T v v=0)
    (hsymm:∀ a b,0 < a → a < d → 0 < b → b < d → colD d invT col1T a b=colD d invT col1T b a)
    (hdeg_ub:∀ v (R:List ℕ),0 < v → v < d → R.Nodup → (∀ u∈R,0 < u∧u < d) →
      degIn d invT col1T v R ≤ 2 * R.length+min 2 R.length)
    (cs:List ℕ) :
    cs.Pairwise (fun a b=>col1T b ≤ col1T a) →
    (∀ u∈cs,0 < u∧u < d) →
    ∀ (rem:ℕ) (chosenDegs:List (ℕ × ℕ)) (d1 w3:ℕ),
      (∀ u∈chosenDegs.map Prod.fst,0 < u∧u < d) →
      (∀ p∈chosenDegs,p.2=degIn d invT col1T p.1 (chosenDegs.map Prod.fst)) →
      d1=sumCol1 col1T (chosenDegs.map Prod.fst) →
      w3=w3SumD d invT col1T (chosenDegs.map Prod.fst) →
      checkReg12DFS d invT col1T rem cs chosenDegs d1 w3=true →
      ∀ (S:List ℕ),
        S.Sublist cs →
        S.Nodup →
        S.length=rem →
        12 ≤ sumCol1 col1T (S.reverse ++ chosenDegs.map Prod.fst) →
        (∀ v∈S.reverse ++ chosenDegs.map Prod.fst,
          degIn d invT col1T v (S.reverse ++ chosenDegs.map Prod.fst)=12) →
        w3SumD d invT col1T (S.reverse ++ chosenDegs.map Prod.fst) ≤ 7 →
        checkList7 d (S.reverse ++ chosenDegs.map Prod.fst)=true:=by
  induction cs with
  | nil =>
    intro _ _ rem chosenDegs d1 _ _ hdegs _ _ hchk S hsub _ hSlen _ hall12 _
    have hSnil:S=[]:=List.sublist_nil.mp hsub
    subst hSnil
    have hrem0:rem=0:=by simpa using hSlen.symm
    subst hrem0
    simp only [List.reverse_nil,List.nil_append] at hall12 ⊢
    unfold checkReg12DFS at hchk
    have hall_true:chosenDegs.all (fun p=>p.2 == 12)=true:=by
      rw [List.all_eq_true]
      intro p hp
      rw [beq_iff_eq,hdegs p hp]
      exact hall12 p.1 (List.mem_map_of_mem hp)
    rw [hall_true] at hchk
    exact hchk
  | cons x rest ih =>
    intro hpw hcs_pos rem chosenDegs d1 w3 hch_pos hdegs hd1 hw3 hchk S hsub hSnd hSlen h12 hall12 hw3_7
    cases rem with
    | zero =>
      have hSnil:S=[]:=List.eq_nil_of_length_eq_zero hSlen
      subst hSnil
      simp only [List.reverse_nil,List.nil_append] at hall12 ⊢
      unfold checkReg12DFS at hchk
      have hall_true:chosenDegs.all (fun p=>p.2 == 12)=true:=by
        rw [List.all_eq_true]
        intro p hp
        rw [beq_iff_eq,hdegs p hp]
        exact hall12 p.1 (List.mem_map_of_mem hp)
      rw [hall_true] at hchk
      exact hchk
    | succ rem =>
      obtain ⟨hx_ge,hpw_rest⟩:=List.pairwise_cons.mp hpw
      have hx_pos:=hcs_pos x (List.mem_cons_self ..)
      have hrest_pos:∀ u∈rest,0 < u∧u < d:=fun u hu=>hcs_pos u (List.mem_cons_of_mem _ hu)
      unfold checkReg12DFS at hchk
      dsimp only at hchk
      split_ifs at hchk with hpr1
      · exfalso
        have hle_c0:∀ y∈S,col1T y ≤ col1T x:=fun y hy=>by
          rcases List.mem_cons.mp (hsub.subset hy) with rfl | hmem
          · exact le_rfl
          · exact hx_ge y hmem
        have hsc:=sumCol1_le_of_le col1T (col1T x) S hle_c0
        rw [hSlen] at hsc
        rw [sumCol1_append,sumCol1_reverse] at h12
        omega
      · simp only [Bool.and_eq_true] at hchk
        cases hsub with
        | cons _ hsub_rest =>
          exact ih hpw_rest hrest_pos (rem+1) chosenDegs d1 w3 hch_pos hdegs hd1 hw3 hchk.2
            S hsub_rest hSnd hSlen h12 hall12 hw3_7
        | cons_cons _ hsub_rest =>
          rename_i S'
          obtain ⟨_,hS'nd⟩:=List.nodup_cons.mp hSnd
          simp only [List.length_cons,Nat.add_right_cancel_iff] at hSlen
          have hrev:(x :: S').reverse ++ chosenDegs.map Prod.fst =
              S'.reverse ++ (x :: chosenDegs.map Prod.fst):=by
            simp [List.reverse_cons,List.append_assoc]
          rw [hrev] at h12 hall12 hw3_7 ⊢
          have hS'_pos:∀ u∈S',0 < u∧u < d:=fun u hu=>hrest_pos u (hsub_rest.subset hu)
          have hbound_p:∀ p∈chosenDegs,
              p.2+colD d invT col1T p.1 x ≤ 12 ∧
              12 ≤ p.2+colD d invT col1T p.1 x+(2 * rem+min 2 rem):=by
            intro p hp
            have hp_pos:=hch_pos p.1 (List.mem_map_of_mem hp)
            have h12p:=hall12 p.1 (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hp)))
            rw [degIn_append,degIn_reverse,degIn,← hdegs p hp,
              hsymm x p.1 hx_pos.1 hx_pos.2 hp_pos.1 hp_pos.2] at h12p
            have hub:=hdeg_ub p.1 S' hp_pos.1 hp_pos.2 hS'nd hS'_pos
            rw [hSlen] at hub
            omega
          obtain ⟨nds,hstep,hmap,hnds_mem⟩ :=
            stepDegs_local d invT col1T x (2 * rem+min 2 rem) chosenDegs hbound_p
          have hnds_degs:∀ p∈nds,p.2=degIn d invT col1T p.1 (x :: chosenDegs.map Prod.fst):=by
            intro p hp
            obtain ⟨dy',hmp,heqp⟩:=hnds_mem p hp
            have hp_pos:=hch_pos p.1 (List.mem_map.mpr ⟨(p.1,dy'),hmp,rfl⟩)
            have hdp:=hdegs (p.1,dy') hmp
            dsimp only at hdp
            simp only [degIn,heqp,hdp,hsymm x p.1 hx_pos.1 hx_pos.2 hp_pos.1 hp_pos.2];omega
          let dx:=degIn d invT col1T x (chosenDegs.map Prod.fst)
          let add3:=(addColAndW3 d invT col1T x (chosenDegs.map Prod.fst)).2
          have h12x:=hall12 x (List.mem_append_right _ (List.mem_cons_self ..))
          rw [degIn_append,degIn_reverse,degIn,hdiag x hx_pos.1 hx_pos.2,zero_add] at h12x
          have hubx:=hdeg_ub x S' hx_pos.1 hx_pos.2 hS'nd hS'_pos
          rw [hSlen] at hubx
          have hw3_cur:w3+add3=w3SumD d invT col1T (x :: chosenDegs.map Prod.fst):=by
            simp only [w3SumD,hw3,add3];omega
          have hw3_le:w3+add3 ≤ 7:=by
            rw [hw3_cur]
            have hle_w3:∀ L₁ L₂:List ℕ,w3SumD d invT col1T L₂ ≤ w3SumD d invT col1T (L₁ ++ L₂):=by
              intro L₁ L₂;induction L₁ with
              | nil=>simp
              | cons a as iha=>simp only [List.cons_append,w3SumD];omega
            exact (hle_w3 S'.reverse _).trans hw3_7
          have htake:=hchk.1
          rw [hstep] at htake
          dsimp only at htake
          have hcond:(decide (dx ≤ 12)=true ∧
              decide (12 ≤ dx+(2 * rem+min 2 rem))=true) ∧
              decide (w3+add3 ≤ 7)=true :=
            ⟨⟨decide_eq_true (by omega),decide_eq_true (by omega)⟩,decide_eq_true (by omega)⟩
          rw [if_pos hcond] at htake
          have hmap_cons:((x,dx) :: nds).map Prod.fst=x :: chosenDegs.map Prod.fst:=by
            simp [hmap]
          have hpos_cons:∀ u∈((x,dx) :: nds).map Prod.fst,0 < u∧u < d:=by
            rw [hmap_cons];intro u hu
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact hx_pos
            · exact hch_pos u hu'
          have hdegs_cons:∀ p∈(x,dx) :: nds,
              p.2=degIn d invT col1T p.1 (((x,dx) :: nds).map Prod.fst):=by
            rw [hmap_cons];intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · simp [degIn,hdiag x hx_pos.1 hx_pos.2,dx]
            · exact hnds_degs p hp'
          have hd1_cons:d1+col1T x=sumCol1 col1T (((x,dx) :: nds).map Prod.fst):=by
            rw [hmap_cons];simp only [sumCol1,hd1];omega
          have hw3_cons:w3+add3=w3SumD d invT col1T (((x,dx) :: nds).map Prod.fst):=by
            rw [hmap_cons];exact hw3_cur
          rw [← hmap_cons] at h12 hall12 hw3_7 ⊢
          exact ih hpw_rest hrest_pos rem ((x,dx) :: nds) (d1+col1T x) (w3+add3)
            hpos_cons hdegs_cons hd1_cons hw3_cons htake S' hsub_rest hS'nd hSlen h12 hall12 hw3_7
set_option maxHeartbeats 600000 in
private theorem exists_perm_seven_deg_core {G:Type*} [CommGroup G] [Finite G]
    (d:ℕ) (hd31:31 ≤ d) (cands:List ℕ) (invT col1T:ℕ → ℕ)
    (hinv:∀ k:Fin d,0 < k.val → (k.val * invT k.val) % d=1∧0 < invT k.val∧invT k.val < d)
    (hcol1:∀ k:Fin d,0 < k.val → col1T k.val=col7Count d 1 k.val)
    (hcol1_le3:∀ k:Fin d,col1T k.val ≤ 3)
    (hcol1_eq3:∀ k:Fin d,0 < k.val → (col1T k.val=3↔k.val=2∨(2 * k.val) % d=1))
    (hcands_mem:∀ k:Fin d,1 < k.val → k.val∈cands)
    (hcands_pos:∀ u∈cands,1 < u∧u < d)
    (hcands_nodup:cands.Nodup)
    (hcands_sorted:cands.Pairwise (fun a b=>col1T b ≤ col1T a))
    (hcertA:checkDeg13DFS d invT col1T 6 cands [1] 0 0 0=true)
    (hcertB:checkReg12DFS d invT col1T 6 cands [(1,0)] 0 0=true)
    (a:Fin 7 → G) (ha:Function.Injective a)
    (hclass:∀ i,zpowers (a i)=zpowers (a 0)) (hord:orderOf (a 0)=d) :
    ∃ σ:Equiv.Perm (Fin 7),Function.Injective (fun i:Fin 7=>a (σ i)^(i.val+1)):=by
  classical
  have hd_pos:0 < d:=by omega
  have hmem (i:Fin 7):a i∈zpowers (a 0):=(hclass i) ▸ mem_zpowers (a i)
  have hbase:a 0≠1:=by
    intro hx;have:=orderOf_eq_one_iff.mpr hx;omega
  let slots (q:Fin 7 × Fin 7):Finset (Fin 7 × Fin 7) :=
    univ.filter fun s=>s.1≠s.2∧a q.1^(s.1.val+1)=a q.2^(s.2.val+1)
  let incPairs:Finset (Fin 7 × Fin 7):=univ.filter fun q=>q.1 < q.2
  by_cases hle41:∑ q∈incPairs,(slots q).card ≤ 41
  · exact exists_perm_seven_of_sum_le_41 a hle41
  have hge42:42 ≤ ∑ q∈incPairs,(slots q).card:=by omega
  let degV (u:Fin 7):ℕ:=∑ v:Fin 7,(slots (u,v)).card
  obtain ⟨v0,_,hv0_max⟩:=Finset.exists_max_image (univ:Finset (Fin 7)) degV univ_nonempty
  have hslot_diag (u:Fin 7):(slots (u,u)).card=0:=by
    rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    intro s _ ⟨hne,heq⟩
    have hm:=pow_eq_pow_iff_modEq.mp heq
    have hord_u:orderOf (a u)=d:=by
      have he:orderOf (a u)=orderOf (a 0):=Nat.dvd_antisymm
        (orderOf_dvd_of_mem_zpowers (hmem u))
        (orderOf_dvd_of_mem_zpowers ((hclass u).symm ▸ mem_zpowers (a 0)))
      exact he.trans hord
    rw [hord_u] at hm
    have h1:s.1.val+1 < d:=by have:=s.1.isLt;omega
    have h2:s.2.val+1 < d:=by have:=s.2.isLt;omega
    rw [Nat.ModEq,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2] at hm
    exact hne (Fin.ext (by omega))
  have hslot_symm (u v:Fin 7):(slots (u,v)).card=(slots (v,u)).card:=by
    refine Finset.card_bij (fun s _=>(s.2,s.1)) ?_ ?_ ?_
    · intro s hs;have hs':=(mem_filter.mp hs).2
      exact mem_filter.mpr ⟨mem_univ _,hs'.1.symm,hs'.2.symm⟩
    · intro s₁ _ s₂ _ h;exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro s hs;have hs':=(mem_filter.mp hs).2
      exact ⟨(s.2,s.1),mem_filter.mpr ⟨mem_univ _,hs'.1.symm,hs'.2.symm⟩,rfl⟩
  have hsum_deg:∑ u:Fin 7,degV u=2 * ∑ q∈incPairs,(slots q).card:=by
    have h1:∑ u:Fin 7,degV u=∑ p:Fin 7 × Fin 7,(slots p).card:=by
      rw [Fintype.sum_prod_type]
    rw [h1]
    have hpart:(univ:Finset (Fin 7 × Fin 7)) =
        incPairs ∪ (univ.filter fun p=>p.2 < p.1) ∪ (univ.filter fun p=>p.1=p.2):=by
      ext p;simp only [incPairs,mem_union,mem_filter,mem_univ,true_and,true_iff]
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    have hd1:Disjoint incPairs (univ.filter fun p:Fin 7 × Fin 7=>p.2 < p.1):=by
      rw [Finset.disjoint_left];intro p h1 h2
      have:=(mem_filter.mp h1).2;have:=(mem_filter.mp h2).2;omega
    have hd2:Disjoint (incPairs ∪ univ.filter fun p:Fin 7 × Fin 7=>p.2 < p.1)
        (univ.filter fun p:Fin 7 × Fin 7=>p.1=p.2):=by
      rw [Finset.disjoint_left];intro p h1 h2
      have he:=(mem_filter.mp h2).2
      rcases mem_union.mp h1 with h | h
      · have:=(mem_filter.mp h).2;omega
      · have:=(mem_filter.mp h).2;omega
    rw [hpart,sum_union hd2,sum_union hd1]
    have hzero:∑ p∈univ.filter (fun p:Fin 7 × Fin 7=>p.1=p.2),(slots p).card=0 :=
      Finset.sum_eq_zero fun p hp=>by
        have he:p.1=p.2:=(mem_filter.mp hp).2
        rcases p with ⟨u,v⟩;dsimp at he;subst he;exact hslot_diag u
    have hgt_eq:∑ p∈univ.filter (fun p:Fin 7 × Fin 7=>p.2 < p.1),(slots p).card =
        ∑ p∈incPairs,(slots p).card:=by
      refine Finset.sum_bij (fun p _=>(p.2,p.1)) ?_ ?_ ?_ ?_
      · intro p hp;exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩
      · intro p₁ _ p₂ _ h;exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro q hq;exact ⟨(q.2,q.1),mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hq).2⟩,rfl⟩
      · intro p _;exact hslot_symm p.1 p.2
    rw [hzero,hgt_eq,add_zero,two_mul]
  have hclass_v0 (i:Fin 7):zpowers (a i)=zpowers (a v0):=(hclass i).trans (hclass v0).symm
  have hord_v0:orderOf (a v0)=d:=by
    have he:orderOf (a v0)=orderOf (a 0):=Nat.dvd_antisymm
      (orderOf_dvd_of_mem_zpowers (hmem v0))
      (orderOf_dvd_of_mem_zpowers ((hclass v0).symm ▸ mem_zpowers (a 0)))
    exact he.trans hord
  let eqZ:Fin d ≃ zpowers (a v0) :=
    (finCongr hord_v0.symm).trans (finEquivZPowers (isOfFinOrder_of_finite (a v0)))
  let r:Fin 7 → Fin d:=fun i=>eqZ.symm ⟨a i,(hclass_v0 i) ▸ mem_zpowers (a i)⟩
  have hrep (i:Fin 7):a v0^(r i).val=a i :=
    congrArg Subtype.val (eqZ.apply_symm_apply ⟨a i,(hclass_v0 i) ▸ mem_zpowers (a i)⟩)
  have hr_inj:Function.Injective (fun i:Fin 7=>(r i).val):=fun i j h=>by
    dsimp only at h;apply ha;rw [← hrep i,← hrep j,h]
  have hr_v0:(r v0).val=1:=by
    have:r v0=⟨1,by omega⟩:=by
      apply eqZ.injective;apply Subtype.ext
      change a v0^(r v0).val=a v0^(1:ℕ);rw [hrep,pow_one]
    exact congrArg Fin.val this
  have hr_pos (i:Fin 7):0 < (r i).val:=by
    by_contra h0
    have hv:(r i).val=0:=by omega
    have ha1:a i=1:=by rw [← hrep i,hv,pow_zero]
    have h0m:a 0∈zpowers (a i):=(hclass i).symm ▸ mem_zpowers (a 0)
    rw [ha1,zpowers_one_eq_bot,mem_bot] at h0m
    exact hbase h0m
  have hcolD_eq (x y:ℕ) (hx0:0 < x) (hxd:x < d) (hy0:0 < y) (hyd:y < d) :
      colD d invT col1T x y=col7Count d x y:=by
    obtain ⟨hxi,hi0,hid⟩:=hinv ⟨x,hxd⟩ hx0
    have h1:(invT x * x) % d=1:=by rw [Nat.mul_comm];exact hxi
    have hmul:=col7Count_mul_unit (d:=d) (u:=invT x) (uinv:=x) (a:=x) (b:=y) h1
    rw [h1,Nat.mul_comm (invT x) y] at hmul
    have hpos_prod:0 < (y * invT x) % d:=by
      by_contra h0
      have hz:(y * invT x) % d=0:=by omega
      have h2:=mul_unit_mod_iff (d:=d) (u:=invT x) (uinv:=x) (x:=y) (y:=0) h1
      rw [Nat.mul_comm (invT x) y,hz,mul_zero,Nat.zero_mod] at h2
      have:=h2.mp rfl
      rw [Nat.mod_eq_of_lt hyd] at this
      omega
    rw [← hmul]
    exact hcol1 ⟨(y * invT x) % d,Nat.mod_lt _ hd_pos⟩ hpos_prod
  have hcolD_symm (x y:ℕ) (hx0:0 < x) (hxd:x < d) (hy0:0 < y) (hyd:y < d) :
      colD d invT col1T x y=colD d invT col1T y x:=by
    rw [hcolD_eq x y hx0 hxd hy0 hyd,hcolD_eq y x hy0 hyd hx0 hxd,col7Count_symm]
  have hcolD_diag (x:ℕ) (hx0:0 < x) (hxd:x < d):colD d invT col1T x x=0:=by
    rw [hcolD_eq x x hx0 hxd hx0 hxd,col7Count_eq_card,Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro q _ ⟨hne,heq⟩
    obtain ⟨hxi,_,_⟩:=hinv ⟨x,hxd⟩ hx0
    have hm:=(mul_unit_mod_iff (d:=d) (u:=x) (uinv:=invT x) hxi).mp heq
    have h1:q.1.val+1 < d:=by have:=q.1.isLt;omega
    have h2:q.2.val+1 < d:=by have:=q.2.isLt;omega
    rw [Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2] at hm
    exact hne (Fin.ext (by omega))
  have hcolD_eq3_imp (v u:ℕ) (hv0:0 < v) (hvd:v < d) (hu0:0 < u) (hud:u < d)
      (h3:colD d invT col1T u v=3) :
      u=(2 * v) % d∨u=(v * invT 2) % d:=by
    rw [hcolD_symm u v hu0 hud hv0 hvd] at h3
    obtain ⟨hvi,_,_⟩:=hinv ⟨v,hvd⟩ hv0
    have hpos_p:0 < (u * invT v) % d:=by
      by_contra h0
      have hz:(u * invT v) % d=0:=by omega
      have h1:(invT v * v) % d=1:=by rw [Nat.mul_comm];exact hvi
      have h2:=(mul_unit_mod_iff (d:=d) (u:=invT v) (uinv:=v) (x:=u) (y:=0) h1).mp
        (by rw [Nat.mul_comm,hz,mul_zero,Nat.zero_mod])
      rw [Nat.mod_eq_of_lt hud,Nat.zero_mod] at h2;omega
    have hor:=(hcol1_eq3 ⟨(u * invT v) % d,Nat.mod_lt _ hd_pos⟩ hpos_p).mp h3
    dsimp only at hor
    rcases hor with heq2 | heq1
    · left
      have h1:(v * ((u * invT v) % d)) % d=(v * 2) % d:=by rw [heq2]
      rw [Nat.mul_mod_mod,Nat.mul_left_comm,Nat.mul_mod u (v * invT v),hvi,mul_one,
        Nat.mod_mod,Nat.mod_eq_of_lt hud,Nat.mul_comm v 2] at h1
      exact h1
    · right
      obtain ⟨h2i,_,_⟩:=hinv ⟨2,by omega⟩ (by simp)
      have h1:((invT 2 * v) * ((2 * ((u * invT v) % d)) % d)) % d=((invT 2 * v) * 1) % d:=by
        rw [heq1]
      have hmul_lhs:((invT 2 * v) * ((2 * ((u * invT v) % d)) % d)) % d=u:=by
        rw [Nat.mul_mod_mod,Nat.mul_mod (invT 2 * v) _,Nat.mul_mod 2 ((u * invT v) % d),
          Nat.mod_mod,← Nat.mul_mod 2 (u * invT v),← Nat.mul_mod (invT 2 * v) (2 * (u * invT v))]
        have hring:(invT 2 * v) * (2 * (u * invT v))=(2 * invT 2) * ((v * invT v) * u):=by ring
        rw [hring,Nat.mul_mod (2 * invT 2),h2i,one_mul,Nat.mod_mod,
          Nat.mul_mod (v * invT v),hvi,one_mul,Nat.mod_mod,Nat.mod_eq_of_lt hud]
      rw [hmul_lhs,mul_one,Nat.mul_comm] at h1
      exact h1
  have hdeg_w3_le2 (v:ℕ) (hv0:0 < v) (hvd:v < d) (R:List ℕ) (hRnd:R.Nodup)
      (hRpos:∀ u∈R,0 < u∧u < d) :
      (R.filter fun u=>colD d invT col1T u v == 3).length ≤ 2:=by
    let F:=R.filter fun u=>colD d invT col1T u v == 3
    have hFnd:F.Nodup:=hRnd.filter _
    have hFsub:F.toFinset⊆{(2 * v) % d,(v * invT 2) % d}:=by
      intro u hu
      have hm:=List.mem_toFinset.mp hu
      obtain ⟨huR,hu3⟩:=List.mem_filter.mp hm
      have h3:colD d invT col1T u v=3:=beq_iff_eq.mp hu3
      obtain ⟨hu0,hud⟩:=hRpos u huR
      simp only [mem_insert,mem_singleton]
      exact hcolD_eq3_imp v u hv0 hvd hu0 hud h3
    rw [← List.toFinset_card_of_nodup hFnd]
    exact (card_le_card hFsub).trans card_le_two
  have hdeg_ub (v:ℕ) (R:List ℕ) (hv0:0 < v) (hvd:v < d) (hRnd:R.Nodup)
      (hRpos:∀ u∈R,0 < u∧u < d) :
      degIn d invT col1T v R ≤ 2 * R.length+min 2 R.length:=by
    have haux:∀ L:List ℕ,degIn d invT col1T v L ≤
        2 * L.length+(L.filter fun u=>colD d invT col1T u v == 3).length:=by
      intro L;induction L with
      | nil=>simp [degIn]
      | cons u us ih =>
        simp only [degIn,List.length_cons,List.filter_cons]
        have hw:colD d invT col1T u v ≤ 3:=hcol1_le3 ⟨(v * invT u) % d,Nat.mod_lt _ hd_pos⟩
        by_cases h3:colD d invT col1T u v=3
        · simp only [h3,beq_self_eq_true,↓reduceIte,List.length_cons];omega
        · have hb:(colD d invT col1T u v == 3)=false:=beq_false_of_ne h3
          simp only [hb,Bool.false_eq_true,↓reduceIte];omega
    have h1:=haux R
    have h2:=hdeg_w3_le2 v hv0 hvd R hRnd hRpos
    have h3:(R.filter fun u=>colD d invT col1T u v == 3).length ≤ R.length :=
      List.length_filter_le _ _
    omega
  let T6:Finset ℕ:=((univ:Finset (Fin 7)).erase v0).image (fun i=>(r i).val)
  have hT6_card:T6.card=6:=by
    rw [card_image_of_injective _ hr_inj,card_erase_of_mem (mem_univ _),card_univ,
      Fintype.card_fin]
  have hT6_mem (u:ℕ) (hu:u∈T6):1 < u∧u < d:=by
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hu
    have hne:i≠v0:=(mem_erase.mp hi).1
    have hne1:(r i).val≠1:=by rw [← hr_v0];exact hr_inj.ne hne
    have hpos:=hr_pos i;have hlt:=(r i).isLt
    omega
  let S:List ℕ:=cands.filter (fun u=>decide (u∈T6))
  have hS_sub:S.Sublist cands:=List.filter_sublist
  have hS_nd:S.Nodup:=hcands_nodup.filter _
  have hS_mem (u:ℕ):u∈S↔u∈T6:=by
    simp only [S,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
    intro hu
    obtain ⟨h1,hd⟩:=hT6_mem u hu
    exact hcands_mem ⟨u,hd⟩ h1
  have hS_len:S.length=6:=by
    rw [← List.toFinset_card_of_nodup hS_nd]
    have hto:S.toFinset=T6:=by ext u;simp [hS_mem]
    rw [hto,hT6_card]
  let L:List ℕ:=S.reverse ++ [1]
  have hL_len:L.length=7:=by simp [L,hS_len]
  have hL_nd:L.Nodup:=by
    rw [List.nodup_append]
    refine ⟨List.nodup_reverse.mpr hS_nd,List.nodup_singleton 1,?_⟩
    intro u hu1 v hv1 heq
    rw [List.mem_singleton.mp hv1] at heq
    subst heq
    have:=hT6_mem 1 ((hS_mem 1).mp (List.mem_reverse.mp hu1))
    omega
  have hL_mem_iff (u:ℕ):u∈L↔∃ i:Fin 7,(r i).val=u:=by
    simp only [L,List.mem_append,List.mem_reverse,hS_mem,List.mem_singleton,T6,mem_image,
      mem_erase,mem_univ,and_true]
    constructor
    · rintro (⟨i,_,rfl⟩ | rfl)
      · exact ⟨i,rfl⟩
      · exact ⟨v0,hr_v0⟩
    · rintro ⟨i,rfl⟩
      by_cases hi:i=v0
      · exact Or.inr (hi ▸ hr_v0)
      · exact Or.inl ⟨i,hi,rfl⟩
  have hL_ex (k:Fin 7):∃ i:Fin 7,(r i).val=L[k.val]'(by omega) :=
    (hL_mem_iff _).mp (List.getElem_mem _)
  let fL:Fin 7 → Fin 7:=fun k=>(hL_ex k).choose
  have hfL_spec (k:Fin 7):(r (fL k)).val=L[k.val]'(by omega):=(hL_ex k).choose_spec
  have hfL_inj:Function.Injective fL:=by
    intro k₁ k₂ h
    have heq:L[k₁.val]'(by omega)=L[k₂.val]'(by omega):=by
      rw [← hfL_spec k₁,← hfL_spec k₂,h]
    exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp heq)
  let πL:Equiv.Perm (Fin 7) :=
    Equiv.ofBijective fL ((Fintype.bijective_iff_injective_and_card fL).mpr ⟨hfL_inj,rfl⟩)
  have hL_pos (u:ℕ) (hu:u∈L):0 < u∧u < d:=by
    obtain ⟨i,rfl⟩:=(hL_mem_iff u).mp hu
    exact ⟨hr_pos i,(r i).isLt⟩
  have hslot_colD (i j:Fin 7) :
      (slots (i,j)).card=colD d invT col1T (r i).val (r j).val:=by
    rw [hcolD_eq _ _ (hr_pos i) (r i).isLt (hr_pos j) (r j).isLt,col7Count_eq_card]
    congr 1;ext s
    simp only [slots,mem_filter,mem_univ,true_and]
    apply and_congr_right;intro _
    rw [← hrep i,← hrep j,← pow_mul,← pow_mul,pow_eq_pow_iff_modEq,hord_v0]
    rfl
  have hL_eq_list:L=[L[(0:Fin 7).val]'(by omega),L[(1:Fin 7).val]'(by omega),
      L[(2:Fin 7).val]'(by omega),L[(3:Fin 7).val]'(by omega),L[(4:Fin 7).val]'(by omega),
      L[(5:Fin 7).val]'(by omega),L[(6:Fin 7).val]'(by omega)]:=by
    apply List.ext_getElem (by simp [hL_len])
    intro k hk1 hk2
    have hk7:k < 7:=by omega
    interval_cases k <;> rfl
  have hpairSum_eq:pairSumD d invT col1T L=∑ q∈incPairs,(slots q).card:=by
    have hperm_sum:=sum_incPairs7_perm (fun i j=>(slots (i,j)).card) hslot_symm πL
    rw [← hperm_sum,sum_incPairs7 (fun u v=>(slots (πL u,πL v)).card)]
    have hterm (u v:Fin 7) :
        (slots (πL u,πL v)).card =
        colD d invT col1T (L[v.val]'(by omega)) (L[u.val]'(by omega)):=by
      rw [hslot_colD,hcolD_symm _ _ (hr_pos _) (r _).isLt (hr_pos _) (r _).isLt]
      change colD d invT col1T (r (fL v)).val (r (fL u)).val=_
      rw [hfL_spec u,hfL_spec v]
    conv_lhs=>rw [hL_eq_list]
    simp only [hterm,pairSumD,addColAndW3]
    omega
  have hw3_le7:w3SumD d invT col1T L ≤ 7:=by
    have hdouble:2 * w3SumD d invT col1T L =
        ∑ k:Fin 7,(L.filter fun u=>colD d invT col1T u (L[k.val]'(by omega)) == 3).length:=by
      have hcount_f (v:ℕ) :
          (L.filter fun u=>colD d invT col1T u v == 3).length =
          ∑ j:Fin 7,if colD d invT col1T (L[j.val]'(by omega)) v == 3 then 1 else 0:=by
        have hlen_f:∀ (xs:List ℕ) (P:ℕ → Bool),
            (xs.filter P).length=(xs.map fun u=>if P u then 1 else 0).sum:=by
          intro xs P;induction xs with
          | nil=>simp
          | cons a as ih =>
            simp only [List.filter_cons,List.map_cons,List.sum_cons]
            cases hpa:P a <;> simp [ih,Nat.add_comm]
        rw [hlen_f]
        conv_lhs=>rw [hL_eq_list]
        rw [Fin.sum_univ_seven]
        simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
        omega
      have hsym_f (i j:Fin 7) :
          colD d invT col1T (L[i.val]'(by omega)) (L[j.val]'(by omega)) =
          colD d invT col1T (L[j.val]'(by omega)) (L[i.val]'(by omega)) :=
        hcolD_symm _ _ (hL_pos _ (List.getElem_mem _)).1 (hL_pos _ (List.getElem_mem _)).2
          (hL_pos _ (List.getElem_mem _)).1 (hL_pos _ (List.getElem_mem _)).2
      have hdiag_f (i:Fin 7) :
          colD d invT col1T (L[i.val]'(by omega)) (L[i.val]'(by omega))=0 :=
        hcolD_diag _ (hL_pos _ (List.getElem_mem _)).1 (hL_pos _ (List.getElem_mem _)).2
      have hrhs:∑ k:Fin 7,(L.filter fun u=>colD d invT col1T u (L[k.val]'(by omega)) == 3).length =
          ∑ k:Fin 7,∑ j:Fin 7,
            if colD d invT col1T (L[j.val]'(by omega)) (L[k.val]'(by omega)) == 3 then 1 else 0 :=
        sum_congr rfl fun k _=>hcount_f _
      rw [hrhs]
      conv_lhs=>rw [hL_eq_list]
      simp only [Fin.sum_univ_seven,w3SumD,addColAndW3]
      have h00:=hdiag_f 0;have h11:=hdiag_f 1;have h22:=hdiag_f 2;have h33:=hdiag_f 3
      have h44:=hdiag_f 4;have h55:=hdiag_f 5;have h66:=hdiag_f 6
      have hs01:=hsym_f 0 1;have hs02:=hsym_f 0 2;have hs03:=hsym_f 0 3
      have hs04:=hsym_f 0 4;have hs05:=hsym_f 0 5;have hs06:=hsym_f 0 6
      have hs12:=hsym_f 1 2;have hs13:=hsym_f 1 3;have hs14:=hsym_f 1 4
      have hs15:=hsym_f 1 5;have hs16:=hsym_f 1 6
      have hs23:=hsym_f 2 3;have hs24:=hsym_f 2 4;have hs25:=hsym_f 2 5;have hs26:=hsym_f 2 6
      have hs34:=hsym_f 3 4;have hs35:=hsym_f 3 5;have hs36:=hsym_f 3 6
      have hs45:=hsym_f 4 5;have hs46:=hsym_f 4 6;have hs56:=hsym_f 5 6
      rw [h00,h11,h22,h33,h44,h55,h66,hs01,hs02,hs03,hs04,hs05,hs06,hs12,hs13,hs14,
        hs15,hs16,hs23,hs24,hs25,hs26,hs34,hs35,hs36,hs45,hs46,hs56]
      simp only [show ((0:ℕ) == 3)=false by rfl,Bool.false_eq_true,↓reduceIte]
      omega
    have hle14:∑ k:Fin 7,
        (L.filter fun u=>colD d invT col1T u (L[k.val]'(by omega)) == 3).length ≤ 14:=by
      calc
        _ ≤ ∑ _k:Fin 7,2:=sum_le_sum fun k _ =>
            hdeg_w3_le2 _ (hL_pos _ (List.getElem_mem _)).1 (hL_pos _ (List.getElem_mem _)).2 L hL_nd hL_pos
        _=14:=by simp
    omega
  have hdegIn_eq (i:Fin 7):degIn d invT col1T (r i).val L=degV i:=by
    have hsum_L:degIn d invT col1T (r i).val L=∑ k:Fin 7,colD d invT col1T (L[k.val]'(by omega)) (r i).val:=by
      conv_lhs=>rw [hL_eq_list]
      rw [Fin.sum_univ_seven];simp [degIn];omega
    rw [hsum_L]
    have hcomp:∑ k:Fin 7,colD d invT col1T (L[k.val]'(by omega)) (r i).val =
        ∑ k:Fin 7,(slots (i,πL k)).card:=by
      refine sum_congr rfl fun k _=>?_
      rw [hslot_colD,hcolD_symm _ _ (hr_pos _) (r _).isLt (hr_pos _) (r _).isLt]
      change colD d invT col1T (L[k.val]'(by omega)) (r i).val=colD d invT col1T (r (fL k)).val (r i).val
      rw [hfL_spec k]
    rw [hcomp,Equiv.sum_comp πL (fun v=>(slots (i,v)).card)]
  have hsumCol1_eq:sumCol1 col1T L=degV v0:=by
    rw [← hdegIn_eq v0,hr_v0]
    have h1inv:invT 1=1:=by
      obtain ⟨h1m,_,h1lt⟩:=hinv ⟨1,by omega⟩ (by simp)
      rw [one_mul,Nat.mod_eq_of_lt h1lt] at h1m;exact h1m
    have heq:∀ xs:List ℕ,(∀ u∈xs,0 < u∧u < d) →
        sumCol1 col1T xs=degIn d invT col1T 1 xs:=by
      intro xs hxs;induction xs with
      | nil=>simp [sumCol1,degIn]
      | cons u us ih =>
        obtain ⟨hu0,hud⟩:=hxs u (List.mem_cons_self ..)
        simp only [sumCol1,degIn,ih (fun z hz=>hxs z (List.mem_cons_of_mem _ hz))]
        rw [hcolD_symm u 1 hu0 hud (by decide) (by omega)]
        simp only [colD,h1inv,mul_one,Nat.mod_eq_of_lt hud]
    exact heq L hL_pos
  have hcol1_one:col1T 1=0:=by
    have:=hcolD_diag 1 (by decide) (by omega)
    have h1inv:invT 1=1:=by
      obtain ⟨h1m,_,h1lt⟩:=hinv ⟨1,by omega⟩ (by simp)
      rw [one_mul,Nat.mod_eq_of_lt h1lt] at h1m;exact h1m
    simpa [colD,h1inv,Nat.mod_eq_of_lt (show 1 < d by omega)] using this
  have hchk_L:checkList7 d L=true:=by
    by_cases h13:13 ≤ degV v0
    · exact checkDeg13DFS_sound d hd_pos invT col1T (fun k hk=>hcol1_le3 ⟨k,hk⟩)
        cands hcands_sorted 6 [1] 0 0 0 rfl (by simp [pairSumD,addColAndW3])
        (by simp [sumCol1,hcol1_one]) (by simp [w3SumD,addColAndW3]) hcertA
        S hS_sub hS_len (by rw [hsumCol1_eq];exact h13) (by rw [hpairSum_eq];exact hge42) hw3_le7
    · have hall12:∀ u:Fin 7,degV u=12:=by
        intro u
        have hle12:∀ w:Fin 7,degV w ≤ 12:=fun w=>by
          have:=hv0_max w (mem_univ w);omega
        have hsum_le:∑ w∈(univ:Finset (Fin 7)).erase u,degV w ≤ 72:=by
          calc
            _ ≤ ∑ _w∈(univ:Finset (Fin 7)).erase u,12:=sum_le_sum fun w _=>hle12 w
            _=72:=by rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin];decide
        have htot84:84 ≤ ∑ w:Fin 7,degV w:=by omega
        rw [← Finset.add_sum_erase _ _ (mem_univ u)] at htot84
        have hu12:=hle12 u
        omega
      exact checkReg12DFS_sound d invT col1T hcolD_diag hcolD_symm hdeg_ub
        cands hcands_sorted (fun u hu=>⟨by have:=(hcands_pos u hu).1;omega,(hcands_pos u hu).2⟩)
        6 [(1,0)] 0 0
        (by simp;omega)
        (by simp [degIn,hcolD_diag 1 (by decide) (by omega)])
        (by simp [sumCol1,hcol1_one])
        (by simp [w3SumD,addColAndW3])
        hcertB S hS_sub hS_nd hS_len
        (by change 12 ≤ sumCol1 col1T L;rw [hsumCol1_eq,hall12 v0])
        (by
          intro v hv
          change v∈L at hv
          obtain ⟨i,rfl⟩:=(hL_mem_iff v).mp hv
          change degIn d invT col1T (r i).val L=12
          rw [hdegIn_eq i,hall12 i])
        hw3_le7
  obtain ⟨σ,hσ⟩:=checkList7_sound d L hL_len hchk_L
  refine ⟨σ.trans πL,?_⟩
  intro i j hij
  apply hσ i j
  change (L[(σ i).val]'(by omega) * (i.val+1)) % d=(L[(σ j).val]'(by omega) * (j.val+1)) % d
  rw [← hfL_spec (σ i),← hfL_spec (σ j)]
  change a (πL (σ i))^(i.val+1)=a (πL (σ j))^(j.val+1) at hij
  rw [← hrep (πL (σ i)),← hrep (πL (σ j)),← pow_mul,← pow_mul,pow_eq_pow_iff_modEq,hord_v0] at hij
  exact hij
private theorem deg_tables_31 :
    (∀ k:Fin 31,0 < k.val → (k.val * invTab31 k.val) % 31=1∧0 < invTab31 k.val∧invTab31 k.val < 31) ∧
    (∀ k:Fin 31,0 < k.val → col1Tab31 k.val=col7Count 31 1 k.val) ∧
    (∀ k:Fin 31,col1Tab31 k.val ≤ 3) ∧
    (∀ k:Fin 31,0 < k.val → (col1Tab31 k.val=3↔k.val=2∨(2 * k.val) % 31=1)) ∧
    (∀ k:Fin 31,1 < k.val → k.val∈cands31) ∧
    (∀ u∈cands31,1 < u∧u < 31) ∧
    cands31.Nodup ∧
    cands31.Pairwise (fun a b=>col1Tab31 b ≤ col1Tab31 a):=by decide +kernel
private theorem deg_tables_37 :
    (∀ k:Fin 37,0 < k.val → (k.val * invTab37 k.val) % 37=1∧0 < invTab37 k.val∧invTab37 k.val < 37) ∧
    (∀ k:Fin 37,0 < k.val → col1Tab37 k.val=col7Count 37 1 k.val) ∧
    (∀ k:Fin 37,col1Tab37 k.val ≤ 3) ∧
    (∀ k:Fin 37,0 < k.val → (col1Tab37 k.val=3↔k.val=2∨(2 * k.val) % 37=1)) ∧
    (∀ k:Fin 37,1 < k.val → k.val∈cands37) ∧
    (∀ u∈cands37,1 < u∧u < 37) ∧
    cands37.Nodup ∧
    cands37.Pairwise (fun a b=>col1Tab37 b ≤ col1Tab37 a):=by decide +kernel
private theorem deg_tables_41 :
    (∀ k:Fin 41,0 < k.val → (k.val * invTab41 k.val) % 41=1∧0 < invTab41 k.val∧invTab41 k.val < 41) ∧
    (∀ k:Fin 41,0 < k.val → col1Tab41 k.val=col7Count 41 1 k.val) ∧
    (∀ k:Fin 41,col1Tab41 k.val ≤ 3) ∧
    (∀ k:Fin 41,0 < k.val → (col1Tab41 k.val=3↔k.val=2∨(2 * k.val) % 41=1)) ∧
    (∀ k:Fin 41,1 < k.val → k.val∈cands41) ∧
    (∀ u∈cands41,1 < u∧u < 41) ∧
    cands41.Nodup ∧
    cands41.Pairwise (fun a b=>col1Tab41 b ≤ col1Tab41 a):=by decide +kernel
private theorem deg_tables_43 :
    (∀ k:Fin 43,0 < k.val → (k.val * invTab43 k.val) % 43=1∧0 < invTab43 k.val∧invTab43 k.val < 43) ∧
    (∀ k:Fin 43,0 < k.val → col1Tab43 k.val=col7Count 43 1 k.val) ∧
    (∀ k:Fin 43,col1Tab43 k.val ≤ 3) ∧
    (∀ k:Fin 43,0 < k.val → (col1Tab43 k.val=3↔k.val=2∨(2 * k.val) % 43=1)) ∧
    (∀ k:Fin 43,1 < k.val → k.val∈cands43) ∧
    (∀ u∈cands43,1 < u∧u < 43) ∧
    cands43.Nodup ∧
    cands43.Pairwise (fun a b=>col1Tab43 b ≤ col1Tab43 a):=by decide +kernel
private theorem deg_tables_47 :
    (∀ k:Fin 47,0 < k.val → (k.val * invTab47 k.val) % 47=1∧0 < invTab47 k.val∧invTab47 k.val < 47) ∧
    (∀ k:Fin 47,0 < k.val → col1Tab47 k.val=col7Count 47 1 k.val) ∧
    (∀ k:Fin 47,col1Tab47 k.val ≤ 3) ∧
    (∀ k:Fin 47,0 < k.val → (col1Tab47 k.val=3↔k.val=2∨(2 * k.val) % 47=1)) ∧
    (∀ k:Fin 47,1 < k.val → k.val∈cands47) ∧
    (∀ u∈cands47,1 < u∧u < 47) ∧
    cands47.Nodup ∧
    cands47.Pairwise (fun a b=>col1Tab47 b ≤ col1Tab47 a):=by decide +kernel
private theorem deg_certA_31:checkDeg13DFS 31 invTab31 col1Tab31 6 cands31 [1] 0 0 0=true:=by
  decide +kernel
private theorem deg_certB_31:checkReg12DFS 31 invTab31 col1Tab31 6 cands31 [(1,0)] 0 0=true:=by
  decide +kernel
private theorem deg_certA_37:checkDeg13DFS 37 invTab37 col1Tab37 6 cands37 [1] 0 0 0=true:=by
  decide +kernel
private theorem deg_certB_37:checkReg12DFS 37 invTab37 col1Tab37 6 cands37 [(1,0)] 0 0=true:=by
  decide +kernel
private theorem deg_certA_41:checkDeg13DFS 41 invTab41 col1Tab41 6 cands41 [1] 0 0 0=true:=by
  decide +kernel
private theorem deg_certB_41:checkReg12DFS 41 invTab41 col1Tab41 6 cands41 [(1,0)] 0 0=true:=by
  decide +kernel
private theorem deg_certA_43:checkDeg13DFS 43 invTab43 col1Tab43 6 cands43 [1] 0 0 0=true:=by
  decide +kernel
private theorem deg_certB_43:checkReg12DFS 43 invTab43 col1Tab43 6 cands43 [(1,0)] 0 0=true:=by
  decide +kernel
private theorem deg_certA_47:checkDeg13DFS 47 invTab47 col1Tab47 6 cands47 [1] 0 0 0=true:=by
  decide +kernel
private theorem deg_certB_47:checkReg12DFS 47 invTab47 col1Tab47 6 cands47 [(1,0)] 0 0=true:=by
  decide +kernel
private theorem exists_perm_seven_small_order {G:Type*} [CommGroup G] [Finite G]
    (a:Fin 7 → G) (ha:Function.Injective a)
    (hclass:∀ i,zpowers (a i)=zpowers (a 0)) (hsmall_ord:orderOf (a 0)∈smallPrimes7) :
    ∃ σ:Equiv.Perm (Fin 7),Function.Injective (fun i:Fin 7=>a (σ i)^(i.val+1)):=by
  simp only [smallPrimes7,List.mem_cons,List.not_mem_nil,or_false] at hsmall_ord
  rcases hsmall_ord with h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨t1,t2,t3,t4,t5⟩:=prim_tables_11
    exact exists_perm_seven_prim_core 11 10 5 rfl (by decide) powTab11 logTab11 colExpTab11
      t1 t2 t3 t4 t5 (fun G hG h6 h6G=>gap_range_extract prim_cert_11 (by omega) (by omega) h6 h6G)
      a ha hclass h
  · obtain ⟨t1,t2,t3,t4,t5⟩:=prim_tables_13
    exact exists_perm_seven_prim_core 13 12 4 rfl (by decide) powTab13 logTab13 colExpTab13
      t1 t2 t3 t4 t5 (fun G hG h6 h6G=>gap_range_extract prim_cert_13 (by omega) (by omega) h6 h6G)
      a ha hclass h
  · obtain ⟨t1,t2,t3,t4,t5⟩:=prim_tables_17
    exact exists_perm_seven_prim_core 17 16 4 rfl (by decide) powTab17 logTab17 colExpTab17
      t1 t2 t3 t4 t5 (fun G hG h6 h6G=>gap_range_extract prim_cert_17 (by omega) (by omega) h6 h6G)
      a ha hclass h
  · obtain ⟨t1,t2,t3,t4,t5⟩:=prim_tables_19
    exact exists_perm_seven_prim_core 19 18 3 rfl (by decide) powTab19 logTab19 colExpTab19
      t1 t2 t3 t4 t5 (fun G hG h6 h6G=>gap_range_extract prim_cert_19 (by omega) (by omega) h6 h6G)
      a ha hclass h
  · obtain ⟨t1,t2,t3,t4,t5⟩:=prim_tables_23
    exact exists_perm_seven_prim_core 23 22 3 rfl (by decide) powTab23 logTab23 colExpTab23
      t1 t2 t3 t4 t5 (fun G hG h6 h6G=>gap_range_extract prim_cert_23 (by omega) (by omega) h6 h6G)
      a ha hclass h
  · obtain ⟨t1,t2,t3,t4,t5⟩:=prim_tables_29
    refine exists_perm_seven_prim_core 29 28 3 rfl (by decide) powTab29 logTab29 colExpTab29
      t1 t2 t3 t4 t5 (fun G hG h6 h6G=>?_) a ha hclass h
    by_cases h1:G < 9
    · exact gap_range_extract prim_cert_29a (by omega) (by omega) h6 h6G
    · by_cases h2:G < 12
      · exact gap_range_extract prim_cert_29b (by omega) (by omega) h6 h6G
      · exact gap_range_extract prim_cert_29c (by omega) (by omega) h6 h6G
  · obtain ⟨t1,t2,t3,t4,t5,t6,t7,t8⟩:=deg_tables_31
    exact exists_perm_seven_deg_core 31 (by decide) cands31 invTab31 col1Tab31
      t1 t2 t3 t4 t5 t6 t7 t8 deg_certA_31 deg_certB_31 a ha hclass h
  · obtain ⟨t1,t2,t3,t4,t5,t6,t7,t8⟩:=deg_tables_37
    exact exists_perm_seven_deg_core 37 (by decide) cands37 invTab37 col1Tab37
      t1 t2 t3 t4 t5 t6 t7 t8 deg_certA_37 deg_certB_37 a ha hclass h
  · obtain ⟨t1,t2,t3,t4,t5,t6,t7,t8⟩:=deg_tables_41
    exact exists_perm_seven_deg_core 41 (by decide) cands41 invTab41 col1Tab41
      t1 t2 t3 t4 t5 t6 t7 t8 deg_certA_41 deg_certB_41 a ha hclass h
  · obtain ⟨t1,t2,t3,t4,t5,t6,t7,t8⟩:=deg_tables_43
    exact exists_perm_seven_deg_core 43 (by decide) cands43 invTab43 col1Tab43
      t1 t2 t3 t4 t5 t6 t7 t8 deg_certA_43 deg_certB_43 a ha hclass h
  · obtain ⟨t1,t2,t3,t4,t5,t6,t7,t8⟩:=deg_tables_47
    exact exists_perm_seven_deg_core 47 (by decide) cands47 invTab47 col1Tab47
      t1 t2 t3 t4 t5 t6 t7 t8 deg_certA_47 deg_certB_47 a ha hclass h
private theorem ratioSlots7_card_le :
    let rs:=fun p:Fin 7 × Fin 7 =>
      (univ:Finset (Fin 7 × Fin 7)).filter fun q =>
        q.1≠q.2∧(p.1.val+1) * (q.2.val+1)=(q.1.val+1) * (p.2.val+1)
    ∀ p:Fin 7 × Fin 7,p.1≠p.2 → (rs p).card ≤ 3:=by
  dsimp only
  decide +kernel
private theorem ratioSlots7_triple :
    let rs:=fun p:Fin 7 × Fin 7 =>
      (univ:Finset (Fin 7 × Fin 7)).filter fun q =>
        q.1≠q.2∧(p.1.val+1) * (q.2.val+1)=(q.1.val+1) * (p.2.val+1)
    ∀ p:Fin 7 × Fin 7,p.1≠p.2 → 3 ≤ (rs p).card →
      ((0,1):Fin 7 × Fin 7)∈rs p∨((1,0):Fin 7 × Fin 7)∈rs p:=by
  dsimp only
  decide +kernel
private theorem ratioSlots7_double :
    let rs:=fun p:Fin 7 × Fin 7 =>
      (univ:Finset (Fin 7 × Fin 7)).filter fun q =>
        q.1≠q.2∧(p.1.val+1) * (q.2.val+1)=(q.1.val+1) * (p.2.val+1)
    ∀ p:Fin 7 × Fin 7,p.1≠p.2 → 2 ≤ (rs p).card →
      ((0,1):Fin 7 × Fin 7)∈rs p∨((1,0):Fin 7 × Fin 7)∈rs p ∨
      ((0,2):Fin 7 × Fin 7)∈rs p∨((2,0):Fin 7 × Fin 7)∈rs p ∨
      ((1,2):Fin 7 × Fin 7)∈rs p∨((2,1):Fin 7 × Fin 7)∈rs p:=by
  dsimp only
  decide +kernel
private theorem ratioSlots7_sets :
    let rs:=fun p:Fin 7 × Fin 7 =>
      (univ:Finset (Fin 7 × Fin 7)).filter fun q =>
        q.1≠q.2∧(p.1.val+1) * (q.2.val+1)=(q.1.val+1) * (p.2.val+1)
    ∀ p:Fin 7 × Fin 7,p.1≠p.2 →
      (((0,1):Fin 7 × Fin 7)∈rs p → rs p={(0,1),(1,3),(2,5)}) ∧
      (((1,0):Fin 7 × Fin 7)∈rs p → rs p={(1,0),(3,1),(5,2)}) ∧
      (((0,2):Fin 7 × Fin 7)∈rs p → (rs p).card=2) ∧
      (((2,0):Fin 7 × Fin 7)∈rs p → (rs p).card=2) ∧
      (((1,2):Fin 7 × Fin 7)∈rs p → (rs p).card=2) ∧
      (((2,1):Fin 7 × Fin 7)∈rs p → (rs p).card=2):=by
  dsimp only
  decide +kernel
private theorem collisionSlots7_classify {G:Type*} [Group G] [DecidableEq G] {x y:G}
    (hx:48 < orderOf x) :
    let cols:=(univ:Finset (Fin 7 × Fin 7)).filter fun q =>
      q.1≠q.2∧x^(q.1.val+1)=y^(q.2.val+1)
    cols.card ≤ 3 ∧
    (3 ≤ cols.card → x^2=y∨y^2=x) ∧
    (2 ≤ cols.card → x^2=y∨y^2=x∨x^3=y∨y^3=x ∨
      x^3=y^2∨y^3=x^2):=by
  dsimp only
  let cols:=(univ:Finset (Fin 7 × Fin 7)).filter fun q =>
    q.1≠q.2∧x^(q.1.val+1)=y^(q.2.val+1)
  let rs:=fun p:Fin 7 × Fin 7 =>
    (univ:Finset (Fin 7 × Fin 7)).filter fun q =>
      q.1≠q.2∧(p.1.val+1) * (q.2.val+1)=(q.1.val+1) * (p.2.val+1)
  change cols.card ≤ 3∧(3 ≤ cols.card → _)∧(2 ≤ cols.card → _)
  by_cases hc:cols.Nonempty
  · obtain ⟨p,hp⟩:=hc
    have hp':=(mem_filter.mp hp).2
    have hsub:cols⊆rs p:=by
      intro q hq
      have hq':=(mem_filter.mp hq).2
      have hpow:x^((p.1.val+1) * (q.2.val+1))=x^((q.1.val+1) * (p.2.val+1)):=by
        calc
          _=(x^(p.1.val+1))^(q.2.val+1):=pow_mul ..
          _=(y^(p.2.val+1))^(q.2.val+1):=congrArg (·^_) hp'.2
          _=(y^(q.2.val+1))^(p.2.val+1):=pow_right_comm ..
          _=(x^(q.1.val+1))^(p.2.val+1):=congrArg (·^_) hq'.2.symm
          _=_:=(pow_mul ..).symm
      have hm:=pow_eq_pow_iff_modEq.mp hpow
      have hL:1 ≤ (p.1.val+1) * (q.2.val+1)∧(p.1.val+1) * (q.2.val+1) ≤ 49:=by
        have:=p.1.isLt;have:=q.2.isLt;constructor <;> nlinarith
      have hR:1 ≤ (q.1.val+1) * (p.2.val+1)∧(q.1.val+1) * (p.2.val+1) ≤ 49:=by
        have:=q.1.isLt;have:=p.2.isLt;constructor <;> nlinarith
      refine mem_filter.mpr ⟨mem_univ _,hq'.1,?_⟩
      rcases lt_trichotomy ((p.1.val+1) * (q.2.val+1)) ((q.1.val+1) * (p.2.val+1)) with
        hlt | heq | hgt
      · have:=Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hm.dvd';omega
      · exact heq
      · have:=Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hm.symm.dvd';omega
    have hrc:(rs p).card ≤ 3:=ratioSlots7_card_le p hp'.1
    have hmem_col:∀ q∈cols,x^(q.1.val+1)=y^(q.2.val+1):=fun q hq =>
      (mem_filter.mp hq).2.2
    obtain ⟨hs01,hs10,hs02,hs20,hs12,hs21⟩:=ratioSlots7_sets p hp'.1
    dsimp only at hs01 hs10 hs02 hs20 hs12 hs21
    refine ⟨(card_le_card hsub).trans hrc,fun h3=>?_,fun h2=>?_⟩
    · have heq:=eq_of_subset_of_card_le hsub (hrc.trans h3)
      rcases ratioSlots7_triple p hp'.1 (h3.trans (card_le_card hsub)) with h | h
      · change (0,1)∈rs p at h;rw [← heq] at h
        exact Or.inr (by simpa using (hmem_col _ h).symm)
      · change (1,0)∈rs p at h;rw [← heq] at h
        exact Or.inl (by simpa using hmem_col _ h)
    · rcases ratioSlots7_double p hp'.1 (h2.trans (card_le_card hsub)) with
        h | h | h | h | h | h
      · right;left
        by_cases hm01:((0,1):Fin 7 × Fin 7)∈cols
        · simpa using (hmem_col _ hm01).symm
        · have hsub2:cols⊆({(1,3),(2,5)}:Finset (Fin 7 × Fin 7)):=by
            intro q hq
            have hrq:=hsub hq
            dsimp only [rs] at hrq
            rw [hs01 h] at hrq
            simp only [mem_insert,mem_singleton] at hrq ⊢
            rcases hrq with rfl | rfl | rfl
            · exact (hm01 hq).elim
            · exact Or.inl rfl
            · exact Or.inr rfl
          have heq2:=eq_of_subset_of_card_le hsub2 (by
            have:({(1,3),(2,5)}:Finset (Fin 7 × Fin 7)).card ≤ 2:=card_le_two
            omega)
          have hm13:((1,3):Fin 7 × Fin 7)∈cols:=by rw [heq2];simp
          have hm25:((2,5):Fin 7 × Fin 7)∈cols:=by rw [heq2];simp
          have h24:x^2=y^4:=by simpa using hmem_col _ hm13
          have h36:x^3=y^6:=by simpa using hmem_col _ hm25
          have hstep:y^2 * y^4=x * x^2:=by
            rw [← pow_add y 2 4,← pow_succ' x 2];exact h36.symm
          rw [← h24] at hstep
          exact mul_right_cancel hstep
      · left
        by_cases hm10:((1,0):Fin 7 × Fin 7)∈cols
        · simpa using hmem_col _ hm10
        · have hsub2:cols⊆({(3,1),(5,2)}:Finset (Fin 7 × Fin 7)):=by
            intro q hq
            have hrq:=hsub hq
            dsimp only [rs] at hrq
            rw [hs10 h] at hrq
            simp only [mem_insert,mem_singleton] at hrq ⊢
            rcases hrq with rfl | rfl | rfl
            · exact (hm10 hq).elim
            · exact Or.inl rfl
            · exact Or.inr rfl
          have heq2:=eq_of_subset_of_card_le hsub2 (by
            have:({(3,1),(5,2)}:Finset (Fin 7 × Fin 7)).card ≤ 2:=card_le_two
            omega)
          have hm31:((3,1):Fin 7 × Fin 7)∈cols:=by rw [heq2];simp
          have hm52:((5,2):Fin 7 × Fin 7)∈cols:=by rw [heq2];simp
          have h42:x^4=y^2:=by simpa using hmem_col _ hm31
          have h63:x^6=y^3:=by simpa using hmem_col _ hm52
          have hstep:x^2 * x^4=y * y^2:=by
            rw [← pow_add x 2 4,← pow_succ' y 2];exact h63
          rw [h42] at hstep
          exact mul_right_cancel hstep
      · have heq:=eq_of_subset_of_card_le hsub (by rw [hs02 h];exact h2)
        change (0,2)∈rs p at h;rw [← heq] at h
        exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa using (hmem_col _ h).symm))))
      · have heq:=eq_of_subset_of_card_le hsub (by rw [hs20 h];exact h2)
        change (2,0)∈rs p at h;rw [← heq] at h
        exact Or.inr (Or.inr (Or.inl (by simpa using hmem_col _ h)))
      · have heq:=eq_of_subset_of_card_le hsub (by rw [hs12 h];exact h2)
        change (1,2)∈rs p at h;rw [← heq] at h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simpa using (hmem_col _ h).symm)))))
      · have heq:=eq_of_subset_of_card_le hsub (by rw [hs21 h];exact h2)
        change (2,1)∈rs p at h;rw [← heq] at h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa using hmem_col _ h)))))
  · rw [not_nonempty_iff_eq_empty.mp hc];simp
private def stripFactor (q:ℕ):ℕ → ℕ → ℕ
  | 0,n=>n
  | fuel+1,n=>if n % q=0 then stripFactor q fuel (n / q) else n
private theorem dvd_stripFactor {d q fuel n:ℕ} (_hq:1 < q) (hcop:d.Coprime q) (hdvd:d ∣ n) :
    d ∣ stripFactor q fuel n:=by
  induction fuel generalizing n with
  | zero=>exact hdvd
  | succ fuel ih =>
    unfold stripFactor
    split_ifs with h0
    · apply ih
      have hmul:q * (n / q)=n:=Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)
      rw [← hmul] at hdvd
      exact hcop.dvd_of_dvd_mul_left hdvd
    · exact hdvd
private def strip2357 (n:ℕ):ℕ :=
  stripFactor 7 8 (stripFactor 5 8 (stripFactor 3 8 (stripFactor 2 12 n)))
private def smallRelList7:List ℕ :=
  [1,2,3,4,5,7,8,10,11,13,14,15,16,17,22,23,29,31,46,47,63,94,95,125,190]
private theorem smallRelList7_check :
    ∀ n∈smallRelList7,0 < strip2357 n∧strip2357 n ≤ 48:=by
  decide +kernel
private theorem no_dvd_small_rel7 {d n:ℕ} (hd48:48 < d)
    (h2:d.Coprime 2) (h3:d.Coprime 3) (h5:d.Coprime 5) (h7:d.Coprime 7)
    (hn:n∈smallRelList7) (hdvd:d ∣ n):False:=by
  obtain ⟨hpos,hle⟩:=smallRelList7_check n hn
  have h1:d ∣ stripFactor 2 12 n:=dvd_stripFactor (by decide) h2 hdvd
  have h2':d ∣ stripFactor 3 8 (stripFactor 2 12 n):=dvd_stripFactor (by decide) h3 h1
  have h3':d ∣ stripFactor 5 8 (stripFactor 3 8 (stripFactor 2 12 n)) :=
    dvd_stripFactor (by decide) h5 h2'
  have h4':d ∣ strip2357 n:=dvd_stripFactor (by decide) h7 h3'
  have:=Nat.le_of_dvd hpos h4'
  omega
private theorem mod127_dvd_eq:∀ d:Fin 128,48 < d.val → d.val ∣ 127 → d.val=127:=by
  decide +kernel
private theorem mod127_no_B:∀ i j:Fin 7,(3 * 2^i.val) % 127≠(2^j.val) % 127:=by
  decide +kernel
private theorem mod127_no_C:∀ i j:Fin 7,(3 * 2^i.val) % 127≠(2 * 2^j.val) % 127:=by
  decide +kernel
private def iterPrev (prev:Fin 7 → Option (Fin 7)):ℕ → Fin 7 → Fin 7
  | 0,u=>u
  | k+1,u=>match prev (iterPrev prev k u) with | some w=>w | none=>iterPrev prev k u
set_option maxHeartbeats 800000 in
private theorem exists_perm_seven_large_order {G:Type*} [CommGroup G] [Finite G]
    (hsmall:∀ g:G,orderOf g∉Icc 2 8) (a:Fin 7 → G) (ha:Function.Injective a)
    (hclass:∀ i,zpowers (a i)=zpowers (a 0)) (hbig:48 < orderOf (a 0)) :
    ∃ σ:Equiv.Perm (Fin 7),Function.Injective (fun i:Fin 7=>a (σ i)^(i.val+1)):=by
  classical
  have hmem (i:Fin 7):a i∈zpowers (a 0):=(hclass i) ▸ mem_zpowers (a i)
  have hord_eq (i:Fin 7):orderOf (a i)=orderOf (a 0):=Nat.dvd_antisymm
    (orderOf_dvd_of_mem_zpowers (hmem i))
    (orderOf_dvd_of_mem_zpowers ((hclass i).symm ▸ mem_zpowers (a 0)))
  set d:=orderOf (a 0)
  have hd2:d.Coprime 2:=order_coprime_eight hsmall (a 0) (u:=2) (by decide) (by decide)
  have hd3:d.Coprime 3:=order_coprime_eight hsmall (a 0) (u:=3) (by decide) (by decide)
  have hd5:d.Coprime 5:=order_coprime_eight hsmall (a 0) (u:=5) (by decide) (by decide)
  have hd7:d.Coprime 7:=order_coprime_eight hsmall (a 0) (u:=7) (by decide) (by decide)
  have hpow2_inj:=pow_injective_of_coprime hsmall (k:=2) (by decide) (by decide)
  have hpow3_inj:=pow_injective_of_coprime hsmall (k:=3) (by decide) (by decide)
  have hpow2k_inj (k:ℕ):Function.Injective (fun x:G=>x^(2^k)):=by
    induction k with
    | zero=>intro x y h;simpa using h
    | succ k ih =>
      intro x y h
      apply ih;apply hpow2_inj
      change (x^(2^k))^2=(y^(2^k))^2
      rw [← pow_mul,← pow_mul,← pow_succ];exact h
  have hkill_pow (u:Fin 7) {p q:ℕ} (hdiff:(if p < q then q - p else p - q)∈smallRelList7)
      (heq:a u^p=a u^q):False:=by
    have hm:=pow_eq_pow_iff_modEq.mp heq
    rw [hord_eq u] at hm
    split_ifs at hdiff with hlt
    · exact no_dvd_small_rel7 hbig hd2 hd3 hd5 hd7 hdiff hm.dvd'
    · have hgt:q < p:=by
        by_contra hle
        have heqpq:p=q:=by omega
        subst heqpq;simp [smallRelList7] at hdiff
      exact no_dvd_small_rel7 hbig hd2 hd3 hd5 hd7 hdiff hm.symm.dvd'
  apply exists_perm_seven_of_sum_le_41 a
  let slots (p:Fin 7 × Fin 7):Finset (Fin 7 × Fin 7) :=
    univ.filter fun q=>q.1≠q.2∧a p.1^(q.1.val+1)=a p.2^(q.2.val+1)
  let incPairs:Finset (Fin 7 × Fin 7):=univ.filter fun p=>p.1 < p.2
  let relA (u v:Fin 7):Prop:=a u^2=a v
  let relB (u v:Fin 7):Prop:=a u^3=a v
  let relC (u v:Fin 7):Prop:=a u^3=a v^2
  have hno_selfA (u:Fin 7):¬ relA u u:=fun h =>
    hkill_pow u (p:=2) (q:=1) (by decide) (by simpa [relA] using h)
  have hno_selfB (u:Fin 7):¬ relB u u:=fun h =>
    hkill_pow u (p:=3) (q:=1) (by decide) (by simpa [relB] using h)
  have hno_selfC (u:Fin 7):¬ relC u u:=fun h =>
    hkill_pow u (p:=3) (q:=2) (by decide) h
  let SA:Finset (Fin 7):=univ.filter fun u=>∃ v,relA u v
  let SB:Finset (Fin 7):=univ.filter fun u=>∃ v,relB u v
  let SC:Finset (Fin 7):=univ.filter fun u=>∃ v,relC u v
  have hslot_ub (p:Fin 7 × Fin 7) :
      (slots p).card ≤
        1+2 * ((if relA p.1 p.2 then 1 else 0)+(if relA p.2 p.1 then 1 else 0)) +
            ((if relB p.1 p.2 then 1 else 0)+(if relB p.2 p.1 then 1 else 0)) +
            ((if relC p.1 p.2 then 1 else 0)+(if relC p.2 p.1 then 1 else 0)):=by
    obtain ⟨h3,htrip,hdub⟩:=collisionSlots7_classify (x:=a p.1) (y:=a p.2)
      ((hord_eq p.1).symm ▸ hbig)
    change (slots p).card ≤ 3 at h3
    by_cases hc3:3 ≤ (slots p).card
    · rcases htrip hc3 with h | h
      · have:relA p.1 p.2:=h
        rw [if_pos this];omega
      · have:relA p.2 p.1:=h
        rw [if_pos this];omega
    · by_cases hc2:2 ≤ (slots p).card
      · rcases hdub hc2 with h | h | h | h | h | h
        · have:relA p.1 p.2:=h;rw [if_pos this];omega
        · have:relA p.2 p.1:=h;rw [if_pos this];omega
        · have:relB p.1 p.2:=h;rw [if_pos this];omega
        · have:relB p.2 p.1:=h;rw [if_pos this];omega
        · have:relC p.1 p.2:=h;rw [if_pos this];omega
        · have:relC p.2 p.1:=h;rw [if_pos this];omega
      · omega
  have hsum_rel (R:Fin 7 → Fin 7 → Prop) (hno_self:∀ u,¬ R u u)
      (hfun:∀ u v₁ v₂,R u v₁ → R u v₂ → v₁=v₂) :
      ∑ p∈incPairs,((if R p.1 p.2 then 1 else 0)+(if R p.2 p.1 then 1 else 0)) =
      (univ.filter fun u:Fin 7=>∃ v,R u v).card:=by
    have hsplit :
        ∑ p∈incPairs,((if R p.1 p.2 then 1 else 0)+(if R p.2 p.1 then 1 else 0)) =
        ∑ p:Fin 7 × Fin 7,if R p.1 p.2 then 1 else 0:=by
      rw [Finset.sum_add_distrib]
      let gtPairs:Finset (Fin 7 × Fin 7):=univ.filter fun p=>p.2 < p.1
      let eqPairs:Finset (Fin 7 × Fin 7):=univ.filter fun p=>p.1=p.2
      have hgt:∑ p∈incPairs,(if R p.2 p.1 then 1 else 0) =
          ∑ p∈gtPairs,if R p.1 p.2 then 1 else 0:=by
        refine Finset.sum_bij (fun p _=>(p.2,p.1)) ?_ ?_ ?_ ?_
        · intro p hp;exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩
        · intro p₁ _ p₂ _ h;exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
        · intro q hq;exact ⟨(q.2,q.1),mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hq).2⟩,rfl⟩
        · intro p _;rfl
      rw [hgt]
      have hpart:(univ:Finset (Fin 7 × Fin 7))=incPairs ∪ gtPairs ∪ eqPairs:=by
        ext p;simp only [incPairs,gtPairs,eqPairs,mem_union,mem_filter,mem_univ,true_and,true_iff]
        rcases lt_trichotomy p.1 p.2 with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      have hd1:Disjoint incPairs gtPairs:=by
        rw [Finset.disjoint_left];intro p h1 h2
        have:=(mem_filter.mp h1).2;have:=(mem_filter.mp h2).2;omega
      have hd2:Disjoint (incPairs ∪ gtPairs) eqPairs:=by
        rw [Finset.disjoint_left];intro p h1 h2
        have he:=(mem_filter.mp h2).2
        rcases mem_union.mp h1 with h | h
        · have:=(mem_filter.mp h).2;omega
        · have:=(mem_filter.mp h).2;omega
      have hz:∑ p∈eqPairs,(if R p.1 p.2 then 1 else 0)=0 :=
        Finset.sum_eq_zero fun p hp=>by
          have he:p.1=p.2:=(mem_filter.mp hp).2
          rw [if_neg (he ▸ hno_self p.1)]
      symm
      rw [hpart,sum_union hd2,sum_union hd1,hz,add_zero]
    rw [hsplit,Fintype.sum_prod_type,Finset.card_filter]
    refine sum_congr rfl fun u _=>?_
    by_cases hex:∃ v,R u v
    · rw [if_pos hex]
      obtain ⟨v₀,hv₀⟩:=hex
      rw [Finset.sum_eq_single v₀]
      · exact if_pos hv₀
      · intro v _ hne;exact if_neg fun h=>hne (hfun u v v₀ h hv₀)
      · intro h;exact (h (mem_univ v₀)).elim
    · rw [if_neg hex]
      exact Finset.sum_eq_zero fun v _=>if_neg fun h=>hex ⟨v,h⟩
  have hsumA:∑ p∈incPairs,((if relA p.1 p.2 then 1 else 0)+(if relA p.2 p.1 then 1 else 0))=SA.card :=
    hsum_rel relA hno_selfA (fun u v₁ v₂ h1 h2=>ha (h1.symm.trans h2))
  have hsumB:∑ p∈incPairs,((if relB p.1 p.2 then 1 else 0)+(if relB p.2 p.1 then 1 else 0))=SB.card :=
    hsum_rel relB hno_selfB (fun u v₁ v₂ h1 h2=>ha (h1.symm.trans h2))
  have hsumC:∑ p∈incPairs,((if relC p.1 p.2 then 1 else 0)+(if relC p.2 p.1 then 1 else 0))=SC.card :=
    hsum_rel relC hno_selfC (fun u v₁ v₂ h1 h2=>ha (hpow2_inj (h1.symm.trans h2)))
  have hmain_ub:∑ p∈incPairs,(slots p).card ≤ 21+2 * SA.card+SB.card+SC.card:=by
    have h1:=sum_le_sum fun p (_:p∈incPairs)=>hslot_ub p
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,hsumA,hsumB,hsumC] at h1
    have hc21:∑ _p∈incPairs,(1:ℕ)=21:=by
      rw [sum_const,smul_eq_mul,mul_one];decide +kernel
    omega
  suffices hbound:2 * SA.card+SB.card+SC.card ≤ 20 by
    change ∑ p∈incPairs,(slots p).card ≤ 41
    omega
  have hSA_le7:SA.card ≤ 7:=by
    calc SA.card ≤ (univ:Finset (Fin 7)).card:=card_le_card (subset_univ _)
      _=7:=by simp
  by_cases hA4:SA.card ≤ 4
  ·
    have hmap_ex (u:Fin 7) (hu:u∈SB ∩ SC):∃ w:Fin 7,relC u w∧w∈SA:=by
      obtain ⟨huB,huC⟩:=mem_inter.mp hu
      obtain ⟨w₁,hw₁⟩:=(mem_filter.mp huB).2
      obtain ⟨w₂,hw₂⟩:=(mem_filter.mp huC).2
      exact ⟨w₂,hw₂,mem_filter.mpr ⟨mem_univ _,w₁,hw₂.symm.trans hw₁⟩⟩
    have hinter_le:(SB ∩ SC).card ≤ SA.card:=by
      refine Finset.card_le_card_of_injOn
        (fun u=>if h:u∈SB ∩ SC then (hmap_ex u h).choose else 0) ?_ ?_
      · intro u hu
        have hu':u∈SB ∩ SC:=Finset.mem_coe.mp hu
        simp only [Finset.mem_coe,dif_pos hu']
        exact (hmap_ex u hu').choose_spec.2
      · intro u₁ hu₁ u₂ hu₂ heq
        have hu₁':u₁∈SB ∩ SC:=Finset.mem_coe.mp hu₁
        have hu₂':u₂∈SB ∩ SC:=Finset.mem_coe.mp hu₂
        simp only [dif_pos hu₁',dif_pos hu₂'] at heq
        have h1:a u₁^3=a (hmap_ex u₁ hu₁').choose^2:=(hmap_ex u₁ hu₁').choose_spec.1
        have h2:a u₂^3=a (hmap_ex u₂ hu₂').choose^2:=(hmap_ex u₂ hu₂').choose_spec.1
        rw [heq] at h1
        exact ha (hpow3_inj (h1.trans h2.symm))
    have hunion_le:(SB ∪ SC).card ≤ 7:=by
      calc (SB ∪ SC).card ≤ (univ:Finset (Fin 7)).card:=card_le_card (subset_univ _)
        _=7:=by simp
    have hadd:=card_union_add_card_inter SB SC
    omega
  by_cases hA7:SA.card=7
  ·
    have hallA:∀ u:Fin 7,∃ v:Fin 7,relA u v:=by
      have heq:SA=univ:=eq_of_subset_of_card_le (subset_univ _) (by simp [hA7])
      intro u
      have hm:u∈SA:=heq ▸ mem_univ u
      exact (mem_filter.mp hm).2
    let nextA:Fin 7 → Fin 7:=fun u=>(hallA u).choose
    have hnextA (u:Fin 7):a u^2=a (nextA u):=(hallA u).choose_spec
    have hnextA_inj:Function.Injective nextA:=fun u₁ u₂ h =>
      ha (hpow2_inj ((hnextA u₁).trans ((congrArg a h).trans (hnextA u₂).symm)))
    have hiter (u:Fin 7) (k:ℕ):a (nextA^[k] u)=a u^(2^k):=by
      induction k with
      | zero=>simp
      | succ k ih =>
        rw [Function.iterate_succ_apply',← hnextA,ih,← pow_mul,← pow_succ]
    have hno_cyc (k:ℕ) (hk1:1 ≤ k) (hk6:k ≤ 6):nextA^[k] 0≠0:=by
      intro h
      have hp:a 0^(2^k)=a 0^1:=by
        rw [← hiter 0 k,h,pow_one]
      have hmem_s:(if 2^k < 1 then 1 - 2^k else 2^k - 1)∈smallRelList7:=by
        interval_cases k <;> decide
      exact hkill_pow 0 hmem_s hp
    have horb_inj:Function.Injective (fun k:Fin 7=>nextA^[k.val] 0):=by
      intro i j hij
      dsimp only at hij
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exfalso
        have hdiff:nextA^[j.val - i.val] 0=0:=by
          apply hnextA_inj.iterate i.val
          rw [← Function.iterate_add_apply,Nat.add_sub_of_le hlt.le,hij]
        exact hno_cyc (j.val - i.val) (by omega) (by omega) hdiff
      · exact Fin.ext heq
      · exfalso
        have hdiff:nextA^[i.val - j.val] 0=0:=by
          apply hnextA_inj.iterate j.val
          rw [← Function.iterate_add_apply,Nat.add_sub_of_le hgt.le,hij.symm]
        exact hno_cyc (i.val - j.val) (by omega) (by omega) hdiff
    have horb_surj:Function.Surjective (fun k:Fin 7=>nextA^[k.val] 0) :=
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨horb_inj,rfl⟩).2
    have hcyc7:nextA^[7] 0=0:=by
      obtain ⟨k,hk⟩:=horb_surj (nextA^[7] 0)
      dsimp only at hk
      by_cases hk0:k.val=0
      · simpa [hk0] using hk.symm
      · exfalso
        have hdiff:nextA^[7 - k.val] 0=0:=by
          apply hnextA_inj.iterate k.val
          rw [← Function.iterate_add_apply,Nat.add_sub_of_le (by omega),hk]
        exact hno_cyc (7 - k.val) (by omega) (by omega) hdiff
    have hd127_dvd:d ∣ 127:=by
      have hp:a 0^128=a 0^1:=by
        have:=hiter 0 7;rw [hcyc7] at this;simpa using this.symm
      have hm:=pow_eq_pow_iff_modEq.mp hp
      exact hm.symm.dvd'
    have hd127:d=127 :=
      mod127_dvd_eq ⟨d,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd127_dvd)⟩ hbig hd127_dvd
    have hSB0:SB=∅:=by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      obtain ⟨v,hv⟩:=(mem_filter.mp hu).2
      obtain ⟨i,hi⟩:=horb_surj u
      obtain ⟨j,hj⟩:=horb_surj v
      dsimp only at hi hj
      rw [← hi,← hj] at hv
      change a (nextA^[i.val] 0)^3=a (nextA^[j.val] 0) at hv
      rw [hiter 0 i.val,hiter 0 j.val,← pow_mul,Nat.mul_comm] at hv
      have hm:=pow_eq_pow_iff_modEq.mp hv
      rw [show orderOf (a 0)=127 from hd127] at hm
      exact mod127_no_B i j hm
    have hSC0:SC=∅:=by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      obtain ⟨v,hv⟩:=(mem_filter.mp hu).2
      obtain ⟨i,hi⟩:=horb_surj u
      obtain ⟨j,hj⟩:=horb_surj v
      dsimp only at hi hj
      rw [← hi,← hj] at hv
      change a (nextA^[i.val] 0)^3=a (nextA^[j.val] 0)^2 at hv
      rw [hiter 0 i.val,hiter 0 j.val,← pow_mul,← pow_mul,Nat.mul_comm (2^i.val) 3,
        Nat.mul_comm (2^j.val) 2] at hv
      have hm:=pow_eq_pow_iff_modEq.mp hv
      rw [show orderOf (a 0)=127 from hd127] at hm
      exact mod127_no_C i j hm
    rw [hSB0,hSC0,card_empty];omega
  have hA56:SA.card=6∨SA.card=5:=by omega
  let prevA (u:Fin 7):Option (Fin 7) :=
    if h:∃ w,relA w u then some h.choose else none
  have hprev_some (u w:Fin 7) (h:prevA u=some w):relA w u:=by
    dsimp only [prevA] at h
    by_cases hex:∃ z,relA z u
    · rw [dif_pos hex] at h
      have heq:=Option.some.inj h;rw [← heq];exact hex.choose_spec
    · rw [dif_neg hex] at h;cases h
  have hprev_none (u:Fin 7) (h:prevA u=none):∀ w,¬ relA w u:=by
    dsimp only [prevA] at h
    by_cases hex:∃ z,relA z u
    · rw [dif_pos hex] at h;cases h
    · intro w hw;exact hex ⟨w,hw⟩
  have hprev_unique (u w:Fin 7) (hw:relA w u):prevA u=some w:=by
    have hex:∃ z,relA z u:=⟨w,hw⟩
    dsimp only [prevA];rw [dif_pos hex]
    exact congrArg Option.some (ha (hpow2_inj (hex.choose_spec.trans hw.symm)))
  let Starts:Finset (Fin 7):=univ.filter fun u=>prevA u=none
  have hIn_card:(univ.filter fun u:Fin 7=>∃ w,relA w u).card=SA.card:=by
    refine Finset.card_bij (fun u hu=>(mem_filter.mp hu).2.choose) ?_ ?_ ?_
    · intro u hu;exact mem_filter.mpr ⟨mem_univ _,u,(mem_filter.mp hu).2.choose_spec⟩
    · intro u₁ hu₁ u₂ hu₂ h
      have h1:=(mem_filter.mp hu₁).2.choose_spec
      have h2:=(mem_filter.mp hu₂).2.choose_spec
      rw [h] at h1;exact ha (h1.symm.trans h2)
    · intro w hw
      obtain ⟨u,hu⟩:=(mem_filter.mp hw).2
      have hm:u∈univ.filter fun z:Fin 7=>∃ w,relA w z:=mem_filter.mpr ⟨mem_univ _,w,hu⟩
      refine ⟨u,hm,?_⟩
      have hs:=(mem_filter.mp hm).2.choose_spec
      exact ha (hpow2_inj (hs.trans hu.symm))
  have hStarts_card:Starts.card=7 - SA.card:=by
    have hdisj:Disjoint Starts (univ.filter fun u:Fin 7=>∃ w,relA w u):=by
      rw [Finset.disjoint_left];intro u h1 h2
      obtain ⟨w,hw⟩:=(mem_filter.mp h2).2
      exact hprev_none u (mem_filter.mp h1).2 w hw
    have hunion:Starts ∪ (univ.filter fun u:Fin 7=>∃ w,relA w u)=univ:=by
      ext u;simp only [Starts,mem_union,mem_filter,mem_univ,true_and,iff_true]
      by_cases h:∃ w,relA w u
      · exact Or.inr h
      · left;dsimp only [prevA];rw [dif_neg h]
    have hsum:=card_union_of_disjoint hdisj
    rw [hunion,card_univ,Fintype.card_fin,hIn_card] at hsum
    omega
  let back:ℕ → Fin 7 → Fin 7:=iterPrev prevA
  have hback_pow (u:Fin 7):∀ k,(∀ j < k,prevA (back j u)≠none) →
      a u=a (back k u)^(2^k):=by
    intro k hk
    induction k with
    | zero=>simp [back,iterPrev]
    | succ k ih =>
      have hk':=ih (fun j hj=>hk j (by omega))
      have hne:=hk k (Nat.lt_succ_self k)
      cases hp:prevA (back k u) with
      | none=>exact (hne hp).elim
      | some w =>
        have hrel:a w^2=a (back k u):=hprev_some _ _ hp
        have hstep:back (k+1) u=w:=by simp only [back,iterPrev,hp]
        rw [hstep,hk',← hrel,← pow_mul,Nat.mul_comm 2 (2^k),← pow_succ]
  have hback_reach (u:Fin 7):∃ k,k < 7∧prevA (back k u)=none:=by
    by_contra hno
    push Not at hno
    have hpow_all (k:ℕ) (hk:k ≤ 7):a u=a (back k u)^(2^k) :=
      hback_pow u k (fun j hj=>hno j (by omega))
    have hno_eq_le6:∀ i j:ℕ,i < j → j ≤ 7 → j - i ≤ 6 → back i u≠back j u:=by
      intro i j hij hj7 hdiff heq
      have h1:(a (back i u)^1)^(2^i)=(a (back i u)^(2^(j - i)))^(2^i):=by
        rw [pow_one,← pow_mul,← pow_add,Nat.sub_add_cancel hij.le,← hpow_all i (by omega),
          hpow_all j hj7,heq]
      have h2:a (back i u)^1=a (back i u)^(2^(j - i)):=hpow2k_inj i h1
      have hmem_s:(if 1 < 2^(j - i) then 2^(j - i) - 1 else 1 - 2^(j - i))∈smallRelList7:=by
        set t:=j - i
        have ht1:1 ≤ t:=by omega
        have ht6:t ≤ 6:=by omega
        interval_cases t <;> decide
      exact hkill_pow (back i u) hmem_s h2
    have hinj7:Function.Injective (fun k:Fin 7=>back k.val u):=by
      intro i j hij
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact (hno_eq_le6 i.val j.val hlt (by omega) (by omega) hij).elim
      · exact Fin.ext heq
      · exact (hno_eq_le6 j.val i.val hgt (by omega) (by omega) hij.symm).elim
    have hsurj7:Function.Surjective (fun k:Fin 7=>back k.val u) :=
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj7,rfl⟩).2
    have hStarts_empty:Starts=∅:=by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro s hs
      obtain ⟨k,hk⟩:=hsurj7 s
      dsimp only at hk
      rw [← hk] at hs
      exact hno k.val k.isLt (mem_filter.mp hs).2
    rw [hStarts_empty,card_empty] at hStarts_card
    omega
  let off (u:Fin 7):ℕ:=Nat.find (hback_reach u)
  let comp (u:Fin 7):Fin 7:=back (off u) u
  have hoff_lt (u:Fin 7):off u < 7:=(Nat.find_spec (hback_reach u)).1
  have hcomp_mem (u:Fin 7):comp u∈Starts :=
    mem_filter.mpr ⟨mem_univ _,(Nat.find_spec (hback_reach u)).2⟩
  have hoff_min (u:Fin 7) (j:ℕ) (hj:j < off u):prevA (back j u)≠none:=by
    intro h
    exact Nat.find_min (hback_reach u) hj ⟨by have:=hoff_lt u;omega,h⟩
  have ha_comp_off (u:Fin 7):a u=a (comp u)^(2^(off u)) :=
    hback_pow u (off u) (hoff_min u)
  have hback_prev (u w:Fin 7) (hp:prevA u=some w):∀ k,back (k+1) u=back k w:=by
    intro k;induction k with
    | zero=>simp only [back,iterPrev,hp]
    | succ k ih =>
      change (match prevA (back (k+1) u) with | some z=>z | none=>back (k+1) u) =
        (match prevA (back k w) with | some z=>z | none=>back k w)
      rw [ih]
  have hoff_prev (u w:Fin 7) (hp:prevA u=some w):off u=off w+1∧comp u=comp w:=by
    have h1:off u ≤ off w+1:=by
      apply Nat.find_le
      refine ⟨?_,?_⟩
      · by_contra hge
        have hlt_w:=hoff_lt w
        have heq6:off w=6:=by omega
        have hpow_w (j:ℕ) (hj:j ≤ 6):a w=a (back j w)^(2^j) :=
          hback_pow w j (fun i hi=>hoff_min w i (by omega))
        have hpow_u (j:ℕ) (hj:j ≤ 7):a u=a (back j u)^(2^j):=by
          cases j with
          | zero=>simp [back,iterPrev]
          | succ j =>
            rw [hback_prev u w hp j,← hprev_some u w hp,hpow_w j (by omega),← pow_mul,← pow_succ]
        have hdistinct:∀ i j:ℕ,i < j → j ≤ 7 → back i u≠back j u:=by
          intro i j hij hj7 heq
          have he:(a (back i u)^1)^(2^i)=(a (back i u)^(2^(j - i)))^(2^i):=by
            rw [pow_one,← pow_mul,← pow_add,Nat.sub_add_cancel hij.le,← hpow_u i (by omega),
              hpow_u j hj7,heq]
          have h2:a (back i u)^1=a (back i u)^(2^(j - i)):=hpow2k_inj i he
          by_cases hle6:j - i ≤ 6
          · have hmem_s:(if 1 < 2^(j - i) then 2^(j - i) - 1 else 1 - 2^(j - i))∈smallRelList7:=by
              set t:=j - i
              have ht1:1 ≤ t:=by omega
              have ht6:t ≤ 6:=by omega
              interval_cases t <;> decide
            exact hkill_pow (back i u) hmem_s h2
          · have hi0:i=0:=by omega
            have hj7':j=7:=by omega
            subst hi0 hj7'
            have:back 7 u=back 6 w:=hback_prev u w hp 6
            rw [← heq] at this
            change u=back 6 w at this
            have hnone_u:prevA u=none:=by
              rw [this,← heq6];exact (Nat.find_spec (hback_reach w)).2
            rw [hp] at hnone_u;cases hnone_u
        obtain ⟨i,j,hij,heq⟩:=Fintype.exists_ne_map_eq_of_card_lt
          (fun k:Fin 8=>back k.val u) (by simp)
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact hdistinct i.val j.val hlt (by omega) heq
        · exact hdistinct j.val i.val hgt (by omega) heq.symm
      · rw [hback_prev u w hp (off w)];exact (Nat.find_spec (hback_reach w)).2
    have h2:off w+1 ≤ off u:=by
      have hpos:0 < off u:=by
        by_contra h0
        have hz:off u=0:=by omega
        have hn:prevA (back (off u) u)=none:=(Nat.find_spec (hback_reach u)).2
        rw [hz] at hn
        change prevA u=none at hn
        rw [hp] at hn;cases hn
      have hle:off w ≤ off u - 1:=by
        apply Nat.find_le
        refine ⟨by have:=hoff_lt u;omega,?_⟩
        have hspec:prevA (back (off u) u)=none:=(Nat.find_spec (hback_reach u)).2
        rw [← Nat.sub_add_cancel hpos,hback_prev u w hp (off u - 1)] at hspec
        exact hspec
      omega
    have heq_off:off u=off w+1:=le_antisymm h1 h2
    refine ⟨heq_off,?_⟩
    change back (off u) u=back (off w) w
    rw [heq_off,hback_prev u w hp (off w)]
  have hcomp_off_inj:∀ u v:Fin 7,comp u=comp v → off u=off v → u=v:=fun u v hc ho =>
    ha (by rw [ha_comp_off u,ha_comp_off v,hc,ho])
  let Comp (s:Fin 7):Finset (Fin 7):=univ.filter fun u=>comp u=s
  have hComp_off_lt (s:Fin 7) (u:Fin 7) (hu:u∈Comp s):off u < (Comp s).card:=by
    have hdown:∀ k ≤ off u,∃ z∈Comp s,off z=k:=by
      intro k hk
      have hstep_ex:∀ m,m ≤ off u → ∃ z∈Comp s,off z=off u - m:=by
        intro m;induction m with
        | zero=>intro _;exact ⟨u,hu,by omega⟩
        | succ m ih =>
          intro hm
          obtain ⟨z,hz,hoz⟩:=ih (by omega)
          have hpos:0 < off z:=by omega
          have hne:prevA z≠none:=hoff_min z 0 hpos
          cases hp:prevA z with
          | none=>exact (hne hp).elim
          | some w =>
            obtain ⟨ho_eq,hc_eq⟩:=hoff_prev z w hp
            refine ⟨w,mem_filter.mpr ⟨mem_univ _,hc_eq.symm.trans (mem_filter.mp hz).2⟩,by omega⟩
      obtain ⟨z,hz,hoz⟩:=hstep_ex (off u - k) (by omega)
      exact ⟨z,hz,by omega⟩
    have hsub:Finset.range (off u+1)⊆(Comp s).image off:=by
      intro k hk
      obtain ⟨z,hz,rfl⟩:=hdown k (by rw [Finset.mem_range] at hk;omega)
      exact mem_image_of_mem off hz
    have hcard:=card_le_card hsub
    rw [card_range] at hcard
    have himg:((Comp s).image off).card ≤ (Comp s).card:=card_image_le
    omega
  have hComp_off_surj (s:Fin 7) (k:ℕ) (hk:k < (Comp s).card) :
      ∃ u∈Comp s,off u=k:=by
    have hsub:(Comp s).image off⊆Finset.range (Comp s).card:=by
      intro m hm
      obtain ⟨u,hu,rfl⟩:=mem_image.mp hm
      exact Finset.mem_range.mpr (hComp_off_lt s u hu)
    have hcard_eq:((Comp s).image off).card=(Comp s).card:=by
      refine card_image_of_injOn fun u₁ hu₁ u₂ hu₂ heq =>
        hcomp_off_inj u₁ u₂
          ((mem_filter.mp (Finset.mem_coe.mp hu₁)).2.trans (mem_filter.mp (Finset.mem_coe.mp hu₂)).2.symm) heq
    have heq:=eq_of_subset_of_card_le hsub (by rw [card_range,hcard_eq])
    have hmem:k∈(Comp s).image off:=by rw [heq];exact Finset.mem_range.mpr hk
    exact mem_image.mp hmem
  have hsame_B (u w:Fin 7) (hc:comp u=comp w) (hB:relB u w) :
      (off u=0∧off w=6)∨(off u=6∧off w=0):=by
    have hku:=hoff_lt u;have hkw:=hoff_lt w
    have hp:a (comp u)^(3 * 2^(off u))=a (comp u)^(2^(off w)):=by
      have h1:a u^3=a w:=hB
      rw [ha_comp_off u,ha_comp_off w,← hc,← pow_mul,Nat.mul_comm] at h1
      exact h1
    by_cases hle:off u ≤ off w
    · have hp':(a (comp u)^3)^(2^(off u)) =
          (a (comp u)^(2^(off w - off u)))^(2^(off u)):=by
        rw [← pow_mul,← pow_mul,← pow_add,Nat.sub_add_cancel hle];exact hp
      have h2:a (comp u)^3=a (comp u)^(2^(off w - off u)):=hpow2k_inj (off u) hp'
      by_cases h5:off w - off u ≤ 5
      · exfalso
        have hmem_s:(if 3 < 2^(off w - off u) then 2^(off w - off u) - 3
            else 3 - 2^(off w - off u))∈smallRelList7:=by
          set t:=off w - off u
          have ht5:t ≤ 5:=by omega
          interval_cases t <;> decide
        exact hkill_pow (comp u) hmem_s h2
      · left;omega
    · have hlt:off w < off u:=by omega
      have hp':(a (comp u)^(3 * 2^(off u - off w)))^(2^(off w)) =
          (a (comp u)^1)^(2^(off w)):=by
        rw [pow_one,← pow_mul,Nat.mul_assoc,← pow_add,Nat.sub_add_cancel hlt.le];exact hp
      have h2:a (comp u)^(3 * 2^(off u - off w))=a (comp u)^1:=hpow2k_inj (off w) hp'
      by_cases h5:off u - off w ≤ 5
      · exfalso
        have hmem_s:(if 3 * 2^(off u - off w) < 1 then 1 - 3 * 2^(off u - off w)
            else 3 * 2^(off u - off w) - 1)∈smallRelList7:=by
          set t:=off u - off w
          have ht1:1 ≤ t:=by omega
          have ht5:t ≤ 5:=by omega
          interval_cases t <;> decide
        exact hkill_pow (comp u) hmem_s h2
      · right;omega
  have hsame_C (u w:Fin 7) (hc:comp u=comp w) (hC:relC u w) :
      (off u=0∧off w=5)∨(off u=1∧off w=6):=by
    have hku:=hoff_lt u;have hkw:=hoff_lt w
    have hp:a (comp u)^(3 * 2^(off u))=a (comp u)^(2^(off w+1)):=by
      have h1:a u^3=a w^2:=hC
      rw [ha_comp_off u,ha_comp_off w,← hc,← pow_mul,← pow_mul,Nat.mul_comm (2^off u) 3,
        ← pow_succ] at h1
      exact h1
    by_cases hle:off u ≤ off w+1
    · have hp':(a (comp u)^3)^(2^(off u)) =
          (a (comp u)^(2^(off w+1 - off u)))^(2^(off u)):=by
        rw [← pow_mul,← pow_mul,← pow_add,Nat.sub_add_cancel hle];exact hp
      have h2:a (comp u)^3=a (comp u)^(2^(off w+1 - off u)):=hpow2k_inj (off u) hp'
      by_cases h6:off w+1 - off u=6
      · omega
      · exfalso
        have hmem_s:(if 3 < 2^(off w+1 - off u) then 2^(off w+1 - off u) - 3
            else 3 - 2^(off w+1 - off u))∈smallRelList7:=by
          set t:=off w+1 - off u
          have ht7:t ≤ 7:=by omega
          interval_cases t <;> first | omega | decide
        exact hkill_pow (comp u) hmem_s h2
    · exfalso
      have hlt:off w+1 < off u:=by omega
      have hp':(a (comp u)^(3 * 2^(off u - (off w+1))))^(2^(off w+1)) =
          (a (comp u)^1)^(2^(off w+1)):=by
        rw [pow_one,← pow_mul,Nat.mul_assoc,← pow_add,Nat.sub_add_cancel hlt.le];exact hp
      have h2:a (comp u)^(3 * 2^(off u - (off w+1)))=a (comp u)^1 :=
        hpow2k_inj (off w+1) hp'
      have hmem_s:(if 3 * 2^(off u - (off w+1)) < 1 then 1 - 3 * 2^(off u - (off w+1))
          else 3 * 2^(off u - (off w+1)) - 1)∈smallRelList7:=by
        set t:=off u - (off w+1)
        have ht1:1 ≤ t:=by omega
        have ht5:t ≤ 5:=by omega
        interval_cases t <;> decide
      exact hkill_pow (comp u) hmem_s h2
  rcases hA56 with hA6 | hA5
  ·
    have hS1:Starts.card=1:=by omega
    obtain ⟨s0,hs0_eq⟩:=Finset.card_eq_one.mp hS1
    have hcomp_all (u:Fin 7):comp u=s0:=by
      have hm:=hcomp_mem u;rw [hs0_eq,mem_singleton] at hm;exact hm
    have hSB_le2:SB.card ≤ 2:=by
      have hsub:SB.image off⊆{0,6}:=by
        intro k hk
        obtain ⟨u,hu,rfl⟩:=mem_image.mp hk
        obtain ⟨w,hw⟩:=(mem_filter.mp hu).2
        rcases hsame_B u w ((hcomp_all u).trans (hcomp_all w).symm) hw with ⟨h0,_⟩ | ⟨h6,_⟩
        · simp [h0]
        · simp [h6]
      have hinj:(SB:Set (Fin 7)).InjOn off:=fun u₁ _ u₂ _ heq =>
        hcomp_off_inj u₁ u₂ ((hcomp_all u₁).trans (hcomp_all u₂).symm) heq
      rw [← card_image_of_injOn hinj]
      exact (card_le_card hsub).trans card_le_two
    have hSC_le2:SC.card ≤ 2:=by
      have hsub:SC.image off⊆{0,1}:=by
        intro k hk
        obtain ⟨u,hu,rfl⟩:=mem_image.mp hk
        obtain ⟨w,hw⟩:=(mem_filter.mp hu).2
        rcases hsame_C u w ((hcomp_all u).trans (hcomp_all w).symm) hw with ⟨h0,_⟩ | ⟨h1,_⟩
        · simp [h0]
        · simp [h1]
      have hinj:(SC:Set (Fin 7)).InjOn off:=fun u₁ _ u₂ _ heq =>
        hcomp_off_inj u₁ u₂ ((hcomp_all u₁).trans (hcomp_all u₂).symm) heq
      rw [← card_image_of_injOn hinj]
      exact (card_le_card hsub).trans card_le_two
    omega
  ·
    have hS2:Starts.card=2:=by omega
    obtain ⟨t0,t1,htne,hteq⟩:=Finset.card_eq_two.mp hS2
    have horder:∃ s0 s1:Fin 7,s0≠s1∧Starts={s0,s1}∧(Comp s1).card ≤ (Comp s0).card:=by
      by_cases hle:(Comp t1).card ≤ (Comp t0).card
      · exact ⟨t0,t1,htne,hteq,hle⟩
      · exact ⟨t1,t0,htne.symm,by rw [hteq,Finset.pair_comm],by omega⟩
    obtain ⟨s0,s1,hsne,hSeq,hle_comp⟩:=horder
    let C0:=Comp s0
    let C1:=Comp s1
    have hle_C:C1.card ≤ C0.card:=hle_comp
    have hC0_off_lt (u:Fin 7) (hu:u∈C0):off u < C0.card:=hComp_off_lt s0 u hu
    have hC1_off_lt (u:Fin 7) (hu:u∈C1):off u < C1.card:=hComp_off_lt s1 u hu
    have hC0_off_surj (k:ℕ) (hk:k < C0.card):∃ u∈C0,off u=k:=hComp_off_surj s0 k hk
    have hC1_off_surj (k:ℕ) (hk:k < C1.card):∃ u∈C1,off u=k:=hComp_off_surj s1 k hk
    have hC_disj:Disjoint C0 C1:=by
      rw [Finset.disjoint_left];intro u h0 h1
      exact hsne ((mem_filter.mp h0).2.symm.trans (mem_filter.mp h1).2)
    have hC_union:C0 ∪ C1=univ:=by
      ext u;simp only [C0,C1,Comp,mem_union,mem_filter,mem_univ,true_and,iff_true]
      have hm:=hcomp_mem u;rw [hSeq,mem_insert,mem_singleton] at hm;exact hm
    have hC_sum:C0.card+C1.card=7:=by
      rw [← card_union_of_disjoint hC_disj,hC_union,card_univ,Fintype.card_fin]
    have hC0_pos:1 ≤ C0.card:=by
      have hm:s0∈C0:=mem_filter.mpr ⟨mem_univ _,by
        have h0:off s0=0:=Nat.eq_zero_of_le_zero (Nat.find_le ⟨by decide,
          (mem_filter.mp (by rw [hSeq];simp:s0∈Starts)).2⟩)
        change back (off s0) s0=s0;rw [h0];rfl⟩
      exact Finset.card_pos.mpr ⟨s0,hm⟩
    have hC1_pos:1 ≤ C1.card:=by
      have hm:s1∈C1:=mem_filter.mpr ⟨mem_univ _,by
        have h0:off s1=0:=Nat.eq_zero_of_le_zero (Nat.find_le ⟨by decide,
          (mem_filter.mp (by rw [hSeq];simp:s1∈Starts)).2⟩)
        change back (off s1) s1=s1;rw [h0];rfl⟩
      exact Finset.card_pos.mpr ⟨s1,hm⟩
    have hoff_le5 (u:Fin 7):off u ≤ 5:=by
      have hm:u∈C0 ∪ C1:=by rw [hC_union];exact mem_univ u
      rcases mem_union.mp hm with h0 | h1
      · have:=hC0_off_lt u h0;omega
      · have:=hC1_off_lt u h1;omega
    have hB_cross (u w:Fin 7) (hB:relB u w):comp u≠comp w:=by
      intro hc
      rcases hsame_B u w hc hB with ⟨_,h6⟩ | ⟨h6,_⟩
      · have:=hoff_le5 w;omega
      · have:=hoff_le5 u;omega
    have hSB_C0_le:(SB ∩ C0).card ≤ C1.card:=by
      have hex (u:Fin 7) (hu:u∈SB ∩ C0):∃ w∈C1,relB u w:=by
        obtain ⟨huB,hu0⟩:=mem_inter.mp hu
        obtain ⟨w,hw⟩:=(mem_filter.mp huB).2
        have hne:=hB_cross u w hw
        have hmw:w∈C0 ∪ C1:=by rw [hC_union];exact mem_univ w
        rcases mem_union.mp hmw with hw0 | hw1
        · exact (hne ((mem_filter.mp hu0).2.trans (mem_filter.mp hw0).2.symm)).elim
        · exact ⟨w,hw1,hw⟩
      refine Finset.card_le_card_of_injOn
        (fun u=>if h:u∈SB ∩ C0 then (hex u h).choose else 0) ?_ ?_
      · intro u hu
        have hu':u∈SB ∩ C0:=Finset.mem_coe.mp hu
        simp only [Finset.mem_coe,dif_pos hu'];exact (hex u hu').choose_spec.1
      · intro u₁ hu₁ u₂ hu₂ heq
        have hu₁':u₁∈SB ∩ C0:=Finset.mem_coe.mp hu₁
        have hu₂':u₂∈SB ∩ C0:=Finset.mem_coe.mp hu₂
        simp only [dif_pos hu₁',dif_pos hu₂'] at heq
        have h1:a u₁^3=a (hex u₁ hu₁').choose:=(hex u₁ hu₁').choose_spec.2
        have h2:a u₂^3=a (hex u₂ hu₂').choose:=(hex u₂ hu₂').choose_spec.2
        rw [heq] at h1
        exact ha (hpow3_inj (h1.trans h2.symm))
    have hSB_C1_le:(SB ∩ C1).card ≤ C1.card:=card_le_card Finset.inter_subset_right
    have hSB_split:SB.card=(SB ∩ C0).card+(SB ∩ C1).card:=by
      rw [← card_union_of_disjoint (hC_disj.mono Finset.inter_subset_right Finset.inter_subset_right),
        ← Finset.inter_union_distrib_left,hC_union,Finset.inter_univ]
    let SC_cross0:Finset (Fin 7):=C0.filter fun u=>∃ w∈C1,relC u w
    have hSC_cross0_le:SC_cross0.card ≤ C1.card:=by
      have hex (u:Fin 7) (hu:u∈SC_cross0):∃ w∈C1,relC u w:=(mem_filter.mp hu).2
      refine Finset.card_le_card_of_injOn
        (fun u=>if h:u∈SC_cross0 then (hex u h).choose else 0) ?_ ?_
      · intro u hu
        have hu':u∈SC_cross0:=Finset.mem_coe.mp hu
        simp only [Finset.mem_coe,dif_pos hu'];exact (hex u hu').choose_spec.1
      · intro u₁ hu₁ u₂ hu₂ heq
        have hu₁':u₁∈SC_cross0:=Finset.mem_coe.mp hu₁
        have hu₂':u₂∈SC_cross0:=Finset.mem_coe.mp hu₂
        simp only [dif_pos hu₁',dif_pos hu₂'] at heq
        have h1:a u₁^3=a (hex u₁ hu₁').choose^2:=(hex u₁ hu₁').choose_spec.2
        have h2:a u₂^3=a (hex u₂ hu₂').choose^2:=(hex u₂ hu₂').choose_spec.2
        rw [heq] at h1
        exact ha (hpow3_inj (h1.trans h2.symm))
    have hSC_C1_le:(SC ∩ C1).card ≤ C1.card:=card_le_card Finset.inter_subset_right
    have hSC_split:SC.card=(SC ∩ C0).card+(SC ∩ C1).card:=by
      rw [← card_union_of_disjoint (hC_disj.mono Finset.inter_subset_right Finset.inter_subset_right),
        ← Finset.inter_union_distrib_left,hC_union,Finset.inter_univ]
    rcases (show (C0.card=6∧C1.card=1)∨(C0.card=5∧C1.card=2) ∨
        (C0.card=4∧C1.card=3) by omega) with ⟨h6,h1⟩ | ⟨h5,h2⟩ | ⟨h4,h3⟩
    ·
      have hSC_C0_le:(SC ∩ C0).card ≤ SC_cross0.card+1:=by
        obtain ⟨u0,hu0,hou0⟩:=hC0_off_surj 0 (by omega)
        have hsub:SC ∩ C0⊆insert u0 SC_cross0:=by
          intro u hu
          obtain ⟨huC,hu0'⟩:=mem_inter.mp hu
          obtain ⟨w,hw⟩:=(mem_filter.mp huC).2
          have hmw:w∈C0 ∪ C1:=by rw [hC_union];exact mem_univ w
          rcases mem_union.mp hmw with hw0 | hw1
          · have hsame:=hsame_C u w ((mem_filter.mp hu0').2.trans (mem_filter.mp hw0).2.symm) hw
            have hwf:=hoff_le5 w
            have hou:off u=0:=by omega
            have heq:u=u0:=hcomp_off_inj u u0
              ((mem_filter.mp hu0').2.trans (mem_filter.mp hu0).2.symm) (hou.trans hou0.symm)
            exact mem_insert.mpr (Or.inl heq)
          · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hu0',w,hw1,hw⟩))
        exact (card_le_card hsub).trans (card_insert_le _ _)
      omega
    ·
      have hSC_C0_sub:SC ∩ C0⊆SC_cross0:=by
        intro u hu
        obtain ⟨huC,hu0⟩:=mem_inter.mp hu
        obtain ⟨w,hw⟩:=(mem_filter.mp huC).2
        have hmw:w∈C0 ∪ C1:=by rw [hC_union];exact mem_univ w
        rcases mem_union.mp hmw with hw0 | hw1
        · exfalso
          have hsame:=hsame_C u w ((mem_filter.mp hu0).2.trans (mem_filter.mp hw0).2.symm) hw
          have hwf:=hC0_off_lt w hw0
          omega
        · exact mem_filter.mpr ⟨hu0,w,hw1,hw⟩
      have:=card_le_card hSC_C0_sub
      omega
    ·
      have hC_cross (u w:Fin 7) (hC:relC u w):comp u≠comp w:=by
        intro hc
        have hsame:=hsame_C u w hc hC
        have hmw:w∈C0 ∪ C1:=by rw [hC_union];exact mem_univ w
        rcases mem_union.mp hmw with hw0 | hw1
        · have:=hC0_off_lt w hw0;omega
        · have:=hC1_off_lt w hw1;omega
      have hSC_C0_sub:SC ∩ C0⊆SC_cross0:=by
        intro u hu
        obtain ⟨huC,hu0⟩:=mem_inter.mp hu
        obtain ⟨w,hw⟩:=(mem_filter.mp huC).2
        have hmw:w∈C0 ∪ C1:=by rw [hC_union];exact mem_univ w
        rcases mem_union.mp hmw with hw0 | hw1
        · exact (hC_cross u w hw ((mem_filter.mp hu0).2.trans (mem_filter.mp hw0).2.symm)).elim
        · exact mem_filter.mpr ⟨hu0,w,hw1,hw⟩
      obtain ⟨v0,hv0,hov0⟩:=hC1_off_surj 0 (by omega)
      obtain ⟨v1,hv1,hov1⟩:=hC1_off_surj 1 (by omega)
      obtain ⟨v2,hv2,hov2⟩:=hC1_off_surj 2 (by omega)
      have hv0_eq:a v0=a s1:=by rw [ha_comp_off v0,(mem_filter.mp hv0).2,hov0];simp
      have hv1_eq:a v1=a s1^2:=by rw [ha_comp_off v1,(mem_filter.mp hv1).2,hov1];simp
      have hv2_eq:a v2=a s1^4:=by rw [ha_comp_off v2,(mem_filter.mp hv2).2,hov2];norm_num
      have hSB_le5:SB.card ≤ 5:=by
        by_contra h6
        have hB0:(SB ∩ C0).card=3:=by omega
        have hB1:(SB ∩ C1).card=3:=by omega
        have hex0 (u:Fin 7) (hu:u∈SB ∩ C0):∃ w∈C1,relB u w:=by
          obtain ⟨huB,hu0⟩:=mem_inter.mp hu
          obtain ⟨w,hw⟩:=(mem_filter.mp huB).2
          have hmw:w∈C0 ∪ C1:=by rw [hC_union];exact mem_univ w
          rcases mem_union.mp hmw with hw0 | hw1
          · exact (hB_cross u w hw ((mem_filter.mp hu0).2.trans (mem_filter.mp hw0).2.symm)).elim
          · exact ⟨w,hw1,hw⟩
        let fB:Fin 7 → Fin 7:=fun u=>if h:u∈SB ∩ C0 then (hex0 u h).choose else 0
        have hfB_mem:∀ u∈SB ∩ C0,fB u∈C1:=fun u hu=>by
          simp only [fB,dif_pos hu];exact (hex0 u hu).choose_spec.1
        have hfB_inj:((SB ∩ C0:Finset (Fin 7)):Set (Fin 7)).InjOn fB:=fun u₁ hu₁ u₂ hu₂ heq=>by
          have hu₁':u₁∈SB ∩ C0:=Finset.mem_coe.mp hu₁
          have hu₂':u₂∈SB ∩ C0:=Finset.mem_coe.mp hu₂
          simp only [fB,dif_pos hu₁',dif_pos hu₂'] at heq
          have h1:a u₁^3=a (hex0 u₁ hu₁').choose:=(hex0 u₁ hu₁').choose_spec.2
          have h2:a u₂^3=a (hex0 u₂ hu₂').choose:=(hex0 u₂ hu₂').choose_spec.2
          rw [heq] at h1;exact ha (hpow3_inj (h1.trans h2.symm))
        have hfB_img:(SB ∩ C0).image fB=C1:=by
          refine eq_of_subset_of_card_le ?_ ?_
          · intro w hw;obtain ⟨u,hu,rfl⟩:=mem_image.mp hw;exact hfB_mem u hu
          · rw [card_image_of_injOn hfB_inj,hB0,h3]
        have hhit (v:Fin 7) (hv:v∈C1):∃ u∈C0,relB u v:=by
          rw [← hfB_img] at hv
          obtain ⟨u,hu,rfl⟩:=mem_image.mp hv
          refine ⟨u,(mem_inter.mp hu).2,?_⟩
          simp only [fB,dif_pos hu];exact (hex0 u hu).choose_spec.2
        obtain ⟨u0,hu0,hBu0⟩:=hhit v0 hv0
        obtain ⟨u1,hu1,hBu1⟩:=hhit v1 hv1
        obtain ⟨u2,hu2,hBu2⟩:=hhit v2 hv2
        have hu01:relA u0 u1:=hpow3_inj (by
          change (a u0^2)^3=a u1^3
          rw [pow_right_comm,hBu0,hv0_eq,hBu1,hv1_eq])
        have hu12:relA u1 u2:=hpow3_inj (by
          change (a u1^2)^3=a u2^3
          rw [pow_right_comm,hBu1,hv1_eq,hBu2,hv2_eq,← pow_mul])
        have ho_u1:off u1=off u0+1:=(hoff_prev u1 u0 (hprev_unique u1 u0 hu01)).1
        have ho_u2:off u2=off u1+1:=(hoff_prev u2 u1 (hprev_unique u2 u1 hu12)).1
        have ho_u2_lt:off u2 < 4:=by have:=hC0_off_lt u2 hu2;omega
        have hC1_sub:C1⊆SB:=by
          have heq:SB ∩ C1=C1:=eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hB1,h3])
          intro v hv;rw [← heq] at hv;exact (mem_inter.mp hv).1
        have hout (v:Fin 7) (hv:v∈C1):∃ w∈C0,relB v w:=by
          obtain ⟨w,hw⟩:=(mem_filter.mp (hC1_sub hv)).2
          have hmw:w∈C0 ∪ C1:=by rw [hC_union];exact mem_univ w
          rcases mem_union.mp hmw with hw0 | hw1
          · exact ⟨w,hw0,hw⟩
          · exact (hB_cross v w hw ((mem_filter.mp hv).2.trans (mem_filter.mp hw1).2.symm)).elim
        obtain ⟨w0,hw0,hBw0⟩:=hout v0 hv0
        obtain ⟨w1,hw1,hBw1⟩:=hout v1 hv1
        obtain ⟨w2,hw2,hBw2⟩:=hout v2 hv2
        have hw01:relA w0 w1:=by
          change a w0^2=a w1
          rw [← hBw0,← hBw1,hv0_eq,hv1_eq,pow_right_comm]
        have hw12:relA w1 w2:=by
          change a w1^2=a w2
          rw [← hBw1,← hBw2,hv1_eq,hv2_eq,← pow_mul,← pow_mul,← pow_mul]
        have ho_w1:off w1=off w0+1:=(hoff_prev w1 w0 (hprev_unique w1 w0 hw01)).1
        have ho_w2:off w2=off w1+1:=(hoff_prev w2 w1 (hprev_unique w2 w1 hw12)).1
        have ho_w2_lt:off w2 < 4:=by have:=hC0_off_lt w2 hw2;omega
        have hrel_pow:a s0^(9 * 2^(off u0))=a s0^(2^(off w0)):=by
          have h1:a u0^3=a s1:=hBu0.trans hv0_eq
          have h2:a s1^3=a w0:=hv0_eq ▸ hBw0
          have h3':a u0^9=a w0:=by
            calc a u0^9=(a u0^3)^3:=by rw [← pow_mul]
              _=a s1^3:=by rw [h1]
              _=a w0:=h2
          rw [ha_comp_off u0,(mem_filter.mp hu0).2,← pow_mul,Nat.mul_comm (2^off u0) 9,
            ha_comp_off w0,(mem_filter.mp hw0).2] at h3'
          exact h3'
        have hmem_s:(if 9 * 2^(off u0) < 2^(off w0) then 2^(off w0) - 9 * 2^(off u0)
            else 9 * 2^(off u0) - 2^(off w0))∈smallRelList7:=by
          set ku:=off u0;set kw:=off w0
          have:ku ≤ 1:=by omega
          have:kw ≤ 1:=by omega
          interval_cases ku <;> interval_cases kw <;> decide
        exact hkill_pow s0 hmem_s hrel_pow
      have hSC_le5:SC.card ≤ 5:=by
        by_contra h6
        have hC0_le:=card_le_card hSC_C0_sub
        have hC0_eq:SC_cross0.card=3:=by omega
        have hC1_eq:(SC ∩ C1).card=3:=by omega
        have hex0 (u:Fin 7) (hu:u∈SC_cross0):∃ w∈C1,relC u w:=(mem_filter.mp hu).2
        let fC:Fin 7 → Fin 7:=fun u=>if h:u∈SC_cross0 then (hex0 u h).choose else 0
        have hfC_mem:∀ u∈SC_cross0,fC u∈C1:=fun u hu=>by
          simp only [fC,dif_pos hu];exact (hex0 u hu).choose_spec.1
        have hfC_inj:(SC_cross0:Set (Fin 7)).InjOn fC:=fun u₁ hu₁ u₂ hu₂ heq=>by
          have hu₁':u₁∈SC_cross0:=Finset.mem_coe.mp hu₁
          have hu₂':u₂∈SC_cross0:=Finset.mem_coe.mp hu₂
          simp only [fC,dif_pos hu₁',dif_pos hu₂'] at heq
          have h1:a u₁^3=a (hex0 u₁ hu₁').choose^2:=(hex0 u₁ hu₁').choose_spec.2
          have h2:a u₂^3=a (hex0 u₂ hu₂').choose^2:=(hex0 u₂ hu₂').choose_spec.2
          rw [heq] at h1;exact ha (hpow3_inj (h1.trans h2.symm))
        have hfC_img:SC_cross0.image fC=C1:=by
          refine eq_of_subset_of_card_le ?_ ?_
          · intro w hw;obtain ⟨u,hu,rfl⟩:=mem_image.mp hw;exact hfC_mem u hu
          · rw [card_image_of_injOn hfC_inj,hC0_eq,h3]
        have hhit (v:Fin 7) (hv:v∈C1):∃ u∈C0,relC u v:=by
          rw [← hfC_img] at hv
          obtain ⟨u,hu,rfl⟩:=mem_image.mp hv
          refine ⟨u,(mem_filter.mp hu).1,?_⟩
          simp only [fC,dif_pos hu];exact (hex0 u hu).choose_spec.2
        obtain ⟨u0,hu0,hCu0⟩:=hhit v0 hv0
        obtain ⟨u1,hu1,hCu1⟩:=hhit v1 hv1
        obtain ⟨u2,hu2,hCu2⟩:=hhit v2 hv2
        have hu01:relA u0 u1:=hpow3_inj (by
          change (a u0^2)^3=a u1^3
          rw [pow_right_comm,hCu0,hv0_eq,hCu1,hv1_eq,pow_right_comm])
        have hu12:relA u1 u2:=hpow3_inj (by
          change (a u1^2)^3=a u2^3
          rw [pow_right_comm,hCu1,hv1_eq,hCu2,hv2_eq,← pow_mul,← pow_mul,← pow_mul])
        have ho_u1:off u1=off u0+1:=(hoff_prev u1 u0 (hprev_unique u1 u0 hu01)).1
        have ho_u2:off u2=off u1+1:=(hoff_prev u2 u1 (hprev_unique u2 u1 hu12)).1
        have ho_u2_lt:off u2 < 4:=by have:=hC0_off_lt u2 hu2;omega
        have hC1_sub:C1⊆SC:=by
          have heq:SC ∩ C1=C1:=eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hC1_eq,h3])
          intro v hv;rw [← heq] at hv;exact (mem_inter.mp hv).1
        have hout (v:Fin 7) (hv:v∈C1):∃ w∈C0,relC v w:=by
          obtain ⟨w,hw⟩:=(mem_filter.mp (hC1_sub hv)).2
          have hmw:w∈C0 ∪ C1:=by rw [hC_union];exact mem_univ w
          rcases mem_union.mp hmw with hw0 | hw1
          · exact ⟨w,hw0,hw⟩
          · exact (hC_cross v w hw ((mem_filter.mp hv).2.trans (mem_filter.mp hw1).2.symm)).elim
        obtain ⟨w0,hw0,hCw0⟩:=hout v0 hv0
        obtain ⟨w1,hw1,hCw1⟩:=hout v1 hv1
        obtain ⟨w2,hw2,hCw2⟩:=hout v2 hv2
        have hw01:relA w0 w1:=hpow2_inj (by
          change (a w0^2)^2=a w1^2
          rw [← hCw0,← hCw1,hv0_eq,hv1_eq,pow_right_comm])
        have hw12:relA w1 w2:=hpow2_inj (by
          change (a w1^2)^2=a w2^2
          rw [← hCw1,← hCw2,hv1_eq,hv2_eq,← pow_mul,← pow_mul,← pow_mul])
        have ho_w1:off w1=off w0+1:=(hoff_prev w1 w0 (hprev_unique w1 w0 hw01)).1
        have ho_w2:off w2=off w1+1:=(hoff_prev w2 w1 (hprev_unique w2 w1 hw12)).1
        have ho_w2_lt:off w2 < 4:=by have:=hC0_off_lt w2 hw2;omega
        have hrel_pow:a s0^(9 * 2^(off u0))=a s0^(2^(off w0+2)):=by
          have h1:a u0^3=a s1^2:=by rw [hCu0,hv0_eq]
          have h2:a s1^3=a w0^2:=by rw [← hv0_eq,hCw0]
          have h3':a u0^9=a w0^4:=by
            calc a u0^9=(a u0^3)^3:=by rw [← pow_mul]
              _=(a s1^2)^3:=by rw [h1]
              _=(a s1^3)^2:=pow_right_comm ..
              _=(a w0^2)^2:=by rw [h2]
              _=a w0^4:=by rw [← pow_mul]
          rw [ha_comp_off u0,(mem_filter.mp hu0).2,← pow_mul,Nat.mul_comm (2^off u0) 9,
            ha_comp_off w0,(mem_filter.mp hw0).2,← pow_mul] at h3'
          have hexp:2^off w0 * 4=2^(off w0+2):=by
            rw [pow_add];norm_num
          rw [hexp] at h3'
          exact h3'
        have hmem_s:(if 9 * 2^(off u0) < 2^(off w0+2) then 2^(off w0+2) - 9 * 2^(off u0)
            else 9 * 2^(off u0) - 2^(off w0+2))∈smallRelList7:=by
          set ku:=off u0;set kw:=off w0
          have:ku ≤ 1:=by omega
          have:kw ≤ 1:=by omega
          interval_cases ku <;> interval_cases kw <;> decide
        exact hkill_pow s0 hmem_s hrel_pow
      omega
private theorem exists_perm_seven_single_class {G:Type*} [CommGroup G] [Finite G]
    (hsmall:∀ g:G,orderOf g∉Icc 2 8) (a:Fin 7 → G) (ha:Function.Injective a)
    (hclass:∀ i,zpowers (a i)=zpowers (a 0)) :
    ∃ σ:Equiv.Perm (Fin 7),Function.Injective (fun i:Fin 7=>a (σ i)^(i.val+1)):=by
  have hbase:a 0≠1:=by
    intro hx
    have hmem1:a 1∈zpowers (a 0):=(hclass 1) ▸ mem_zpowers (a 1)
    rw [hx,zpowers_one_eq_bot,mem_bot] at hmem1
    exact ha.ne (show (0:Fin 7)≠1 by decide) (hx.trans hmem1.symm)
  rcases order_cases_seven hsmall hbase with hsmall_ord | hbig
  · exact exists_perm_seven_small_order a ha hclass hsmall_ord
  · exact exists_perm_seven_large_order hsmall a ha hclass hbig
theorem main_H3:OMA.R_arxiv_1811_10503_R2_H1_R1.H3:=by
  intro G _ _ hsmall A hcard hblocked
  classical
  let e:Fin 7 ≃ A:=(Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  let a:Fin 7 → G:=fun i=>(e i).val
  have ha:Function.Injective a:=fun i j h=>e.injective (Subtype.ext h)
  have harange:Set.range a=(A:Set G):=by
    ext g
    constructor
    · rintro ⟨i,rfl⟩;exact (e i).property
    · intro hg;exact ⟨e.symm ⟨g,hg⟩,congrArg Subtype.val (e.apply_symm_apply ⟨g,hg⟩)⟩
  have hcomp:∀ i:Fin 7,∃ j:Fin 7,i≠j∧zpowers (a i)=zpowers (a j):=by
    intro i
    obtain ⟨x,hxA,hne,k,hk1,hk7,hpow⟩:=hblocked (a i) (e i).property
    let j:Fin 7:=e.symm ⟨x,hxA⟩
    have hj:a j=x:=congrArg Subtype.val (e.apply_symm_apply ⟨x,hxA⟩)
    refine ⟨j,fun h=>hne (hj.symm.trans (congrArg a h.symm)),?_⟩
    exact zpowers_eq_of_small_power_collision hsmall (n:=7) (by decide) (by decide)
      hk1 (by omega) (hj ▸ hpow)
  rcases partition_seven (fun i=>zpowers (a i)) hcomp with
    hall | ⟨τ,h01,h23,h34,h45,h56,hsep⟩ |
    ⟨τ,h01,h12,h34,h45,h56,hsep⟩ |
    ⟨τ,h01,h23,h45,h56,hsep02,hsep04,hsep24⟩
  ·
    obtain ⟨σ,hσ⟩:=exists_perm_seven_single_class hsmall a ha hall
    refine ⟨a ∘ σ,ha.comp σ.injective,?_,hσ⟩
    rw [Set.range_comp,σ.surjective.range_eq,Set.image_univ,harange]
  ·
    let x:=a (τ 0)
    let y:=a (τ 1)
    have hxy:x≠y:=(ha.comp τ.injective).ne (by decide)
    have hpair:=either_pair_orientation hsmall (n:=7) hxy (r:=1) (s:=7) (by decide) (by decide)
    let p1:G:=if x^1≠y^7 then x else y
    let p7:G:=if x^1≠y^7 then y else x
    have hp17:p1^1≠p7^7:=by
      by_cases h:x^1≠y^7
      · dsimp only [p1,p7];rw [if_pos h,if_pos h];exact h
      · dsimp only [p1,p7];rw [if_neg h,if_neg h];exact hpair.resolve_left h
    have hp_pair:(p1=x∧p7=y)∨(p1=y∧p7=x):=by
      dsimp [p1,p7];split_ifs <;> simp
    let a5:Fin 5 → G:=fun k=>a (τ ⟨k.val+2,by omega⟩)
    have ha5_inj:Function.Injective a5:=fun i j h=>by
      have:=congrArg Fin.val (τ.injective (ha h));dsimp at this;exact Fin.ext (by omega)
    have ha5_class (k:Fin 5):zpowers (a5 k)=zpowers (a5 0):=by
      fin_cases k
      · rfl
      · exact h23.symm
      · exact (h23.trans h34).symm
      · exact ((h23.trans h34).trans h45).symm
      · exact (((h23.trans h34).trans h45).trans h56).symm
    obtain ⟨σ5,hσ5⟩:=exists_perm_five_slots23456 hsmall a5 ha5_inj ha5_class
    let b:Fin 7 → G:=fun i =>
      if i.val=0 then p1
      else if h:i.val < 6 then a5 (σ5 ⟨i.val - 1,by omega⟩)
      else p7
    have hb_class (i:Fin 7) :
        (i.val=0∨i.val=6)∧zpowers (b i)=zpowers (a (τ 0)) ∨
        (1 ≤ i.val∧i.val ≤ 5)∧zpowers (b i)=zpowers (a (τ 2)):=by
      by_cases h0:i.val=0
      · left;refine ⟨Or.inl h0,?_⟩
        simp only [b,h0,↓reduceIte]
        rcases hp_pair with ⟨h1,_⟩ | ⟨h1,_⟩
        · rw [h1]
        · rw [h1];exact h01.symm
      · by_cases h6:i.val < 6
        · right;refine ⟨⟨by omega,by omega⟩,?_⟩
          simp only [b,h0,↓reduceIte,h6,↓reduceDIte]
          exact ha5_class _
        · left;refine ⟨Or.inr (by omega),?_⟩
          simp only [b,h0,↓reduceIte,h6,↓reduceDIte]
          rcases hp_pair with ⟨_,h2⟩ | ⟨_,h2⟩
          · rw [h2];exact h01.symm
          · rw [h2]
    have hb_inj:Function.Injective b:=by
      intro i j hij
      rcases hb_class i with ⟨hi,hci⟩ | ⟨hi,hci⟩ <;>
      rcases hb_class j with ⟨hj,hcj⟩ | ⟨hj,hcj⟩
      · rcases hi with hi | hi <;> rcases hj with hj | hj
        · exact Fin.ext (hi.trans hj.symm)
        · exfalso
          simp only [b,hi,hj,↓reduceIte,show ¬ (6=0) by decide,show ¬ (6 < 6) by decide,
            ↓reduceDIte] at hij
          rcases hp_pair with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw [h1,h2] at hij
          · exact hxy hij
          · exact hxy hij.symm
        · exfalso
          simp only [b,hi,hj,↓reduceIte,show ¬ (6=0) by decide,show ¬ (6 < 6) by decide,
            ↓reduceDIte] at hij
          rcases hp_pair with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw [h1,h2] at hij
          · exact hxy hij.symm
          · exact hxy hij
        · exact Fin.ext (hi.trans hj.symm)
      · exact (hsep (hci.symm.trans ((congrArg zpowers hij).trans hcj))).elim
      · exact (hsep (hcj.symm.trans ((congrArg zpowers hij.symm).trans hci))).elim
      · simp only [b,show ¬ (i.val=0) by omega,show ¬ (j.val=0) by omega,↓reduceIte,
          show i.val < 6 by omega,show j.val < 6 by omega,↓reduceDIte] at hij
        have heq:=congrArg Fin.val (σ5.injective (ha5_inj hij))
        dsimp at heq;exact Fin.ext (by omega)
    have hb_range:Set.range b=(A:Set G):=by
      have hr:Set.range (a ∘ τ)=(A:Set G):=by
        rw [Set.range_comp,τ.surjective.range_eq,Set.image_univ,harange]
      rw [← hr];ext g
      constructor
      · rintro ⟨i,rfl⟩
        by_cases h0:i.val=0
        · simp only [b,h0,↓reduceIte]
          rcases hp_pair with ⟨h1,_⟩ | ⟨h1,_⟩ <;> rw [h1]
          · exact ⟨0,rfl⟩
          · exact ⟨1,rfl⟩
        · by_cases h6:i.val < 6
          · simp only [b,h0,↓reduceIte,h6,↓reduceDIte]
            exact ⟨⟨(σ5 ⟨i.val - 1,by omega⟩).val+2,by omega⟩,rfl⟩
          · simp only [b,h0,↓reduceIte,h6,↓reduceDIte]
            rcases hp_pair with ⟨_,h2⟩ | ⟨_,h2⟩ <;> rw [h2]
            · exact ⟨1,rfl⟩
            · exact ⟨0,rfl⟩
      · rintro ⟨k,rfl⟩
        by_cases hk0:k=0
        · subst hk0
          rcases hp_pair with ⟨h1,_⟩ | ⟨_,h2⟩
          · exact ⟨0,by simp [b,h1,x]⟩
          · exact ⟨6,by simp [b,h2,x]⟩
        · by_cases hk1:k=1
          · subst hk1
            rcases hp_pair with ⟨_,h2⟩ | ⟨h1,_⟩
            · exact ⟨6,by simp [b,h2,y]⟩
            · exact ⟨0,by simp [b,h1,y]⟩
          · let j5:Fin 5:=⟨k.val - 2,by omega⟩
            let s5:Fin 5:=σ5.symm j5
            refine ⟨⟨s5.val+1,by omega⟩,?_⟩
            have hne0:¬ (s5.val+1=0):=by omega
            have hlt6:s5.val+1 < 6:=by omega
            simp only [b,hne0,↓reduceIte,hlt6,↓reduceDIte,Nat.add_sub_cancel,Fin.eta,
              s5,Equiv.apply_symm_apply,a5,j5,Function.comp_apply]
            congr 2;ext;dsimp;omega
    refine ⟨b,hb_inj,hb_range,?_⟩
    intro i j hij
    have hz:zpowers (b i)=zpowers (b j) :=
      zpowers_eq_of_small_power_collision hsmall (n:=7) (by omega) (by omega)
        (by omega) (by omega) hij
    rcases hb_class i with ⟨hi,hci⟩ | ⟨hi,hci⟩ <;>
    rcases hb_class j with ⟨hj,hcj⟩ | ⟨hj,hcj⟩
    · rcases hi with hi | hi <;> rcases hj with hj | hj
      · exact Fin.ext (hi.trans hj.symm)
      · exfalso
        simp only [b,hi,hj,↓reduceIte,show ¬ (6=0) by decide,show ¬ (6 < 6) by decide,
          ↓reduceDIte] at hij
        exact hp17 hij
      · exfalso
        simp only [b,hi,hj,↓reduceIte,show ¬ (6=0) by decide,show ¬ (6 < 6) by decide,
          ↓reduceDIte] at hij
        exact hp17 hij.symm
      · exact Fin.ext (hi.trans hj.symm)
    · exact (hsep (hci.symm.trans (hz.trans hcj))).elim
    · exact (hsep (hcj.symm.trans (hz.symm.trans hci))).elim
    · simp only [b,show ¬ (i.val=0) by omega,show ¬ (j.val=0) by omega,↓reduceIte,
        show i.val < 6 by omega,show j.val < 6 by omega,↓reduceDIte] at hij
      have h1:i.val+1=(i.val - 1)+2:=by omega
      have h2:j.val+1=(j.val - 1)+2:=by omega
      rw [h1,h2] at hij
      have heq:=congrArg Fin.val (hσ5 (a₁:=⟨i.val - 1,by omega⟩) (a₂:=⟨j.val - 1,by omega⟩) hij)
      dsimp at heq;exact Fin.ext (by omega)
  ·
    let a3:Fin 3 → G:=fun k=>a (τ ⟨k.val,by omega⟩)
    have ha3_inj:Function.Injective a3:=fun i j h=>by
      have:=congrArg Fin.val (τ.injective (ha h));dsimp at this;exact Fin.ext this
    have ha3_class (k:Fin 3):zpowers (a3 k)=zpowers (a3 0):=by
      fin_cases k
      · rfl
      · exact h01.symm
      · exact (h01.trans h12).symm
    obtain ⟨σ3,hσ3⟩:=exists_perm_three_slots123 hsmall a3 ha3_inj ha3_class
    let a4:Fin 4 → G:=fun k=>a (τ ⟨k.val+3,by omega⟩)
    have ha4_inj:Function.Injective a4:=fun i j h=>by
      have:=congrArg Fin.val (τ.injective (ha h));dsimp at this;exact Fin.ext (by omega)
    have ha4_class (k:Fin 4):zpowers (a4 k)=zpowers (a4 0):=by
      fin_cases k
      · rfl
      · exact h34.symm
      · exact (h34.trans h45).symm
      · exact ((h34.trans h45).trans h56).symm
    obtain ⟨σ4,hσ4⟩:=exists_perm_four_slots4567 hsmall a4 ha4_inj ha4_class
    let b:Fin 7 → G:=fun i =>
      if h:i.val < 3 then a3 (σ3 ⟨i.val,h⟩) else a4 (σ4 ⟨i.val - 3,by omega⟩)
    have hb_class (i:Fin 7) :
        (i.val < 3∧zpowers (b i)=zpowers (a (τ 0))) ∨
        (3 ≤ i.val∧zpowers (b i)=zpowers (a (τ 3))):=by
      by_cases h3:i.val < 3
      · left;exact ⟨h3,by simp only [b,h3,↓reduceDIte];exact ha3_class _⟩
      · right;exact ⟨by omega,by simp only [b,h3,↓reduceDIte];exact ha4_class _⟩
    have hb_inj:Function.Injective b:=by
      intro i j hij
      rcases hb_class i with ⟨hi,hci⟩ | ⟨hi,hci⟩ <;>
      rcases hb_class j with ⟨hj,hcj⟩ | ⟨hj,hcj⟩
      · simp only [b,hi,hj,↓reduceDIte] at hij
        have heq:=congrArg Fin.val (σ3.injective (ha3_inj hij))
        dsimp at heq;exact Fin.ext heq
      · exact (hsep (hci.symm.trans ((congrArg zpowers hij).trans hcj))).elim
      · exact (hsep (hcj.symm.trans ((congrArg zpowers hij.symm).trans hci))).elim
      · simp only [b,show ¬ (i.val < 3) by omega,show ¬ (j.val < 3) by omega,↓reduceDIte] at hij
        have heq:=congrArg Fin.val (σ4.injective (ha4_inj hij))
        dsimp at heq;exact Fin.ext (by omega)
    have hb_range:Set.range b=(A:Set G):=by
      have hr:Set.range (a ∘ τ)=(A:Set G):=by
        rw [Set.range_comp,τ.surjective.range_eq,Set.image_univ,harange]
      rw [← hr];ext g
      constructor
      · rintro ⟨i,rfl⟩
        by_cases h3:i.val < 3
        · simp only [b,h3,↓reduceDIte];exact ⟨⟨(σ3 ⟨i.val,h3⟩).val,by omega⟩,rfl⟩
        · simp only [b,h3,↓reduceDIte];exact ⟨⟨(σ4 ⟨i.val - 3,by omega⟩).val+3,by omega⟩,rfl⟩
      · rintro ⟨k,rfl⟩
        by_cases hk3:k.val < 3
        · let s3:Fin 3:=σ3.symm ⟨k.val,hk3⟩
          refine ⟨⟨s3.val,by omega⟩,?_⟩
          simp only [b,s3.isLt,↓reduceDIte,Fin.eta,s3,Equiv.apply_symm_apply,a3,
            Function.comp_apply]
        · let s4:Fin 4:=σ4.symm ⟨k.val - 3,by omega⟩
          refine ⟨⟨s4.val+3,by omega⟩,?_⟩
          simp only [b,show ¬ (s4.val+3 < 3) by omega,↓reduceDIte,Nat.add_sub_cancel,Fin.eta,
            s4,Equiv.apply_symm_apply,a4,Function.comp_apply]
          congr 2;ext;dsimp;omega
    refine ⟨b,hb_inj,hb_range,?_⟩
    intro i j hij
    have hz:zpowers (b i)=zpowers (b j) :=
      zpowers_eq_of_small_power_collision hsmall (n:=7) (by omega) (by omega)
        (by omega) (by omega) hij
    rcases hb_class i with ⟨hi,hci⟩ | ⟨hi,hci⟩ <;>
    rcases hb_class j with ⟨hj,hcj⟩ | ⟨hj,hcj⟩
    · simp only [b,hi,hj,↓reduceDIte] at hij
      have heq:=congrArg Fin.val (hσ3 (a₁:=⟨i.val,hi⟩) (a₂:=⟨j.val,hj⟩) hij)
      dsimp at heq;exact Fin.ext heq
    · exact (hsep (hci.symm.trans (hz.trans hcj))).elim
    · exact (hsep (hcj.symm.trans (hz.symm.trans hci))).elim
    · simp only [b,show ¬ (i.val < 3) by omega,show ¬ (j.val < 3) by omega,↓reduceDIte] at hij
      have h1:i.val+1=(i.val - 3)+4:=by omega
      have h2:j.val+1=(j.val - 3)+4:=by omega
      rw [h1,h2] at hij
      have heq:=congrArg Fin.val (hσ4 (a₁:=⟨i.val - 3,by omega⟩) (a₂:=⟨j.val - 3,by omega⟩) hij)
      dsimp at heq;exact Fin.ext (by omega)
  ·
    let x1:=a (τ 0);let y1:=a (τ 1)
    have hxy1:x1≠y1:=(ha.comp τ.injective).ne (by decide)
    have hpair1:=either_pair_orientation hsmall (n:=7) hxy1 (r:=1) (s:=7) (by decide) (by decide)
    let p1:G:=if x1^1≠y1^7 then x1 else y1
    let p7:G:=if x1^1≠y1^7 then y1 else x1
    have hp17:p1^1≠p7^7:=by
      by_cases h:x1^1≠y1^7
      · dsimp only [p1,p7];rw [if_pos h,if_pos h];exact h
      · dsimp only [p1,p7];rw [if_neg h,if_neg h];exact hpair1.resolve_left h
    have hp1_pair:(p1=x1∧p7=y1)∨(p1=y1∧p7=x1):=by
      dsimp [p1,p7];split_ifs <;> simp
    let x2:=a (τ 2);let y2:=a (τ 3)
    have hxy2:x2≠y2:=(ha.comp τ.injective).ne (by decide)
    have hpair2:=either_pair_orientation hsmall (n:=7) hxy2 (r:=2) (s:=6) (by decide) (by decide)
    let p2:G:=if x2^2≠y2^6 then x2 else y2
    let p6:G:=if x2^2≠y2^6 then y2 else x2
    have hp26:p2^2≠p6^6:=by
      by_cases h:x2^2≠y2^6
      · dsimp only [p2,p6];rw [if_pos h,if_pos h];exact h
      · dsimp only [p2,p6];rw [if_neg h,if_neg h];exact hpair2.resolve_left h
    have hp2_pair:(p2=x2∧p6=y2)∨(p2=y2∧p6=x2):=by
      dsimp [p2,p6];split_ifs <;> simp
    let a3:Fin 3 → G:=fun k=>a (τ ⟨k.val+4,by omega⟩)
    have ha3_inj:Function.Injective a3:=fun i j h=>by
      have:=congrArg Fin.val (τ.injective (ha h));dsimp at this;exact Fin.ext (by omega)
    have ha3_class (k:Fin 3):zpowers (a3 k)=zpowers (a3 0):=by
      fin_cases k
      · rfl
      · exact h45.symm
      · exact (h45.trans h56).symm
    obtain ⟨σ3,hσ3⟩:=exists_perm_three_slots345 hsmall a3 ha3_inj ha3_class
    let b:Fin 7 → G:=fun i =>
      if i.val=0 then p1
      else if i.val=1 then p2
      else if h:i.val < 5 then a3 (σ3 ⟨i.val - 2,by omega⟩)
      else if i.val=5 then p6
      else p7
    have hb_class (i:Fin 7) :
        ((i.val=0∨i.val=6)∧zpowers (b i)=zpowers (a (τ 0))) ∨
        ((i.val=1∨i.val=5)∧zpowers (b i)=zpowers (a (τ 2))) ∨
        ((2 ≤ i.val∧i.val ≤ 4)∧zpowers (b i)=zpowers (a (τ 4))):=by
      by_cases h0:i.val=0
      · left;refine ⟨Or.inl h0,?_⟩;simp only [b,h0,↓reduceIte]
        rcases hp1_pair with ⟨h,_⟩ | ⟨h,_⟩
        · rw [h]
        · rw [h];exact h01.symm
      · by_cases h1:i.val=1
        · right;left;refine ⟨Or.inl h1,?_⟩;simp only [b,h1,show ¬ (1=0) by decide,↓reduceIte]
          rcases hp2_pair with ⟨h,_⟩ | ⟨h,_⟩
          · rw [h]
          · rw [h];exact h23.symm
        · by_cases h5:i.val < 5
          · right;right;refine ⟨⟨by omega,by omega⟩,?_⟩
            simp only [b,h0,h1,↓reduceIte,h5,↓reduceDIte];exact ha3_class _
          · by_cases h5e:i.val=5
            · right;left;refine ⟨Or.inr h5e,?_⟩
              simp only [b,h5e,↓reduceIte,show ¬ (5=0) by decide,show ¬ (5=1) by decide,
                show ¬ (5 < 5) by decide,↓reduceDIte]
              rcases hp2_pair with ⟨_,h⟩ | ⟨_,h⟩
              · rw [h];exact h23.symm
              · rw [h]
            · left;refine ⟨Or.inr (by omega),?_⟩
              simp only [b,h0,h1,↓reduceIte,h5,↓reduceDIte,h5e]
              rcases hp1_pair with ⟨_,h⟩ | ⟨_,h⟩
              · rw [h];exact h01.symm
              · rw [h]
    have hb_inj:Function.Injective b:=by
      intro i j hij
      rcases hb_class i with ⟨hi,hci⟩ | ⟨hi,hci⟩ | ⟨hi,hci⟩ <;>
      rcases hb_class j with ⟨hj,hcj⟩ | ⟨hj,hcj⟩ | ⟨hj,hcj⟩
      · rcases hi with hi | hi <;> rcases hj with hj | hj
        · exact Fin.ext (hi.trans hj.symm)
        · exfalso
          simp only [b,hi,hj,↓reduceIte,show ¬ (6=0) by decide,show ¬ (6=1) by decide,
            show ¬ (6 < 5) by decide,show ¬ (6=5) by decide,↓reduceDIte] at hij
          rcases hp1_pair with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw [h1,h2] at hij
          · exact hxy1 hij
          · exact hxy1 hij.symm
        · exfalso
          simp only [b,hi,hj,↓reduceIte,show ¬ (6=0) by decide,show ¬ (6=1) by decide,
            show ¬ (6 < 5) by decide,show ¬ (6=5) by decide,↓reduceDIte] at hij
          rcases hp1_pair with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw [h1,h2] at hij
          · exact hxy1 hij.symm
          · exact hxy1 hij
        · exact Fin.ext (hi.trans hj.symm)
      · exact (hsep02 (hci.symm.trans ((congrArg zpowers hij).trans hcj))).elim
      · exact (hsep04 (hci.symm.trans ((congrArg zpowers hij).trans hcj))).elim
      · exact (hsep02 (hcj.symm.trans ((congrArg zpowers hij.symm).trans hci))).elim
      · rcases hi with hi | hi <;> rcases hj with hj | hj
        · exact Fin.ext (hi.trans hj.symm)
        · exfalso
          simp only [b,hi,hj,↓reduceIte,show ¬ (1=0) by decide,show ¬ (5=0) by decide,
            show ¬ (5=1) by decide,show ¬ (5 < 5) by decide,↓reduceDIte] at hij
          rcases hp2_pair with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw [h1,h2] at hij
          · exact hxy2 hij
          · exact hxy2 hij.symm
        · exfalso
          simp only [b,hi,hj,↓reduceIte,show ¬ (1=0) by decide,show ¬ (5=0) by decide,
            show ¬ (5=1) by decide,show ¬ (5 < 5) by decide,↓reduceDIte] at hij
          rcases hp2_pair with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw [h1,h2] at hij
          · exact hxy2 hij.symm
          · exact hxy2 hij
        · exact Fin.ext (hi.trans hj.symm)
      · exact (hsep24 (hci.symm.trans ((congrArg zpowers hij).trans hcj))).elim
      · exact (hsep04 (hcj.symm.trans ((congrArg zpowers hij.symm).trans hci))).elim
      · exact (hsep24 (hcj.symm.trans ((congrArg zpowers hij.symm).trans hci))).elim
      · simp only [b,show ¬ (i.val=0) by omega,show ¬ (j.val=0) by omega,
          show ¬ (i.val=1) by omega,show ¬ (j.val=1) by omega,
          show i.val < 5 by omega,show j.val < 5 by omega,↓reduceIte,↓reduceDIte] at hij
        have heq:=congrArg Fin.val (σ3.injective (ha3_inj hij))
        dsimp at heq;exact Fin.ext (by omega)
    have hb_range:Set.range b=(A:Set G):=by
      have hr:Set.range (a ∘ τ)=(A:Set G):=by
        rw [Set.range_comp,τ.surjective.range_eq,Set.image_univ,harange]
      rw [← hr];ext g
      constructor
      · rintro ⟨i,rfl⟩
        fin_cases i
        · simp only [b,↓reduceIte]
          rcases hp1_pair with ⟨h,_⟩ | ⟨h,_⟩
          · rw [h];exact ⟨0,rfl⟩
          · rw [h];exact ⟨1,rfl⟩
        · simp only [b,show ¬ (1=0) by decide,↓reduceIte]
          rcases hp2_pair with ⟨h,_⟩ | ⟨h,_⟩
          · rw [h];exact ⟨2,rfl⟩
          · rw [h];exact ⟨3,rfl⟩
        · simp only [b,show ¬ (2=0) by decide,show ¬ (2=1) by decide,
            show 2 < 5 by decide,↓reduceIte,↓reduceDIte]
          exact ⟨⟨(σ3 0).val+4,by omega⟩,rfl⟩
        · simp only [b,show ¬ (3=0) by decide,
            show ¬ (3=1) by decide,show 3 < 5 by decide,↓reduceIte,↓reduceDIte]
          exact ⟨⟨(σ3 1).val+4,by omega⟩,rfl⟩
        · simp only [b,show ¬ (4=0) by decide,
            show ¬ (4=1) by decide,show 4 < 5 by decide,↓reduceIte,↓reduceDIte]
          exact ⟨⟨(σ3 2).val+4,by omega⟩,rfl⟩
        · simp only [b,show ¬ (5=0) by decide,
            show ¬ (5=1) by decide,show ¬ (5 < 5) by decide,↓reduceIte,↓reduceDIte]
          rcases hp2_pair with ⟨_,h⟩ | ⟨_,h⟩
          · rw [h];exact ⟨3,rfl⟩
          · rw [h];exact ⟨2,rfl⟩
        · simp only [b,show ¬ (6=0) by decide,
            show ¬ (6=1) by decide,show ¬ (6 < 5) by decide,show ¬ (6=5) by decide,
            ↓reduceIte,↓reduceDIte]
          rcases hp1_pair with ⟨_,h⟩ | ⟨_,h⟩
          · rw [h];exact ⟨1,rfl⟩
          · rw [h];exact ⟨0,rfl⟩
      · rintro ⟨k,rfl⟩
        fin_cases k
        · rcases hp1_pair with ⟨h1,_⟩ | ⟨_,h2⟩
          · exact ⟨0,by simp [b,h1,x1]⟩
          · exact ⟨6,by simp [b,h2,x1]⟩
        · rcases hp1_pair with ⟨_,h2⟩ | ⟨h1,_⟩
          · exact ⟨6,by simp [b,h2,y1]⟩
          · exact ⟨0,by simp [b,h1,y1]⟩
        · rcases hp2_pair with ⟨h1,_⟩ | ⟨_,h2⟩
          · exact ⟨1,by simp [b,h1,x2]⟩
          · exact ⟨5,by simp [b,h2,x2]⟩
        · rcases hp2_pair with ⟨_,h2⟩ | ⟨h1,_⟩
          · exact ⟨5,by simp [b,h2,y2]⟩
          · exact ⟨1,by simp [b,h1,y2]⟩
        · let s3:=σ3.symm 0
          refine ⟨⟨s3.val+2,by omega⟩,?_⟩
          simp only [b,show ¬ (s3.val+2=0) by omega,show ¬ (s3.val+2=1) by omega,
            show s3.val+2 < 5 by omega,↓reduceIte,↓reduceDIte,Nat.add_sub_cancel,Fin.eta,
            s3,Equiv.apply_symm_apply,a3,Function.comp_apply];rfl
        · let s3:=σ3.symm 1
          refine ⟨⟨s3.val+2,by omega⟩,?_⟩
          simp only [b,show ¬ (s3.val+2=0) by omega,show ¬ (s3.val+2=1) by omega,
            show s3.val+2 < 5 by omega,↓reduceIte,↓reduceDIte,Nat.add_sub_cancel,Fin.eta,
            s3,Equiv.apply_symm_apply,a3,Function.comp_apply];rfl
        · let s3:=σ3.symm 2
          refine ⟨⟨s3.val+2,by omega⟩,?_⟩
          simp only [b,show ¬ (s3.val+2=0) by omega,show ¬ (s3.val+2=1) by omega,
            show s3.val+2 < 5 by omega,↓reduceIte,↓reduceDIte,Nat.add_sub_cancel,Fin.eta,
            s3,Equiv.apply_symm_apply,a3,Function.comp_apply];rfl
    refine ⟨b,hb_inj,hb_range,?_⟩
    intro i j hij
    have hz:zpowers (b i)=zpowers (b j) :=
      zpowers_eq_of_small_power_collision hsmall (n:=7) (by omega) (by omega)
        (by omega) (by omega) hij
    rcases hb_class i with ⟨hi,hci⟩ | ⟨hi,hci⟩ | ⟨hi,hci⟩ <;>
    rcases hb_class j with ⟨hj,hcj⟩ | ⟨hj,hcj⟩ | ⟨hj,hcj⟩
    · rcases hi with hi | hi <;> rcases hj with hj | hj
      · exact Fin.ext (hi.trans hj.symm)
      · exfalso
        simp only [b,hi,hj,↓reduceIte,show ¬ (6=0) by decide,show ¬ (6=1) by decide,
          show ¬ (6 < 5) by decide,show ¬ (6=5) by decide,↓reduceDIte] at hij
        exact hp17 hij
      · exfalso
        simp only [b,hi,hj,↓reduceIte,show ¬ (6=0) by decide,show ¬ (6=1) by decide,
          show ¬ (6 < 5) by decide,show ¬ (6=5) by decide,↓reduceDIte] at hij
        exact hp17 hij.symm
      · exact Fin.ext (hi.trans hj.symm)
    · exact (hsep02 (hci.symm.trans (hz.trans hcj))).elim
    · exact (hsep04 (hci.symm.trans (hz.trans hcj))).elim
    · exact (hsep02 (hcj.symm.trans (hz.symm.trans hci))).elim
    · rcases hi with hi | hi <;> rcases hj with hj | hj
      · exact Fin.ext (hi.trans hj.symm)
      · exfalso
        simp only [b,hi,hj,↓reduceIte,show ¬ (1=0) by decide,show ¬ (5=0) by decide,
          show ¬ (5=1) by decide,show ¬ (5 < 5) by decide,↓reduceDIte] at hij
        exact hp26 hij
      · exfalso
        simp only [b,hi,hj,↓reduceIte,show ¬ (1=0) by decide,show ¬ (5=0) by decide,
          show ¬ (5=1) by decide,show ¬ (5 < 5) by decide,↓reduceDIte] at hij
        exact hp26 hij.symm
      · exact Fin.ext (hi.trans hj.symm)
    · exact (hsep24 (hci.symm.trans (hz.trans hcj))).elim
    · exact (hsep04 (hcj.symm.trans (hz.symm.trans hci))).elim
    · exact (hsep24 (hcj.symm.trans (hz.symm.trans hci))).elim
    · simp only [b,show ¬ (i.val=0) by omega,show ¬ (j.val=0) by omega,
        show ¬ (i.val=1) by omega,show ¬ (j.val=1) by omega,
        show i.val < 5 by omega,show j.val < 5 by omega,↓reduceIte,↓reduceDIte] at hij
      have h1:i.val+1=(i.val - 2)+3:=by omega
      have h2:j.val+1=(j.val - 2)+3:=by omega
      rw [h1,h2] at hij
      have heq:=congrArg Fin.val (hσ3 (a₁:=⟨i.val - 2,by omega⟩) (a₂:=⟨j.val - 2,by omega⟩) hij)
      dsimp at heq;exact Fin.ext (by omega)
end OMA.SunSeven
theorem solution:OMA.R_arxiv_1811_10503_R2_H1_R1.H3:=OMA.SunSeven.main_H3
end ChildH3
theorem OMA.solution:OMA.R_arxiv_1811_10503_R2.H1 :=
  OMA.R_arxiv_1811_10503_R2_H1_R1.main ChildH1.solution ChildH2.solution ChildH3.solution
