import OMAStatements.S_mo_449688

/-!
# The zeros of the weighted Lah polynomials

We first enumerate the ordered blocks containing a distinguished letter. The
single-block weight on a set of size r is (r−1)! times a geometric sum. This
gives the three-term recurrence observed by Luis Ferroni on MathOverflow.

If the weight parameter is t², rescaling the recurrence gives a continuant with
diagonal entries t + 1/t + z/k. Outside the unit circle the ratios of consecutive
continuants stay in a half-plane avoiding zero. Gauss–Lucas then shows that
every coefficient in the block-count variable z is nonzero.

Source: https://mathoverflow.net/questions/449688
-/

open Finset Polynomial
open OMA.S_mo_449688

namespace LahRoots

variable {N : ℕ}
private abbrev Letter (N : ℕ) := Fin N
private abbrev Block (N : ℕ) := List (Letter N)

private noncomputable def orders (s : Finset (Letter N)) := s.toList.permutations.toFinset

private lemma mem_orders {l : Block N} {s : Finset (Letter N)} :
    l ∈ orders s ↔ l.Nodup ∧ l.toFinset = s := by
  rw [orders,List.mem_toFinset,List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.mpr s.nodup_toList, by ext x; simpa using h.mem_iff (a := x)⟩
  · rintro ⟨hn,hs⟩
    exact List.perm_of_nodup_nodup_toFinset_eq hn s.nodup_toList (by simpa using hs)

private lemma card_orders (s : Finset (Letter N)) : (orders s).card = s.card.factorial := by
  rw [orders,List.toFinset_card_of_nodup (List.nodup_permutations _ s.nodup_toList),
    List.length_permutations,Finset.length_toList]

private structure Good (s : Finset (Letter N)) (S : Finset (Block N)) : Prop where
  block : ∀ l ∈ S, l ≠ [] ∧ l.Nodup ∧ l.toFinset ⊆ s
  separate : ∀ l ∈ S, ∀ k ∈ S, l ≠ k → ∀ a, a ∈ l → a ∉ k
  cover : ∀ a ∈ s, ∃ l ∈ S, a ∈ l

private noncomputable def parts (s : Finset (Letter N)) : Finset (Finset (Block N)) := by
  classical
  exact ((s.powerset.biUnion orders).powerset).filter (Good s)

private lemma mem_parts {s : Finset (Letter N)} {S : Finset (Block N)} :
    S ∈ parts s ↔ Good s S := by
  classical
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr ?_,h⟩⟩
  intro l hl
  have h' := h.block l hl
  exact mem_biUnion.mpr ⟨l.toFinset,mem_powerset.mpr h'.2.2,mem_orders.mpr ⟨h'.2.1,rfl⟩⟩

private lemma good_split {s : Finset (Letter N)} {S : Finset (Block N)}
    (h : Good s S) {l : Block N} (hl : l ∈ S) :
    Good (s \ l.toFinset) (S.erase l) := by
  constructor
  · intro k hk
    obtain ⟨hne,hm⟩ := mem_erase.mp hk
    obtain ⟨h0,h1,h2⟩ := h.block k hm
    refine ⟨h0,h1,fun a ha => mem_sdiff.mpr ⟨h2 ha,?_⟩⟩
    simpa using h.separate k hm l hl hne a (List.mem_toFinset.mp ha)
  · intro k hk j hj
    exact h.separate k (mem_of_mem_erase hk) j (mem_of_mem_erase hj)
  · intro a ha
    obtain ⟨hs,hn⟩ := mem_sdiff.mp ha
    obtain ⟨k,hk,hm⟩ := h.cover a hs
    exact ⟨k,mem_erase.mpr ⟨fun he => hn (List.mem_toFinset.mpr (he ▸ hm)),hk⟩,hm⟩

private lemma good_insert {s : Finset (Letter N)} {l : Block N} {R : Finset (Block N)}
    (hn : l ≠ []) (hd : l.Nodup) (hs : l.toFinset ⊆ s) (hR : Good (s \ l.toFinset) R) :
    Good s (insert l R) := by
  have avoid (k) (hk : k ∈ R) (a) (ha : a ∈ k) : a ∉ l :=
    fun h => (mem_sdiff.mp ((hR.block k hk).2.2 (List.mem_toFinset.mpr ha))).2 (List.mem_toFinset.mpr h)
  constructor
  · intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · exact ⟨hn,hd,hs⟩
    · obtain ⟨h0,h1,h2⟩ := hR.block _ hk
      exact ⟨h0,h1,fun a ha => (mem_sdiff.mp (h2 ha)).1⟩
  · intro j hj k hk hne a ha hka
    by_cases hjl : j = l
    · subst j
      exact avoid k ((mem_insert.mp hk).resolve_left hne.symm) a hka ha
    · have hjR := (mem_insert.mp hj).resolve_left hjl
      rcases mem_insert.mp hk with rfl | hkR
      · exact avoid _ hjR a ha hka
      · exact hR.separate _ hjR _ hkR hne a ha hka
  · intro a ha
    by_cases h : a ∈ l
    · exact ⟨l,mem_insert_self _ _,h⟩
    · obtain ⟨k,hk,hm⟩ := hR.cover a (mem_sdiff.mpr ⟨ha,by simpa using h⟩)
      exact ⟨k,mem_insert_of_mem hk,hm⟩

private noncomputable def term (x : ℂ) (S : Finset (Block N)) : ℂ[X] :=
  ∏ l ∈ S, X * C (x ^ blockWeight l)

private noncomputable def total (x : ℂ) (s : Finset (Letter N)) : ℂ[X] :=
  ∑ S ∈ parts s, term x S

/-- Split off the unique block containing a fixed letter. -/
private lemma total_split (x : ℂ) {s : Finset (Letter N)} {a : Letter N} (ha : a ∈ s) :
    total x s = ∑ t ∈ (s.erase a).powerset, ∑ l ∈ orders (insert a t),
      X * C (x ^ blockWeight l) * total x (s \ insert a t) := by
  classical
  let D := (s.erase a).powerset.sigma (fun t => (orders (insert a t)).sigma
    (fun _ => parts (s \ insert a t)))
  let pack (v : (t : Finset (Letter N)) × (_ : Block N) × Finset (Block N)) := insert v.2.1 v.2.2
  have H {t l R} (hv : ⟨t,⟨l,R⟩⟩ ∈ D) :
      a ∉ t ∧ l.toFinset = insert a t ∧ a ∈ l ∧ (∀ k ∈ R, a ∉ k) ∧ l ∉ R ∧ Good s (insert l R) := by
    obtain ⟨ht,hl,hR⟩ := (show t ∈ (s.erase a).powerset ∧ l ∈ orders (insert a t) ∧
        R ∈ parts (s \ insert a t) by simpa [D] using hv)
    obtain ⟨hd,hs⟩ := mem_orders.mp hl
    have hR := mem_parts.mp hR
    have hal : a ∈ l := List.mem_toFinset.mp (hs ▸ mem_insert_self _ _)
    have hav (k) (hk : k ∈ R) : a ∉ k := fun h =>
      (mem_sdiff.mp ((hR.block k hk).2.2 (List.mem_toFinset.mpr h))).2 (mem_insert_self _ _)
    have hts := mem_powerset.mp ht
    refine ⟨fun h => (mem_erase.mp (hts h)).1 rfl,hs,hal,hav,fun h => hav _ h hal,?_⟩
    apply good_insert (fun h => by simp [h] at hal) hd
    · rw [hs]
      exact insert_subset ha (hts.trans (erase_subset _ _))
    · rwa [hs]
  have hsum : ∑ v ∈ D, term x (pack v) = total x s := by
    apply sum_bij (fun v _ => pack v)
    · rintro ⟨t,l,R⟩ hv
      exact mem_parts.mpr (H hv).2.2.2.2.2
    · rintro ⟨t,l,R⟩ hv ⟨u,k,Q⟩ hw he
      change insert l R = insert k Q at he
      obtain ⟨hat,hlt,hal,-,hlR,-⟩ := H hv
      obtain ⟨hau,hku,-,hav,hkQ,-⟩ := H hw
      have hmem : l ∈ insert k Q := he ▸ mem_insert_self _ _
      have hlk : l=k := (mem_insert.mp hmem).resolve_right (fun h => hav l h hal)
      subst k
      have htu : t=u := by
        have hh := congrArg (fun v : Finset (Letter N) => v.erase a) (hlt.symm.trans hku)
        simpa [hat,hau] using hh
      subst u
      have hRQ : R=Q := by simpa [hlR,hkQ] using congrArg (fun v : Finset (Block N) => v.erase l) he
      subst Q
      rfl
    · intro S hS
      have h := mem_parts.mp hS
      obtain ⟨l,hl,hal⟩ := h.cover a ha
      let t := l.toFinset.erase a
      have he : insert a t = l.toFinset := insert_erase (List.mem_toFinset.mpr hal)
      refine ⟨⟨t,l,S.erase l⟩,?_,insert_erase hl⟩
      have ht : t ⊆ s.erase a := erase_subset_erase a (h.block l hl).2.2
      have ho := mem_orders.mpr ⟨(h.block l hl).2.1,he.symm⟩
      have hr : S.erase l ∈ parts (s \ insert a t) := by rw [he]; exact mem_parts.mpr (good_split h hl)
      simpa [D] using And.intro (mem_powerset.mpr ht) (And.intro ho hr)
    · intros; rfl
  rw [← hsum]
  change (∑ v ∈ (s.erase a).powerset.sigma _, _) = _
  rw [sum_sigma]
  apply sum_congr rfl
  intro t ht
  rw [sum_sigma]
  apply sum_congr rfl
  intro l hl
  rw [total,mul_sum]
  apply sum_congr rfl
  intro R hr
  have hv : ⟨t,⟨l,R⟩⟩ ∈ D := by simpa [D] using And.intro ht (And.intro hl hr)
  exact prod_insert (H hv).2.2.2.2.1

private def geom (x : ℂ) (n : ℕ) := ∑ i ∈ range n, x^i

private lemma rank_sum (x : ℂ) (s : Finset (Letter N)) :
    ∑ a ∈ s, x^(s.filter (· < a)).card = geom x s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp [geom]
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => (lt_irrefl a) (hlt a h)
    rw [sum_insert ha,card_insert_of_notMem ha,geom,sum_range_succ,add_comm]
    congr 1
    · calc
        _ = ∑ b ∈ s, x^(s.filter (· < b)).card := by
          apply sum_congr rfl
          intro b hb
          rw [filter_insert]
          simp [(hlt b hb).not_gt]
        _ = _ := ih
    · have he : (insert a s).filter (· < a) = s := by
        ext b
        simp only [mem_filter,mem_insert]
        constructor
        · rintro ⟨rfl | h,hba⟩
          · exact (lt_irrefl _ hba).elim
          · exact h
        · intro h; exact ⟨Or.inr h,hlt _ h⟩
      rw [he]

private lemma block_sum (x : ℂ) {s : Finset (Letter N)} (hs : s.Nonempty) :
    ∑ l ∈ orders s, x^(blockWeight l) = ((s.card-1).factorial : ℂ) * geom x s.card := by
  classical
  let D := s.sigma (fun a => orders (s.erase a))
  have hf {a : Letter N} {t : Block N} (h : ⟨a,t⟩ ∈ D) :
      a ∈ s ∧ t.Nodup ∧ t.toFinset = s.erase a := by
    simpa only [D,mem_sigma,mem_orders] using h
  have he : ∑ v ∈ D, x^(blockWeight (v.1 :: v.2)) = ∑ l ∈ orders s, x^blockWeight l := by
    apply sum_bij (fun v _ => v.1 :: v.2)
    · rintro ⟨a,t⟩ h
      obtain ⟨ha,hn,ht⟩ := hf h
      have hnot : a ∉ t := fun h => (notMem_erase a s) (ht ▸ List.mem_toFinset.mpr h)
      exact mem_orders.mpr ⟨List.nodup_cons.mpr ⟨hnot,hn⟩,by simp [ht,insert_erase ha]⟩
    · rintro ⟨a,t⟩ _ ⟨b,u⟩ _ he
      cases he
      rfl
    · intro l hl
      obtain ⟨hn,ht⟩ := mem_orders.mp hl
      cases l with
      | nil => simp at ht; exact (hs.ne_empty ht.symm).elim
      | cons a t =>
        obtain ⟨ha,hn⟩ := List.nodup_cons.mp hn
        have ht' : insert a t.toFinset = s := by simpa using ht
        refine ⟨⟨a,t⟩,?_,rfl⟩
        have hnot : a ∉ t.toFinset := by simpa using ha
        exact mem_sigma.mpr ⟨ht' ▸ mem_insert_self _ _,mem_orders.mpr ⟨hn,by simp [← ht',hnot]⟩⟩
    · intros; rfl
  rw [← he,← rank_sum x s,mul_sum]
  change (∑ v ∈ s.sigma _, _) = _
  rw [sum_sigma]
  apply sum_congr rfl
  intro a ha
  have hw (t) (ht : t ∈ orders (s.erase a)) :
      blockWeight (a::t) = (s.filter (· < a)).card := by
    obtain ⟨hn,hs⟩ := mem_orders.mp ht
    change (t.filter (fun i => decide (i<a))).length = _
    rw [← List.countP_eq_length_filter,← hn.card_eq_countP,hs]
    congr 1
    ext i
    simp only [mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨ne_of_lt h.2,h.1⟩,h.2⟩⟩
  calc
    _ = ∑ _t ∈ orders (s.erase a), x^(s.filter (· < a)).card :=
      sum_congr rfl (fun t ht => by rw [hw t ht])
    _ = _ := by simp [card_orders,card_erase_of_mem ha,nsmul_eq_mul]

private lemma total_empty (x : ℂ) :
    total x (∅ : Finset (Letter N)) = 1 := by
  have he : parts (∅ : Finset (Letter N)) = {∅} := by
    ext S
    rw [mem_parts,mem_singleton]
    constructor
    · intro h
      apply eq_empty_iff_forall_notMem.mpr
      intro l hl
      obtain ⟨h0,_,hs⟩ := h.block l hl
      cases l with
      | nil => exact h0 rfl
      | cons a t => exact notMem_empty a (hs (by simp))
    · rintro rfl
      constructor <;> simp
  simp [total,he,term]

/-- The normalized polynomial in the block-count variable. -/
private noncomputable def F (x : ℂ) : ℕ → ℂ[X]
  | 0 => 1
  | n+1 => C ((n+1:ℂ)⁻¹) * X *
      ∑ j ∈ range (n+1), C (geom x (j+1)) * F x (n-j)
termination_by n => n

private lemma total_eq (x : ℂ) (s : Finset (Letter N)) :
    total x s = C (s.card.factorial : ℂ) * F x s.card := by
  classical
  induction hc : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    cases n with
    | zero =>
      have he := card_eq_zero.mp hc
      subst s
      simp [total_empty,F]
    | succ n =>
      obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < s.card)
      have her : (s.erase a).card = n := by rw [card_erase_of_mem ha,hc]; omega
      rw [total_split x ha]
      have H {t : Finset (Letter N)} (ht : t ∈ (s.erase a).powerset) :
          ∑ l ∈ orders (insert a t), X * C (x ^ blockWeight l) * total x (s \ insert a t) =
            X * C ((t.card.factorial : ℂ) * geom x (t.card+1) * ((n-t.card).factorial : ℂ)) *
              F x (n-t.card) := by
        have hts := mem_powerset.mp ht
        have hat : a ∉ t := fun h => (mem_erase.mp (hts h)).1 rfl
        have hsub : insert a t ⊆ s := insert_subset ha (hts.trans (erase_subset _ _))
        have hcard : (s \ insert a t).card = n-t.card := by
          rw [card_sdiff_of_subset hsub,card_insert_of_notMem hat,hc]; omega
        rw [← sum_mul,← mul_sum,← map_sum,block_sum x (insert_nonempty _ _),card_insert_of_notMem hat]
        rw [ih (n-t.card) (by omega) _ hcard]
        simp only [Nat.add_sub_cancel, map_mul]
        ring
      calc
        _ = ∑ t ∈ (s.erase a).powerset,
            X * C ((t.card.factorial : ℂ) * geom x (t.card+1) * ((n-t.card).factorial : ℂ)) *
              F x (n-t.card) := sum_congr rfl (fun _ ht => H ht)
        _ = ∑ j ∈ range (n+1), (n.choose j) •
            (X * C ((j.factorial : ℂ) * geom x (j+1) * ((n-j).factorial : ℂ)) * F x (n-j)) := by
          rw [sum_powerset,her]
          apply sum_congr rfl
          intro j _
          simpa only [her] using sum_powersetCard j (s.erase a) (fun k =>
            X * C ((k.factorial : ℂ) * geom x (k+1) * ((n-k).factorial : ℂ)) * F x (n-k))
        _ = _ := by
          rw [F,← mul_assoc,mul_sum]
          apply sum_congr rfl
          intro j hj
          have hjn : j ≤ n := by simpa using mem_range.mp hj
          have hfac := Nat.choose_mul_factorial_mul_factorial hjn
          have hC : (n.choose j : ℂ) * (j.factorial : ℂ) * ((n-j).factorial : ℂ) = n.factorial := by
            exact_mod_cast hfac
          have h0 : (n+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
          have h1 : ((n+1).factorial : ℂ)*(n+1:ℂ)⁻¹ = n.factorial := by
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            field_simp
          rw [nsmul_eq_mul,← C_eq_natCast]
          simp only [map_mul]
          rw [← hC] at h1
          have hp := congrArg (C : ℂ → ℂ[X]) h1
          simp only [map_mul] at hp
          linear_combination (X * C (geom x (j+1)) * F x (n-j)) * hp.symm

private lemma good_univ (S : Finset (Block N)) :
    Good univ S ↔ IsOrderedPartition S.card S := by
  constructor
  · intro h
    exact ⟨rfl, fun l hl => ⟨(h.block l hl).1,(h.block l hl).2.1⟩,h.separate,
      fun a => h.cover a (mem_univ _)⟩
  · rintro ⟨_,hb,hs,hc⟩
    exact ⟨fun l hl => ⟨(hb l hl).1,(hb l hl).2,subset_univ _⟩,hs,fun a _ => hc a⟩

private lemma weight_bound {s : Finset (Letter N)} {S : Finset (Block N)} (h : Good s S) :
    weight S + S.card ≤ s.card := by
  have he : S.biUnion List.toFinset = s := by
    ext a
    constructor
    · intro ha
      obtain ⟨l,hl,hm⟩ := mem_biUnion.mp ha
      exact (h.block _ hl).2.2 hm
    · intro ha
      obtain ⟨l,hl,hm⟩ := h.cover a ha
      exact mem_biUnion.mpr ⟨l,hl,List.mem_toFinset.mpr hm⟩
  have hdis : (S : Set (Block N)).PairwiseDisjoint List.toFinset := by
    intro l hl k hk hne
    exact Finset.disjoint_left.mpr (fun a ha hb =>
      h.separate l hl k hk hne a (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb))
  rw [← he,card_biUnion hdis]
  calc
    _ = ∑ l ∈ S, (blockWeight l + 1) := by simp [weight,sum_add_distrib]
    _ ≤ _ := by
      apply sum_le_sum
      intro l hl
      obtain ⟨h0,hn,-⟩ := h.block l hl
      rw [List.toFinset_card_of_nodup hn]
      cases l with
      | nil => exact (h0 rfl).elim
      | cons a t =>
        change _ + 1 ≤ t.length + 1
        exact Nat.add_le_add_right (List.length_filter_le _ _) 1

private lemma W_card (j m : ℕ) :
    W j N m = (((parts (univ : Finset (Letter N))).filter (fun S => S.card=m)).filter
        (fun S => weight S=j)).card := by
  classical
  let A := ((parts (univ : Finset (Letter N))).filter (fun S => S.card=m)).filter (fun S => weight S=j)
  have he : {S : Finset (Block N) | IsOrderedPartition m S ∧ weight S=j} = ↑A := by
    ext S
    simp only [A,Set.mem_ofPred_eq,mem_coe,mem_filter,mem_parts,good_univ]
    constructor
    · rintro ⟨h,hw⟩
      exact ⟨⟨h.1 ▸ h,h.1⟩,hw⟩
    · rintro ⟨⟨h,hm⟩,hw⟩
      exact ⟨hm ▸ h,hw⟩
  unfold W
  rw [he,Set.ncard_coe_finset]

private lemma term_formula (x : ℂ) (S : Finset (Block N)) :
    term x S = C (x ^ weight S) * X ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [term,weight]
  | insert l S hl ih =>
    rw [term,prod_insert hl,← term,ih,card_insert_of_notMem hl,pow_succ]
    simp only [weight,sum_insert hl,pow_add,map_mul]
    ring

private lemma eval_P (x : ℂ) (m : ℕ) :
    (P N m).eval x = (total x (univ : Finset (Letter N))).coeff m := by
  classical
  let T := (parts (univ : Finset (Letter N))).filter (fun S => S.card=m)
  have hmap {S : Finset (Block N)} (h : S ∈ T) : weight S ∈ range (N-m+1) := by
    obtain ⟨hg,hm⟩ := mem_filter.mp h
    have hbound := weight_bound (mem_parts.mp hg)
    rw [card_univ,Fintype.card_fin] at hbound
    exact mem_range.mpr (by omega)
  calc
    _ = ∑ j ∈ range (N-m+1), (W j N m : ℂ)*x^j := by simp [P,eval_finsetSum]
    _ = ∑ j ∈ range (N-m+1), ∑ S ∈ T with weight S=j, x^(weight S) := by
      apply sum_congr rfl
      intro j _
      rw [W_card]
      symm
      calc
        _ = ∑ _S ∈ T.filter (fun S => weight S=j), x^j :=
          sum_congr rfl (fun S h => by rw [(mem_filter.mp h).2])
        _ = _ := by simp [T,nsmul_eq_mul]
    _ = ∑ S ∈ T, x^(weight S) := sum_fiberwise_of_maps_to (fun S h => hmap h) _
    _ = _ := by
      simp only [T,sum_filter,total,finsetSum_coeff,term_formula,coeff_C_mul_X_pow]
      apply sum_congr rfl
      intro S _
      by_cases h : S.card=m
      · simp [h]
      · simp [h,Ne.symm h]

private noncomputable def Q (x : ℂ) (n : ℕ) : ℂ[X] :=
  ∑ j ∈ range (n+1), C (geom x (j+1)) * F x (n-j)

private lemma F_succ (x : ℂ) (n : ℕ) :
    F x (n+1) = C ((n+1:ℂ)⁻¹) * X * Q x n := by rw [F]; rfl

private lemma geom_succ (x : ℂ) (n : ℕ) : geom x (n+1) = geom x n + x^n := sum_range_succ _ _

private lemma geom_twice (x : ℂ) (k : ℕ) :
    geom x (k+2) = (1+x)*geom x (k+1) - x*geom x k := by
  rw [geom_succ,geom_succ,pow_succ]
  ring

private noncomputable def slope (k : ℕ) (x : ℂ) : ℂ[X] := C ((k:ℂ)⁻¹)*X + C (1+x)

private lemma Q_zero (x : ℂ) : Q x 0 = 1 := by simp [Q,geom,F]

private lemma Q_one (x : ℂ) : Q x 1 = slope 1 x := by
  simp [Q,geom,slope,F,Finset.sum_range_succ]

private noncomputable def conv (b f : ℕ → ℂ[X]) (n : ℕ) :=
  ∑ j ∈ range (n+1), b j * f (n-j)

private lemma conv_succ (b f : ℕ → ℂ[X]) (n : ℕ) :
    conv b f (n+1) = b 0 * f (n+1) + conv (fun j => b (j+1)) f n := by
  unfold conv
  rw [sum_range_succ',add_comm]
  simp

private lemma Q_rec (x : ℂ) (n : ℕ) :
    Q x (n+2) = slope (n+2) x * Q x (n+1) - C x * Q x n := by
  let b (j : ℕ) : ℂ[X] := C (geom x (j+1))
  have hb (j : ℕ) : b (j+2) = C (1+x)*b (j+1) - C x*b j := by
    simp only [b,← map_mul,← map_sub]
    exact congrArg C (geom_twice x (j+1))
  have hs : conv (fun j => b (j+1+1)) (F x) n =
      C (1+x)*conv (fun j => b (j+1)) (F x) n - C x*conv b (F x) n := by
    unfold conv
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    change b (j+2) * _ = _
    rw [hb]
    ring
  have h0 : b 0 = 1 := by simp [b,geom]
  have h1 : b 1 = C (1+x) := by simp [b,geom,sum_range_succ]
  have he : Q x (n+2) = F x (n+2) + C (1+x) * Q x (n+1) - C x * Q x n := by
    change conv b (F x) (n+2) = _ + _ * conv b (F x) (n+1) - _ * conv b (F x) n
    rw [conv_succ b (F x) (n+1),conv_succ (fun j => b (j+1)) (F x) n,conv_succ b (F x) n,hs,h0,h1]
    ring
  rw [he,F_succ x (n+1),slope]
  push_cast
  ring

/-- A continuant with unit leading diagonal after rescaling each row. -/
private noncomputable def cont (y b : ℂ) : ℕ → ℂ[X]
  | 0 => 1
  | 1 => X + C y
  | k+2 => (C ((k+2:ℂ)⁻¹)*X + C y) * cont y b (k+1) - C b * cont y b k

private lemma cont_degree (y b : ℂ) (n : ℕ) : (cont y b n).natDegree=n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cont]
  | one => simp [cont]
  | more k hk hk1 =>
    have hk0 : (k+2:ℂ) ≠ 0 := by exact_mod_cast (show k+2 ≠ 0 by omega)
    have hdeg : (C ((k+2:ℂ)⁻¹)*X+C y).natDegree = 1 := by simp [inv_ne_zero hk0]
    have hne : C ((k+2:ℂ)⁻¹)*X+C y ≠ 0 := by intro h; simp [h] at hdeg
    have hne' : cont y b (k+1) ≠ 0 := by intro h; simp [h] at hk1
    have hprod := natDegree_mul hne hne'
    rw [hdeg,hk1] at hprod
    have hbound : (C b*cont y b k).natDegree ≤ k := by
      by_cases h : b=0
      · simp [h]
      · rw [natDegree_C_mul h,hk]
    rw [cont,natDegree_sub_eq_left_of_natDegree_lt (by omega : _ < ( _ * cont y b (k+1)).natDegree),hprod]
    omega

private lemma scaled_cont {x t y b : ℂ} (hy : 1+x=t*y) (hb : x=t^2*b) (n : ℕ) :
    (Q x n).comp (C t*X) = C (t^n) * cont y b n := by
  have hc := congrArg (C : ℂ → ℂ[X]) hy
  simp only [map_mul] at hc
  have hc' := congrArg (C : ℂ → ℂ[X]) hb
  simp only [map_mul,map_pow] at hc'
  induction n using Nat.twoStepInduction with
  | zero => simp [Q_zero,cont]
  | one =>
    rw [Q_one,slope,cont]
    simp only [Nat.cast_one,inv_one,C_1,one_mul,add_comp,X_comp,C_comp,pow_one]
    rw [hc]
    ring
  | more k hk hk1 =>
    rw [Q_rec,sub_comp,mul_comp,mul_comp,hk1,hk,C_comp,slope,add_comp,mul_comp,X_comp,C_comp,C_comp,
      cont]
    simp only [Nat.cast_add,Nat.cast_ofNat,map_pow,hc,hc',pow_succ,map_mul]
    ring

/-- Gauss–Lucas implies that a polynomial whose zeros lie in a convex set
excluding zero has no zero coefficients between its constant and leading term. -/
private lemma coeff_ne_of_halfplane {p : ℂ[X]} {H : Set ℂ} (hc : Convex ℝ H)
    (h0 : 0 ∉ H) (hp : p ≠ 0) (hr : p.rootSet ℂ ⊆ H) (m : ℕ) (hm : m ≤ p.natDegree) :
    p.coeff m ≠ 0 := by
  induction m generalizing p with
  | zero =>
    intro he
    apply h0
    apply hr
    rw [mem_rootSet_of_ne hp]
    simpa [coe_aeval_eq_eval,← coeff_zero_eq_eval_zero] using he
  | succ m ih =>
    have hd : 0 < p.natDegree := by omega
    have hr' := (rootSet_derivative_subset_convexHull_rootSet (natDegree_pos_iff_degree_pos.mp hd)).trans
      (convexHull_min hr hc)
    have hm' : m ≤ p.derivative.natDegree := by rw [natDegree_derivative]; omega
    have hn := ih (derivative_ne_zero.mpr hd.ne') hr' hm'
    intro he
    exact hn (by simp [coeff_derivative,he])

/-- The continued-fraction ratios stay in a region avoiding zero. -/
private lemma cont_nonzero {y b z : ℂ} {D : Set ℂ} (h0 : 0 ∉ D) (h1 : z+y ∈ D)
    (hs : ∀ k : ℕ, ∀ r ∈ D, (k+2:ℂ)⁻¹*z + y - b/r ∈ D) (n : ℕ) :
    (cont y b n).eval z ≠ 0 := by
  let v (k : ℕ) := (cont y b k).eval z
  have hv (k : ℕ) : v (k+2) = ((k+2:ℂ)⁻¹*z+y)*v (k+1)-b*v k := by simp [v,cont]
  have h (k : ℕ) : v k ≠ 0 ∧ v (k+1)/v k ∈ D := by
    induction k with
    | zero => simpa [v,cont] using (And.intro one_ne_zero h1 : (1:ℂ) ≠ 0 ∧ _)
    | succ k ih =>
      have hv1 : v (k+1) ≠ 0 := fun he => h0 (by simpa [he] using ih.2)
      refine ⟨hv1,?_⟩
      have he : v (k+2)/v (k+1) = (k+2:ℂ)⁻¹*z+y-b/(v (k+1)/v k) := by
        rw [hv]
        field_simp [ih.1,hv1]
      rw [he]
      exact hs k _ ih.2
  exact (h n).1

private lemma scale_im (k : ℕ) (z : ℂ) :
    ((k+2:ℂ)⁻¹*z).im = ((k+2:ℝ)⁻¹)*z.im := by
  have he : (k+2:ℂ) = ((k+2:ℝ):ℂ) := by push_cast; rfl
  rw [he,← Complex.ofReal_inv]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]

private lemma scale_re (k : ℕ) (z : ℂ) :
    ((k+2:ℂ)⁻¹*z).re = ((k+2:ℝ)⁻¹)*z.re := by
  have he : (k+2:ℂ) = ((k+2:ℝ):ℂ) := by push_cast; rfl
  rw [he,← Complex.ofReal_inv]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

private lemma cont_coeff (y b : ℂ) (hc : (b=1 ∧ 0<y.im) ∨ (b=1 ∧ 2<y.re) ∨ (b=0 ∧ 0<y.re))
    (n m : ℕ) (hm : m≤n) : (cont y b n).coeff m ≠ 0 := by
  have hn : cont y b n ≠ 0 := by
    cases n with
    | zero => simp [cont]
    | succ k =>
      intro hz
      have hd := cont_degree y b (k+1)
      simp [hz] at hd
  have bound : m ≤ (cont y b n).natDegree := by rwa [cont_degree]
  rcases hc with ⟨rfl,hy⟩ | ⟨rfl,hy⟩ | ⟨rfl,hy⟩
  · apply coeff_ne_of_halfplane (H := {z : ℂ | z.im < 0})
      (convex_halfSpace_lt (Complex.imCLM.toLinearMap.isLinear) 0) (by simp) hn _ m bound
    intro z hz
    change z.im < 0
    by_contra! h
    apply cont_nonzero (z := z) (y := y) (b := 1) (D := {r : ℂ | 0 < r.im}) (by simp) (by simp; linarith) _ n
    · simpa [coe_aeval_eq_eval] using (mem_rootSet.mp hz).2
    · intro k r hr
      change 0 < r.im at hr
      change 0 < (_ : ℂ).im
      simp only [one_div, Complex.sub_im,Complex.add_im,Complex.inv_im,scale_im]
      have hpos : 0 ≤ ((k+2:ℝ)⁻¹)*z.im := by positivity
      have hneg : -r.im / Complex.normSq r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (Complex.normSq_nonneg r)
      linarith
  · apply coeff_ne_of_halfplane (H := {z : ℂ | z.re < 0})
      (convex_halfSpace_lt (Complex.reCLM.toLinearMap.isLinear) 0) (by simp) hn _ m bound
    intro z hz
    change z.re < 0
    by_contra! h
    apply cont_nonzero (z := z) (y := y) (b := 1) (D := {r : ℂ | 1 < r.re}) (by simp) (by simp; linarith) _ n
    · simpa [coe_aeval_eq_eval] using (mem_rootSet.mp hz).2
    · intro k r hr
      change 1 < r.re at hr
      change 1 < (_ : ℂ).re
      simp only [one_div,Complex.sub_re,Complex.add_re,Complex.inv_re,scale_re]
      have hpos : 0 ≤ ((k+2:ℝ)⁻¹)*z.re := by positivity
      have hr0 : 0 < Complex.normSq r := by rw [Complex.normSq_apply]; nlinarith [sq_nonneg r.im]
      have hi : r.re / Complex.normSq r < 1 := by
        rw [div_lt_one hr0,Complex.normSq_apply]
        nlinarith [sq_nonneg r.im, mul_pos (by linarith : 0 < r.re) (by linarith : 0 < r.re-1)]
      linarith
  · apply coeff_ne_of_halfplane (H := {z : ℂ | z.re < 0})
      (convex_halfSpace_lt (Complex.reCLM.toLinearMap.isLinear) 0) (by simp) hn _ m bound
    intro z hz
    change z.re < 0
    by_contra! h
    apply cont_nonzero (z := z) (y := y) (b := 0) (D := {r : ℂ | 0 < r.re}) (by simp) (by simp; linarith) _ n
    · simpa [coe_aeval_eq_eval] using (mem_rootSet.mp hz).2
    · intro k r _
      change 0 < (_ : ℂ).re
      simp only [zero_div,sub_zero,Complex.add_re,scale_re]
      have hpos : 0 ≤ ((k+2:ℝ)⁻¹)*z.re := by positivity
      linarith

private lemma pos_re_sum_inv {s : ℂ} (hs : 0<s.re) (hi : s.im=0) (hn : s.re≠1) :
    2 < (s+s⁻¹).re := by
  have he : s = (s.re:ℂ) := Complex.ext rfl (by simp [hi])
  have hinv : s⁻¹.re = s.re⁻¹ := by conv_lhs => rw [he,← Complex.ofReal_inv,Complex.ofReal_re]
  rw [Complex.add_re,hinv]
  have hsq := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
  have hquot : 2-s.re < 1/s.re := (lt_div_iff₀ hs).mpr (by nlinarith)
  rw [one_div] at hquot
  linarith

private lemma parameters (x : ℂ) (hx : ‖x‖ ≠ 1) :
    ∃ t y b : ℂ, t≠0 ∧ 1+x=t*y ∧ x=t^2*b ∧
      ((b=1 ∧ 0<y.im) ∨ (b=1 ∧ 2<y.re) ∨ (b=0 ∧ 0<y.re)) := by
  by_cases hz : x=0
  · subst x
    exact ⟨1,1,0,one_ne_zero,by norm_num,by norm_num,Or.inr (Or.inr ⟨rfl,by norm_num⟩)⟩
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0<2)
  have ht0 : t≠0 := by rintro rfl; simp at ht; exact hz ht.symm
  have hsq : Complex.normSq t ≠ 1 := by
    intro he
    exact hx (by rw [← ht,norm_pow,Complex.sq_norm,he])
  let y := t+t⁻¹
  have hrel : 1+x=t*y := by
    rw [← ht]
    dsimp [y]
    field_simp
    ring
  have hneg : 1+x=(-t)*(-y) := by rw [neg_mul_neg,hrel]
  rcases lt_trichotomy 0 y.im with hpos | he | hlt
  · exact ⟨t,y,1,ht0,hrel,by simp [ht],Or.inl ⟨rfl,hpos⟩⟩
  · have hns := (Complex.normSq_pos.mpr ht0).ne'
    have hi := he
    change 0=(t+t⁻¹).im at hi
    rw [Complex.add_im,Complex.inv_im] at hi
    field_simp [hns] at hi
    have him : t.im = 0 := (mul_eq_zero.mp (show t.im*(Complex.normSq t-1)=0 by linarith)).resolve_right
      (sub_ne_zero.mpr hsq)
    have hrsq : t.re*t.re ≠ 1 := by simpa [Complex.normSq_apply,him] using hsq
    by_cases hr : 0 < t.re
    · have hr1 : t.re≠1 := by intro h; apply hrsq; simp [h]
      exact ⟨t,y,1,ht0,hrel,by simp [ht], Or.inr (Or.inl ⟨rfl,pos_re_sum_inv hr him hr1⟩)⟩
    · have htr : t.re ≠ 0 := fun h => ht0 (Complex.ext h him)
      have hr' : 0<(-t).re := by simp; exact lt_of_le_of_ne (le_of_not_gt hr) htr
      have hm : (-t).re ≠ 1 := by
        intro h
        simp only [Complex.neg_re] at h
        apply hrsq
        have he : t.re = -1 := by linarith
        simp [he]
      have hh := pos_re_sum_inv hr' (by simp [him]) hm
      have hy : (-t)+(-t)⁻¹ = -y := by simp [y,add_comm]
      exact ⟨-t,-y,1,neg_ne_zero.mpr ht0,hneg,by simp [ht],
        Or.inr (Or.inl ⟨rfl,hy ▸ hh⟩)⟩
  · exact ⟨-t,-y,1,neg_ne_zero.mpr ht0,hneg,by simp [ht], Or.inl ⟨rfl,by simpa using hlt⟩⟩

private lemma Q_coeff_ne (x : ℂ) (hx : ‖x‖≠1) (n m : ℕ) (hm : m≤n) :
    (Q x n).coeff m ≠ 0 := by
  obtain ⟨t,y,b,ht,hy,hb,h⟩ := parameters x hx
  have he := congrArg (fun q : ℂ[X] => q.coeff m) (scaled_cont hy hb n)
  simp only [comp_C_mul_X_coeff,coeff_C_mul] at he
  intro hh
  rw [hh,zero_mul] at he
  exact (mul_ne_zero (pow_ne_zero _ ht) (cont_coeff y b h n m hm)) he.symm

private lemma support_of_nonzero {n m : ℕ} (hp : P n m ≠ 0) :
    ∃ S ∈ parts (univ : Finset (Letter n)), S.card=m := by
  by_contra! h
  have he : (parts (univ : Finset (Letter n))).filter (fun S => S.card=m) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro S hm
    exact h S (mem_filter.mp hm).1 (mem_filter.mp hm).2
  have hw (j : ℕ) : W j n m=0 := by rw [W_card,he]; simp
  exact hp (by simp [P,hw])

end LahRoots

open LahRoots in
theorem OMA.solution : type_of% @OMA.S_mo_449688.main := by
  intro n m x hx
  obtain ⟨hp,hr⟩ := Polynomial.mem_roots'.mp hx
  change (P n m).eval x = 0 at hr
  obtain ⟨S,hS,hm⟩ := support_of_nonzero hp
  have hg := mem_parts.mp hS
  have hbound := weight_bound hg
  simp only [card_univ,Fintype.card_fin,hm] at hbound
  rw [eval_P,total_eq,card_univ,Fintype.card_fin,coeff_C_mul] at hr
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hzero := (mul_eq_zero.mp hr).resolve_left hn
  by_contra hnorm
  cases n with
  | zero =>
    have h : m=0 := by omega
    simp [h,F] at hzero
  | succ k =>
    obtain ⟨l,hl,-⟩ := hg.cover (0 : Fin (k+1)) (mem_univ _)
    have hpos : 0 < m := hm ▸ card_pos.mpr ⟨l,hl⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have he : (k+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    rw [F_succ,mul_assoc, coeff_C_mul,coeff_X_mul] at hzero
    exact (mul_ne_zero (inv_ne_zero he) (Q_coeff_ne x hnorm k j (by omega))) hzero
