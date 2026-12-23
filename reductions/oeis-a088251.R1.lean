import OMAStatements.S_oeis_a088251

-- Reduction oeis-a088251.R1 of A088251: A088250(n) + 1.
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a088251_R1

open Finset

def H1 : Prop :=
  ∀ t : ℕ, 0 < t → ∃ N k : ℕ, 0 < k ∧ t ≤ N ∧
    t * ((Icc 1 N).filter fun r => ¬ (r*k+1).Prime).card < N

def H2 : Prop :=
  ∀ S : Finset ℕ, (∀ p : ℕ, p.Prime → ∃ u < p, ∀ s ∈ S, s % p ≠ u) →
    ∃ x : ℕ, ∀ s ∈ S, (x+s).Prime

lemma dilate (h : H1) (n : ℕ) (hn : 1 ≤ n) :
    ∃ p : ℕ, 2 ≤ p ∧ ∀ r : ℕ, 1 ≤ r → r ≤ n → (r*(p-1)+1).Prime := by
  obtain ⟨N,k,hk,low,b⟩ := h (2*n*n) (by positivity)
  let F := (Icc 1 N).filter fun r => ¬ (r*k+1).Prime
  let T := (F ×ˢ Icc 1 n).image fun z => z.1/z.2
  have le : T.card ≤ F.card*n := by
    apply le_trans card_image_le
    simp [card_product,Nat.card_Icc]
  have lt : T.card < (Icc 1 (N/n)).card := by
    simp only [Nat.card_Icc,Nat.add_sub_cancel]
    have hn' : 0 < n := hn
    change T.card+1 ≤ N/n
    rw [Nat.le_div_iff_mul_le hn]
    change 2*n*n*F.card < N at b
    by_cases hF : F.card = 0
    · rw [hF,zero_mul] at le
      have hnN : n ≤ N := by nlinarith
      rw [show T.card=0 by omega,zero_add,one_mul];exact hnN
    have pos : 0 < F.card*n := Nat.mul_pos (Nat.pos_of_ne_zero hF) hn
    have ha : T.card+1 ≤ 2*F.card*n := by nlinarith
    nlinarith [Nat.mul_le_mul_right n ha]
  obtain ⟨d,hd,dt⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨dl,du⟩ := mem_Icc.mp hd
  refine ⟨d*k+1,by have := Nat.mul_pos dl hk;omega,?_⟩
  intro r hr hrr
  rw [Nat.add_sub_cancel,←mul_assoc]
  by_contra hc
  have hm : r*d ≤ N := by
    rw [mul_comm]
    exact le_trans (Nat.mul_le_mul_left _ hrr) ((Nat.le_div_iff_mul_le hn).mp du)
  have hf : r*d ∈ F := mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hr dl,hm⟩,hc⟩
  exact dt (mem_image.mpr ⟨(r*d,r),mem_product.mpr ⟨hf,mem_Icc.mpr ⟨hr,hrr⟩⟩,
    Nat.mul_div_cancel_left d hr⟩)

lemma density_necessary
    (h : ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, 2 ≤ p ∧ ∀ r : ℕ, 1 ≤ r → r ≤ n → (r*(p-1)+1).Prime) :
    H1 := by
  intro t ht
  obtain ⟨p,hp,pr⟩ := h t ht
  refine ⟨t,p-1,by omega,le_rfl,?_⟩
  have e : ((Icc 1 t).filter fun r => ¬ (r*(p-1)+1).Prime) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro r hr
    obtain ⟨m,n⟩ := mem_filter.mp hr
    exact n (pr r (mem_Icc.mp m).1 (mem_Icc.mp m).2)
  rw [e,card_empty,mul_zero];exact ht

lemma unbounded_anchor (h : H1) (n : ℕ) (hn : 1 ≤ n) (B : ℕ) :
    ∃ k > B, ∀ r : ℕ, 1 ≤ r → r ≤ n → (r*k+1).Prime := by
  obtain ⟨p,hp,pr⟩ := dilate h (n*(B+1)) (Nat.mul_pos hn (Nat.succ_pos _))
  refine ⟨(B+1)*(p-1),Nat.le_mul_of_pos_right _ (by omega),?_⟩
  intro r hr hrr
  rw [←mul_assoc]
  exact pr _ (Nat.mul_pos hr (Nat.succ_pos _)) (Nat.mul_le_mul_right _ hrr)

lemma large (S : Finset ℕ) {p : ℕ} (h : S.card < p) :
    ∃ u < p, ∀ s ∈ S, s%p ≠ u := by
  have lt : (S.image fun i => i%p).card < (range p).card :=
    by rw [card_range];exact lt_of_le_of_lt card_image_le h
  obtain ⟨u,hu,ne⟩ := exists_mem_notMem_of_card_lt_card lt
  exact ⟨u,mem_range.mp hu,fun s hs e => ne (mem_image.mpr ⟨s,hs,e⟩)⟩

lemma translate (h : H2) (S : Finset ℕ)
    (ad : ∀ p : ℕ, p.Prime → ∃ u < p, ∀ s ∈ S, s%p ≠ u) (B : ℕ) :
    ∃ x > B, ∀ s ∈ S, (x+s).Prime := by
  let d := (B+1)*S.card.factorial
  let T := S.image (fun s => d+s)
  have ad' : ∀ p : ℕ, p.Prime → ∃ u < p, ∀ s ∈ T, s%p ≠ u := by
    intro p hp
    by_cases lp : S.card < p
    · exact large _ (lt_of_le_of_lt card_image_le lp)
    obtain ⟨u,hu,e⟩ := ad p hp
    refine ⟨u,hu,?_⟩
    intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    have hd : p ∣ d := dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos (by omega)) _
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,zero_add,Nat.mod_mod]
    exact e s hs
  obtain ⟨y,hy⟩ := h T ad'
  have hd : B+1 ≤ d := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  exact ⟨y+d,by omega,fun s hs => by rw [add_assoc];exact hy _ (mem_image_of_mem _ hs)⟩

lemma weights (q M : ℕ) (hq : q.Prime) :
    ∃ w : ℕ, 0 < w ∧ w%q=1 ∧ ∀ p : ℕ, p.Prime → p ≤ M → p ≠ q → p ∣ w := by
  let S := (range (M+1)).filter fun p => p.Prime ∧ p ≠ q
  let L := ∏ p ∈ S, p
  have cp : L.Coprime q := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    obtain ⟨pp,np⟩ := (mem_filter.mp hp).2
    exact pp.coprime_iff_not_dvd.mpr (fun d => np ((Nat.prime_dvd_prime_iff_eq pp hq).mp d))
  have eq := Nat.pow_totient_mod_eq_one hq.one_lt cp
  refine ⟨L^q.totient,?_,eq,?_⟩
  · by_contra! hn
    rw [show L^q.totient = 0 by omega,Nat.zero_mod] at eq
    contradiction
  · intro p hp pm ne
    have hm : p ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),hp,ne⟩
    have hd : p ∣ L := dvd_prod_of_mem (fun x => x) hm
    exact hd.trans (dvd_pow_self _ (Nat.totient_pos.mpr hq.pos).ne')

lemma force (h : H2) (S H : Finset ℕ) (zero : 0 ∈ S)
    (apart : ∀ j ∈ H, j ∉ S)
    (ad : ∀ p : ℕ, p.Prime → ∃ u < p, ∀ s ∈ S, s%p ≠ u) (B : ℕ) :
    ∃ x > B, (∀ s ∈ S, (x+s).Prime) ∧ ∀ j ∈ H, ¬ (x+j).Prime := by
  induction H using Finset.induction_on generalizing S B with
  | empty =>
    obtain ⟨x,hx,px⟩ := translate h S ad B
    exact ⟨x,hx,px,by simp⟩
  | @insert j H _ ih =>
    obtain ⟨q,lq,hq⟩ := Nat.exists_infinite_primes
      (S.sup id + H.sup id + j + 1)
    have jq : j < q := by omega
    obtain ⟨w,hw,ew,wp⟩ := weights q (S.card+q) hq
    let F := (range q).erase j
    let v := fun i => (q+i)*w
    let T := S ∪ F.image v
    have tc : T.card ≤ S.card+q := by
      have hf : F.card ≤ q := (card_le_card (erase_subset _ _)).trans (card_range q).le
      exact (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans hf) _)
    have ev (i : ℕ) (hi : i < q) : v i % q = i := by
      rw [show v i = (q+i)*w from rfl,Nat.mul_mod,ew,mul_one,Nat.mod_mod,
          Nat.add_mod_left,Nat.mod_eq_of_lt hi]
    have td : ∀ p : ℕ, p.Prime → ∃ u < p, ∀ s ∈ T, s%p ≠ u := by
      intro p hp
      by_cases pl : T.card < p
      · exact large _ pl
      by_cases eq : p = q
      · subst p
        refine ⟨j,jq,?_⟩
        intro s hs
        rcases mem_union.mp hs with hs|hs
        · have ls : s ≤ S.sup id := le_sup (f:=id) hs
          rw [Nat.mod_eq_of_lt (by omega : s < q)]
          exact fun es => apart j (mem_insert_self _ _) (es ▸ hs)
        · obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
          obtain ⟨ne,il⟩ := mem_erase.mp hi
          rwa [ev i (mem_range.mp il)]
      obtain ⟨u,hu,avoid⟩ := ad p hp
      refine ⟨u,hu,?_⟩
      intro s hs
      rcases mem_union.mp hs with hs|hs
      · exact avoid _ hs
      · obtain ⟨i,_,rfl⟩ := mem_image.mp hs
        have d : p ∣ v i := dvd_mul_of_dvd_right (wp p hp (by omega) eq) _
        rw [Nat.mod_eq_zero_of_dvd d]
        simpa using avoid 0 zero
    have sub : S ⊆ T := subset_union_left
    have ne : ∀ t ∈ H, t ∉ T := by
      intro t ht hm
      rcases mem_union.mp hm with hs|hs
      · exact apart t (mem_insert_of_mem ht) hs
      obtain ⟨i,_,hi⟩ := mem_image.mp hs
      have tl : t ≤ H.sup id := le_sup (f:=id) ht
      have vl : q+i ≤ v i := Nat.le_mul_of_pos_right _ hw
      omega
    obtain ⟨x,lx,px,mx⟩ := ih T (sub zero) ne td (B+q)
    refine ⟨x,by omega,fun s hs => px s (sub hs),?_⟩
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · let i := (q-x%q)%q
      have il : i < q := Nat.mod_lt _ hq.pos
      have aux (z : ℕ) (hz : z%q=i) : ¬(x+z).Prime := by
        have dv : q ∣ x+z := by
          apply Nat.dvd_of_mod_eq_zero
          rw [Nat.add_mod,hz,show i=(q-x%q)%q from rfl,Nat.add_mod_mod,
            Nat.add_sub_of_le (Nat.mod_lt x hq.pos).le,Nat.mod_self]
        exact fun pr => by have := (Nat.prime_dvd_prime_iff_eq hq pr).mp dv;omega
      by_cases eq : i = t
      · exact aux _ ((Nat.mod_eq_of_lt jq).trans eq.symm)
      have fi : i ∈ F := mem_erase.mpr ⟨eq,mem_range.mpr il⟩
      exact (aux _ (ev i il) (px _ (mem_union_right _ (mem_image_of_mem _ fi)))).elim
    · exact mx _ ht

lemma progression (h : H2) (n : ℕ) (hn : 1 ≤ n) :
    Set.Infinite {i : ℕ | ∃ d : ℕ, 0 < d ∧
      ∀ j : ℕ, j < n → Nat.nth Nat.Prime (i+j) = Nat.nth Nat.Prime i + j*d} := by
  let d := n.factorial
  have hd : 0 < d := Nat.factorial_pos _
  let S := (range n).image fun j => j*d
  let H := range (n*d) \ S
  have z : 0 ∈ S := mem_image.mpr ⟨0,mem_range.mpr hn,zero_mul _⟩
  have apart : ∀ j ∈ H, j ∉ S := fun _ hj => (mem_sdiff.mp hj).2
  have ad : ∀ p : ℕ, p.Prime → ∃ u < p, ∀ s ∈ S, s%p ≠ u := by
    intro p hp
    by_cases hn' : p ≤ n
    · refine ⟨1,hp.one_lt,?_⟩
      intro s hs
      obtain ⟨j,_,rfl⟩ := mem_image.mp hs
      rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hn') j)]
      decide
    exact large _ (lt_of_le_of_lt (card_image_le.trans (card_range n).le) (by omega))
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨x,lx,px,comp⟩ := force h S H z apart ad (Nat.nth Nat.Prime B)
  have pr (j : ℕ) (hj : j < n) : (x+j*d).Prime :=
    px _ (mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩)
  let i := Nat.count Nat.Prime x
  have pi : Nat.nth Nat.Prime i = x := Nat.nth_count (by simpa using px 0 z)
  have inf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  refine ⟨i,⟨d,hd,?_⟩,(Nat.nth_lt_nth inf).mp (by rw [pi];exact lx)⟩
  intro j hj
  rw [pi]
  induction j with
  | zero => simpa using pi
  | succ j ih =>
    have e := ih (by omega)
    have ne : Nat.nth Nat.Prime (i+j) < x+j.succ*d := by
      rw [e]
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hd) _
    have step := pr (j+1) hj
    have ci := Nat.nth_count step
    let t := Nat.nth Nat.Prime (i+j.succ)
    have lt : x+j*d < t := by
      rw [←e]
      exact (Nat.nth_lt_nth inf).mpr (by omega)
    have ub : t ≤ x+j.succ*d := by
      have le : i+j < Nat.count Nat.Prime (x+j.succ*d) := by
        apply (Nat.nth_lt_nth inf).mp
        rw [ci]
        exact ne
      exact ((Nat.nth_le_nth inf).mpr (show i+j.succ ≤ Nat.count Nat.Prime (x+j.succ*d)
        by omega)).trans_eq ci
    change t = _
    by_contra bad
    have strict : t < x+j.succ*d := lt_of_le_of_ne ub bad
    have gap : t-x < j.succ*d := Nat.sub_lt_left_of_lt_add (by omega) strict
    have diff : t-x ∈ H := by
      refine mem_sdiff.mpr ⟨mem_range.mpr ?_,?_⟩
      · have le := Nat.mul_le_mul_right d (show j.succ ≤ n by omega)
        exact gap.trans_le le
      intro mem
      obtain ⟨k,_,ek⟩ := mem_image.mp mem
      rcases le_or_gt k j with hkj|hkj
      · have := Nat.mul_le_mul_right d hkj
        omega
      · have := Nat.mul_le_mul_right d (show j.succ ≤ k from hkj)
        exact (Nat.not_le.mpr gap) (this.trans_eq ek)
    have := comp _ diff
    rw [Nat.add_sub_of_le (by omega : x ≤ t)] at this
    exact this (Nat.prime_nth_prime _)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088251.main := by
  intro h g
  exact ⟨dilate h,progression g⟩
end OMA.R_oeis_a088251_R1
