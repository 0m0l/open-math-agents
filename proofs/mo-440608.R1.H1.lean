import OMAReductions.R_mo_440608_R1
import Mathlib
open SimpleGraph Finset
open scoped Classical
namespace Patch

def cut (N : ℕ → Finset ℕ) (A : Finset ℕ) :=
  ∑ x ∈ A, ((N x) \ A).card

lemma submod (N : ℕ → Finset ℕ) (A B : Finset ℕ) :
    cut N (A ∪ B) + cut N (A ∩ B) ≤ cut N A + cut N B := by
  let U := A ∪ B
  have aux (C : Finset ℕ) (h : C ⊆ U) :
      cut N C = ∑ x ∈ U, if x ∈ C then ((N x) \ C).card else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr h]; rfl
  rw [aux _ (by exact Subset.rfl), aux _ (by unfold U; grind), aux A subset_union_left,
    aux B subset_union_right, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have he := card_union_add_card_inter ((N x) \ A) ((N x) \ B)
  rw [show (N x \ A) ∪ (N x \ B) = N x \ (A ∩ B) by ext; simp; tauto,
      show (N x \ A) ∩ (N x \ B) = N x \ (A ∪ B) by ext; simp; tauto] at he
  have h₁ := card_le_card (show N x \ (A ∪ B) ⊆ N x \ A by grind)
  have h₂ := card_le_card (show N x \ (A ∪ B) ⊆ N x \ B by grind)
  simp only [mem_union, mem_inter]
  split_ifs <;> first | omega | tauto

variable {G : SimpleGraph ℕ} {N : ℕ → Finset ℕ} {d : ℕ}

lemma exits (con : G.Connected) (hn : ∀ x y, y ∈ N x ↔ G.Adj x y)
    (A : Finset ℕ) (ha : A.Nonempty) : ∃ x ∈ A, (N x \ A).Nonempty := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := Infinite.exists_notMem_finset A
  by_contra bad
  apply hy
  have r := (reachable_iff_reflTransGen _ _).mp (con.preconnected x y)
  clear hy
  induction r with
  | refl => exact hx
  | tail _ e ih =>
    by_contra out
    exact bad ⟨_, ih, _, mem_sdiff.mpr ⟨(hn _ _).mpr e,out⟩⟩

-- A smallest minimum cut is disjoint from every distinct translate.
lemma lower (con : G.Connected) (hn : ∀ x y, y ∈ N x ↔ G.Adj x y)
    (reg : ∀ x, (N x).card = d) (tr : ∀ x y, ∃ f : G ≃g G, f x = y)
    (S : Finset ℕ) (hs : S.Nonempty) : d ≤ cut N S := by
  have ex : ∃ k, ∃ A : Finset ℕ, A.Nonempty ∧ cut N A = k := ⟨_,S,hs,rfl⟩
  obtain ⟨B,hB,eB⟩ := Nat.find_spec ex
  have ex' : ∃ k, ∃ A : Finset ℕ, A.Nonempty ∧ cut N A = Nat.find ex ∧ A.card = k :=
    ⟨_,B,hB,eB,rfl⟩
  obtain ⟨A,ha,ea,ca⟩ := Nat.find_spec ex'
  have mn (C : Finset ℕ) (hc : C.Nonempty) : cut N A ≤ cut N C :=
    ea.le.trans (Nat.find_min' ex ⟨C,hc,rfl⟩)
  obtain ⟨x,hx,hout⟩ := exits con hn A ha
  have pos (y) (hy : y ∈ A) : 1 ≤ (N y \ A).card := by
    obtain ⟨f,hf⟩ := tr x y
    let T := A.image f
    have map (z) : (N (f z) \ T) = (N z \ A).image f := by
      ext w
      obtain ⟨w,rfl⟩ := f.surjective w
      simp only [T,mem_sdiff,hn,
        mem_image, f.injective.eq_iff, f.map_rel_iff]
      simp
    have eq : cut N T = cut N A := by
      unfold cut T
      rw [sum_image f.injective.injOn]
      exact sum_congr rfl fun z _ => by rw [show N (f z) \ A.image f = _ from map z,
        card_image_of_injective _ f.injective]
    have hi : (A ∩ T).Nonempty := ⟨y,mem_inter.mpr ⟨hy,mem_image.mpr ⟨x,hx,hf⟩⟩⟩
    have h := submod N A T
    have u := mn (A ∪ T) (ha.mono subset_union_left)
    have i := mn _ hi
    have equ : cut N (A ∩ T) = Nat.find ex := by omega
    have b := Nat.find_min' ex' ⟨_,hi,equ,rfl⟩
    have ct : T.card = A.card := card_image_of_injective _ f.injective
    have at' : A = T := by
      have p := eq_of_subset_of_card_le (inter_subset_left (s₁ := A) (s₂ := T)) (by omega)
      exact eq_of_subset_of_card_le (inter_eq_left.mp p) ct.le
    rw [← hf,at',map,card_image_of_injective _ f.injective]
    exact card_pos.mpr hout
  have big : A.card ≤ cut N A := by simpa [cut] using sum_le_sum pos
  apply le_trans _ (mn S hs)
  by_cases hd : d ≤ A.card
  · exact hd.trans big
  have lb (y) (hy : y ∈ A) : d + 1 - A.card ≤ (N y \ A).card := by
    have sub : N y ∩ A ⊆ A.erase y := by
      intro z hz
      obtain ⟨a,b⟩ := mem_inter.mp hz
      exact mem_erase.mpr ⟨((hn _ _).mp a).ne.symm,b⟩
    have := card_le_card sub
    rw [card_erase_of_mem hy] at this
    have := card_sdiff_add_card_inter (N y) A
    have := reg y
    have := card_pos.mpr ha
    omega
  have h := sum_le_sum lb
  rw [sum_const,smul_eq_mul] at h
  apply le_trans _ h
  have := card_pos.mpr ha
  have he : d + 1 - A.card + A.card = d + 1 := by omega
  nlinarith [Nat.mul_le_mul_left (A.card - 1) (show 1 ≤ d + 1 - A.card by omega)]

noncomputable def diff (a b : Prop) : ℕ := if a ↔ b then 0 else 1
noncomputable def bit (a : Prop) : ℕ := if a then 1 else 0
lemma dsym (a b : Prop) : diff a b = diff b a := by simp [diff,iff_comm]
lemma dpos {a b : Prop} (h : ¬ (a ↔ b)) : diff a b = 1 := if_neg h

variable {V : Type} [Fintype V]

lemma bits {P : Type} [Fintype P] (f : P → Prop) : ∑ x, bit (f x) = (univ.filter f).card := by simp [bit]
-- Charge each odd component to the removed endpoints of its boundary edges.
lemma weighted (H : SimpleGraph V) (w : V → V → ℕ)
    (hs : ∀ x y, w x y = w y x) (he : ∀ x y, w x y ≠ 0 → H.Adj x y)
    (hd : 0 < d) (reg : ∀ x, ∑ y, w x y = d)
    (lb : ∀ C : V → Prop, Odd (∑ x, bit (C x)) →
      2*d ≤ ∑ x, ∑ y, w x y * diff (C x) (C y)) :
    ∃ m : V → V, Function.Involutive m ∧ ∀ x, H.Adj x (m x) := by
  suffices ∃ M : H.Subgraph, M.IsPerfectMatching by
    obtain ⟨M,hM⟩ := this
    have f (x : V) : ∃ y, M.Adj x y ∧ ∀ z, M.Adj x z → z = y := hM.1 (hM.2 x)
    choose m a b using f
    exact ⟨m,fun x => (b _ _ ((a x).symm)).symm,fun x => M.adj_sub (a x)⟩
  apply tutte.mpr
  intro u hu
  let D := (⊤ : H.Subgraph).deleteVerts u
  let K := D.coe
  let O := K.oddComponents
  let C (i : O) (x : V) := ∃ z : D.verts, z.val = x ∧ z ∈ i.val.supp
  have odd (i : O) : Odd (∑ x, bit (C i x)) := by
    let : DecidablePred (C i) := fun _ => Classical.propDecidable _
    have eq : univ.filter (C i) = i.val.supp.toFinset.image Subtype.val := by
      ext x; simp [C, and_comm]
    rw [bits (C i),eq,card_image_of_injective _ Subtype.val_injective,Set.toFinset_card]
    rw [Fintype.card_eq_nat_card,Nat.card_coe_set_eq]
    exact i.property
  have one (x : V) : ∑ i : O, bit (C i x) ≤ 1 := by
    let : DecidablePred (fun i : O => C i x) := fun _ => Classical.propDecidable _
    rw [bits (fun i : O => C i x)]
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨z,hz,h⟩ := (mem_filter.mp hi).2
    obtain ⟨z',hz',h'⟩ := (mem_filter.mp hj).2
    have e : z = z' := Subtype.ext (hz.trans hz'.symm)
    subst z'
    exact Subtype.ext (((i.val.mem_supp_iff z).mp h).symm.trans ((j.val.mem_supp_iff z).mp h'))
  have nu (i : O) (x : V) (hx : x ∈ u) : ¬ C i x := by
    rintro ⟨z,rfl,_⟩
    exact z.property.2 hx
  have move (i : O) (x y : V) (h : H.Adj x y) (hy : y ∉ u) : C i x → C i y := by
    rintro ⟨z,rfl,hz⟩
    let t : D.verts := ⟨y, trivial, hy⟩
    have e : K.Adj z t := by
      simp [K,D,t,SimpleGraph.Subgraph.deleteVerts,hy,h,z.property.2]
    exact ⟨t,rfl,(i.val.mem_supp_iff t).mpr
      ((ConnectedComponent.sound e.symm.reachable).trans ((i.val.mem_supp_iff z).mp hz))⟩
  have cost (x y : V) (e : H.Adj x y) :
      ∑ i : O, diff (C i x) (C i y) ≤ bit (x ∈ u) + bit (y ∈ u) := by
    by_cases hx : x ∈ u
    · have eq (i : O) : diff (C i x) (C i y) = bit (C i y) := by simp [diff,bit,nu _ _ hx]
      simp_rw [eq]; have := one y; rw [show bit (x ∈ u) = 1 from if_pos hx]; omega
    by_cases hy : y ∈ u
    · have eq (i : O) : diff (C i x) (C i y) = bit (C i x) := by simp [diff,bit,nu _ _ hy]
      simp_rw [eq]; have := one x; rw [show bit (y ∈ u) = 1 from if_pos hy]; omega
    have eq (i : O) : C i x ↔ C i y := ⟨move i x y e hy,move i y x e.symm hx⟩
    simp [diff,eq]
  have total : ∑ x, ∑ y, w x y * bit (x ∈ u) = u.ncard * d := by
    simp_rw [← sum_mul,reg,← mul_sum]
    simp [bit,Set.ncard_eq_toFinset_card',mul_comm]
  have total' : ∑ x, ∑ y, w x y * bit (y ∈ u) = u.ncard * d := by
    rw [sum_comm]; simpa only [show ∀ x y, w y x = w x y from fun x y => hs y x] using total
  have bound : ∑ i : O, 2*d ≤ ∑ x, ∑ y, w x y * (bit (x ∈ u) + bit (y ∈ u)) := by
    refine (sum_le_sum (s := univ) (fun i _ => lb (C i) (odd i))).trans ?_
    rw [sum_comm]
    apply sum_le_sum; intro x _
    rw [sum_comm]
    apply sum_le_sum; intro y _
    rw [← mul_sum]
    by_cases h : w x y = 0
    · simp [h]
    exact Nat.mul_le_mul_left _ (cost x y (he x y h))
  simp only [mul_add,sum_add_distrib,total,total',sum_const,card_univ,smul_eq_mul,
    Fintype.card_eq_nat_card,Nat.card_coe_set_eq] at bound
  change u.ncard < O.ncard at hu
  nlinarith

lemma paired {P : Type} [Fintype P] (r : P → P) (inv : Function.Involutive r)
    (free : ∀ x, r x ≠ x) (b : P → ℕ) (h : ∀ x, b (r x) = b x) :
    Even (∑ x, b x) := by
  let e := Fintype.equivFin P
  let f (x : P) := if e x < e (r x) then b x else 0
  refine ⟨∑ x, f x,?_⟩
  conv_rhs => rhs; rw [← Equiv.sum_comp (show P ≃ P from ⟨r,r,inv,inv⟩) f]
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro x _
  change b x = f x + f (r x)
  have := e.injective.ne (free x)
  simp only [f,inv x,h x]
  split_ifs <;> omega

-- Two slots and d ports per vertex. A port matches a slot or its reverse port.
abbrev Node (V : Type) (d : ℕ) := (V × Bool) ⊕ (V × Fin d)
open Sum

noncomputable def wt (r : V × Fin d → V × Fin d) : Node V d → Node V d → ℕ
  | inl _, inl _ => 0
  | inl s, inr p => if s.1 = p.1 then 1 else 0
  | inr p, inl s => if s.1 = p.1 then 1 else 0
  | inr p, inr q => if r p = q then d-2 else 0

lemma rows (r : V × Fin d → V × Fin d) (hd : 2 ≤ d) (x : Node V d) :
    ∑ y, wt r x y = d := by
  cases x with
  | inl s => rw [Fintype.sum_sum_type, Fintype.sum_prod_type (f := fun p : V × Fin d => wt r (inl s) (inr p)),sum_comm (f := fun v i => wt r (inl s) (inr (v,i)))] ; simp [wt]
  | inr p => rw [Fintype.sum_sum_type,Fintype.sum_prod_type,sum_comm]; simp [wt]; omega

lemma energy (r : V × Fin d → V × Fin d) (C : Node V d → Prop) :
    ∑ x, ∑ y, wt r x y * diff (C x) (C y) =
    2 * (∑ v : V, ∑ i : Fin d, ∑ b : Bool, diff (C (inl (v,b))) (C (inr (v,i)))) +
    (d-2) * ∑ p, diff (C (inr p)) (C (inr (r p))) := by
  have st (s : V × Bool) : ∑ y, wt r (inl s) y * diff (C (inl s)) (C y) =
      ∑ i, diff (C (inl s)) (C (inr (s.1,i))) := by
    simp [Fintype.sum_sum_type,wt,Fintype.sum_prod_type,ite_mul]
    rw [sum_comm]; simp
  have pt (p : V × Fin d) : ∑ y, wt r (inr p) y * diff (C (inr p)) (C y) =
      (∑ b, diff (C (inl (p.1,b))) (C (inr p))) +
      (d-2)*diff (C (inr p)) (C (inr (r p))) := by
    rw [Fintype.sum_sum_type]
    congr 1
    · rw [Fintype.sum_prod_type]
      rw [sum_comm]; simp [wt,ite_mul,dsym (C (inr p))]
    · simp [wt,ite_mul]
  rw [Fintype.sum_sum_type]
  simp_rw [st,pt]
  rw [sum_add_distrib,← mul_sum,Fintype.sum_prod_type,Fintype.sum_prod_type
    (f := fun p : V × Fin d => ∑ b, diff (C (inl (p.1,b))) (C (inr p))),two_mul,← add_assoc]
  congr 2
  exact sum_congr rfl fun _ _ => sum_comm

def Strong (r : V × Fin d → V × Fin d) : Prop :=
  ∀ a : V → Prop, Odd (∑ v, bit (a v)) →
    2*d ≤ ∑ p, diff (a p.1) (a (r p).1)

-- Split slots cost d. With uniform slots, odd parity forces a split port pair.
-- A mismatch costs two more, and without mismatches the projected cut suffices.
lemma heavy (r : V × Fin d → V × Fin d) (inv : Function.Involutive r)
    (free : ∀ x, r x ≠ x) (strong : Strong r) (hd : 2 ≤ d)
    (C : Node V d → Prop) (odd : Odd (∑ x, bit (C x))) :
    2*d ≤ ∑ x, ∑ y, wt r x y * diff (C x) (C y) := by
  rw [energy]
  let L (v : V) (i : Fin d) := ∑ b, diff (C (inl (v,b))) (C (inr (v,i)))
  let R (p : V × Fin d) := diff (C (inr p)) (C (inr (r p)))
  change 2*d ≤ 2*(∑ v, ∑ i, L v i) + (d-2)*∑ p, R p
  let a (v : V) := C (inl (v,true))
  by_cases same : ∀ v b, C (inl (v,b)) ↔ a v
  case neg =>
    push Not at same
    obtain ⟨v,b,h⟩ := same
    cases b
    case true => unfold a at h; tauto
    have eq (i) : L v i = 1 := by
      simp only [L,Fintype.sum_bool,diff]
      unfold a at h
      split_ifs <;> first | rfl | tauto
    have t := single_le_sum (f := fun v => ∑ i, L v i) (fun _ _ => Nat.zero_le _) (mem_univ v)
    rw [show ∑ i, L v i = d by simp [eq]] at t
    omega
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at odd
  simp only [same,Fintype.sum_bool,sum_add_distrib] at odd
  have po : Odd (∑ p : V × Fin d, bit (C (inr p))) := by
    rw [Nat.odd_iff] at odd ⊢; omega
  have two : 2 ≤ ∑ p, R p := by
    have ev := paired r inv free R (by intro p; simp only [R,inv p]; exact dsym _ _)
    by_contra! small
    obtain ⟨k,hk⟩ := ev
    apply (Nat.not_even_iff_odd.mpr po)
    apply paired r inv free
    intro p
    have t := single_le_sum (f := R) (fun _ _ => Nat.zero_le _) (mem_univ p)
    have z : R p = 0 := by omega
    simp [R,diff] at z
    rw [z]
  by_cases agree : ∀ v i, C (inr (v,i)) ↔ a v
  · have e (p : V × Fin d) : C (inr p) ↔ a p.1 := agree p.1 p.2
    rw [Fintype.sum_prod_type] at po
    simp only [agree,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum,
      Nat.odd_mul] at po
    have h := strong a po.2
    have z : 1 ≤ d - 2 := by have := po.1; rw [Nat.odd_iff] at this; omega
    have g : 2*d ≤ ∑ p, R p := by simpa only [R,e] using h
    exact (g.trans (Nat.le_mul_of_pos_left _ z)).trans (Nat.le_add_left _ _)
  · push Not at agree
    obtain ⟨v,i,h⟩ := agree
    have e : L v i = 2 := by
      simp only [L,Fintype.sum_bool,same]
      rw [dpos (by tauto : ¬ (a v ↔ C (inr (v,i))))]
    have t := single_le_sum (f := L v) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have u := single_le_sum (f := fun v => ∑ i, L v i) (fun _ _ => Nat.zero_le _) (mem_univ v)
    have := Nat.mul_le_mul_left (d-2) two
    omega

lemma select (r : V × Fin d → V × Fin d) (inv : Function.Involutive r)
    (free : ∀ x, r x ≠ x) (strong : Strong r) (hd : 2 ≤ d) :
    ∃ f : V × Bool → V × Fin d, Function.Injective f ∧ (∀ x, (f x).1 = x.1) ∧
      ∀ x, ∃ y, f y = r (f x) := by
  have sym (x y) : wt r x y = wt r y x := by
    cases x <;> cases y <;> simp only [wt]
    rename_i p q
    simp only [show r p = q ↔ r q = p from ⟨fun h => h ▸ inv p,fun h => h ▸ inv q⟩]
  let H : SimpleGraph (Node V d) := {
    Adj := fun x y => wt r x y ≠ 0
    symm := ⟨fun x y => by rw [sym]; exact id⟩
    loopless := ⟨by intro x; cases x <;> simp [wt,free]⟩ }
  obtain ⟨m,mi,ma⟩ := weighted H (wt r) sym (fun _ _ e => e) (by omega : 0 < d)
    (rows r hd) (heavy r inv free strong hd)
  change ∀ x, wt r x (m x) ≠ 0 at ma
  have st (s : V × Bool) : ∃ p : V × Fin d, m (inl s) = inr p ∧ p.1 = s.1 := by
    have h := ma (inl s)
    cases e : m (inl s) with
    | inl t => simp [e,wt] at h
    | inr p => exact ⟨p,rfl,by simpa [e,wt,eq_comm] using h⟩
  choose f hf fst using st
  refine ⟨f,fun x y e => inl.inj (mi.injective (by rw [hf,hf,e])),fst,?_⟩
  intro s
  have back : m (inr (f s)) = inl s := by rw [← hf,mi _]
  let p := r (f s)
  have h := ma (inr p)
  cases e : m (inr p) with
  | inl t =>
    exact ⟨t,inr.inj ((hf t).symm.trans (by rw [← e,mi _]))⟩
  | inr q =>
    have eq : r p = q := by by_contra hn; simp [e,wt,hn] at h
    have eq' : q = f s := eq.symm.trans (inv _)
    rw [eq'] at e
    have := mi (inr p)
    rw [e,back] at this
    contradiction

-- The two orientations of an alternating cycle are distinct permutation orbits.
lemma color {P : Type} [Fintype P] (a b : P → P) (ia : Function.Involutive a)
    (ib : Function.Involutive b) (fa : ∀ x, a x ≠ x) (fb : ∀ x, b x ≠ x) :
    ∃ c : P → Prop, (∀ x, c (a x) ↔ ¬ c x) ∧ (∀ x, c (b x) ↔ ¬ c x) := by
  let f : Equiv.Perm P := ⟨fun x => b (a x),fun x => a (b x),
    fun x => by simp [ib _,ia _],fun x => by simp [ia _,ib _]⟩
  have no (n : ℕ) (x : P) : (f^n) x ≠ a x := by
    induction n using Nat.twoStepInduction generalizing x with
    | zero => exact (fa x).symm
    | one => rw [pow_one]; exact fb _
    | more n ih _ =>
      rw [pow_succ',Equiv.Perm.mul_apply,pow_succ,Equiv.Perm.mul_apply]
      intro h
      apply ih (f x)
      apply f.injective
      rw [h]
      change a x = b (a (a (b (a x))))
      rw [ia _,ib _]
  let Q := Quotient (Equiv.Perm.SameCycle.setoid f)
  let q : P → Q := Quotient.mk _
  let : Fintype Q := Fintype.ofFinite Q
  let e := Fintype.equivFin Q
  have sep (x) : e (q x) ≠ e (q (a x)) := by
    intro h
    have sc : f.SameCycle x (a x) := Quotient.exact (e.injective h)
    obtain ⟨n,hn⟩ := sc.exists_nat_pow_eq
    exact no n x hn
  have step (x) : q x = q (f x) := Quotient.sound (show f.SameCycle x (f x) from ⟨1,by simp⟩)
  let c (x : P) := e (q x) < e (q (a x))
  have flip (x) : c (a x) ↔ ¬ c x := by
    unfold c; rw [ia _]; have := sep x; omega
  refine ⟨c,flip,fun x => ?_⟩
  have eq (y) : q (b y) = q (a y) := by
    simpa only [show f (a y) = b y from congrArg b (ia y)] using (step (a y)).symm
  rw [← flip x]
  unfold c
  rw [eq x,ia _,← eq (b x),ib _]

lemma orient (r : V × Fin d → V × Fin d) (inv : Function.Involutive r)
    (free : ∀ x, r x ≠ x) (strong : Strong r) (hd : 2 ≤ d) :
    ∃ p q : V → Fin d, (∀ v, p v ≠ q v) ∧
      ∀ v w, (r (v,q v)).1 = w ↔ (r (w,p w)).1 = v := by
  obtain ⟨f,inj,fst,closed⟩ := select r inv free strong hd
  choose b hb using closed
  have ib : Function.Involutive b := fun x => inj (by rw [hb,hb,inv _])
  have fb (x) : b x ≠ x := fun h => free (f x) ((hb x).symm.trans (congrArg f h))
  let a (x : V × Bool) := (x.1,!x.2)
  obtain ⟨c,flip,opp⟩ := color a b (by intro x; simp [a]) ib (by rintro ⟨v,t⟩; cases t <;> simp [a]) fb
  have good (v) : ∃ i, c (v,i) := by
    by_cases h : c (v,true)
    · exact ⟨true,h⟩
    exact ⟨false,(flip (v,true)).mpr h⟩
  choose t ht using good
  let s (v : V) := (v,t v)
  have eq (x : V × Bool) : c x → x = s x.1 := by
    rintro h
    have bad : ¬ c (a (s x.1)) := fun h' => (flip _).mp h' (ht _)
    rcases x with ⟨v,i⟩
    simp only [s,a] at *
    cases i <;> cases e : t v <;> simp [e] at * <;> contradiction
  have eq' (x : V × Bool) (h : ¬ c x) : x = a (s x.1) := by
    have e := eq (a x) ((flip x).mpr h)
    simpa [a] using congrArg a e
  have rev (x : V × Bool) : (r (f x)).1 = (b x).1 := by rw [← hb,fst]
  refine ⟨fun v => (f (a (s v))).2,fun v => (f (s v)).2,?_,?_⟩
  · intro v h
    have e := inj (show f (a (s v)) = f (s v) from Prod.ext (by rw [fst,fst]) h)
    exact (flip _).mp (e.symm ▸ (show c (s v) from ht v)) (ht v)
  · intro v w
    have e (x : V × Bool) : (x.1,(f x).2) = f x := Prod.ext (fst x).symm rfl
    change (r ((s v).1,(f (s v)).2)).1 = w ↔
      (r ((a (s w)).1,(f (a (s w))).2)).1 = v
    rw [e,e,rev,rev]
    constructor
    · intro h
      have g := eq' (b (s v)) (fun u => (opp _).mp u (ht v))
      rw [h] at g
      rw [← g,ib _]
    · intro h
      have g := eq (b (a (s w))) ((opp _).mpr (fun u => (flip _).mp u (ht w)))
      rw [h] at g
      rw [← g,ib _]

variable {S : Finset ℕ} {n : ℕ → Fin d → ℕ}
abbrev Double (S : Finset ℕ) := ↥S × Bool

def target (S : Finset ℕ) (n : ℕ → Fin d → ℕ) (x : ↥S) (b : Bool) (i : Fin d) :
    Double S := if h : n x i ∈ S then (⟨n x i,h⟩,b) else (x,!b)

lemma mirror (hn : ∀ x y, y ∈ N x ↔ G.Adj x y)
    (nb : ∀ x y, y ∈ N x ↔ ∃ i, n x i = y)
    (inj : ∀ x, Function.Injective (n x)) (S : Finset ℕ) :
    ∃ r : Double S × Fin d → Double S × Fin d, Function.Involutive r ∧
      (∀ p, r p ≠ p) ∧ (∀ x b i, (r ((x,b),i)).1 = target S n x b i) ∧
      ∀ (x : ↥S) b i, n x i ∈ S → n (n x i) (r ((x,b),i)).2 = x := by
  have adj (x i) : G.Adj x (n x i) := (hn _ _).mp ((nb _ _).mpr ⟨i,rfl⟩)
  have rev (x i) : ∃ j, n (n x i) j = x := (nb _ _).mp ((hn _ _).mpr (adj x i).symm)
  choose j hj using rev
  let r : Double S × Fin d → Double S × Fin d := fun p =>
    (target S n p.1.1 p.1.2 p.2, if n p.1.1 p.2 ∈ S then j p.1.1 p.2 else p.2)
  refine ⟨r,?_,?_,fun _ _ _ => rfl,?_⟩
  · rintro ⟨⟨x,b⟩,i⟩
    have jj : j (n x i) (j x i) = i := by
      apply inj x
      have h := hj (n x i) (j x i)
      rwa [hj x i] at h
    by_cases h : n x i ∈ S
    · simp [r,target,h,hj,jj,x.property]
    · simp [r,target,h]
  · rintro ⟨⟨x,b⟩,i⟩ e
    have t : target S n x b i = (x,b) := congrArg Prod.fst e
    by_cases h : n x i ∈ S
    · exact (adj x i).ne (congrArg (fun z : Double S => z.1.val) (by
        simpa [target,h] using t.symm : (x,b) = (⟨n x i,h⟩,b)))
    · simp [target,h] at t
  · intro x b i h
    simp [r,h,hj]

lemma count (nb : ∀ x y, y ∈ N x ↔ ∃ i, n x i = y)
    (inj : ∀ x, Function.Injective (n x)) (A : Finset ℕ) (sub : A ⊆ S) :
    ∑ x : ↥S, ∑ i, bit (x.val ∈ A ∧ n x i ∉ A) = cut N A := by
  have h (x : ℕ) : ∑ i, bit (x ∈ A ∧ n x i ∉ A) =
      if x ∈ A then (N x \ A).card else 0 := by
    by_cases hx : x ∈ A
    · have e : N x \ A = (univ.filter fun i => n x i ∉ A).image (n x) := by
        ext y
        simp only [mem_sdiff,nb,mem_image,mem_filter,mem_univ,true_and]
        grind
      simpa [bit,hx,e,card_image_of_injective _ (inj x)] using
        (sum_boole (R := ℕ) (fun i => n x i ∉ A) univ)
    · simp [bit,hx]
  change ∑ x ∈ S.attach, ∑ i, bit (x.val ∈ A ∧ n x i ∉ A) = _
  rw [sum_attach S (fun x => ∑ i, bit (x ∈ A ∧ n x i ∉ A))]
  simp_rw [h]
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]; rfl

-- An odd set separates the two copies of at least one vertex. Count the
-- boundary of the separated vertices, charging both directions of every edge.
lemma strongDouble (lb : ∀ A : Finset ℕ, A.Nonempty → d ≤ cut N A)
    (nb : ∀ x y, y ∈ N x ↔ ∃ i, n x i = y)
    (inj : ∀ x, Function.Injective (n x))
    (r : Double S × Fin d → Double S × Fin d) (inv : Function.Involutive r)
    (fst : ∀ x b i, (r ((x,b),i)).1 = target S n x b i)
    (back : ∀ (x : ↥S) b i, n x i ∈ S → n (n x i) (r ((x,b),i)).2 = x) :
    Strong r := by
  intro a odd
  let A := S.filter fun x => ∃ h : x ∈ S, ¬ (a (⟨x,h⟩,true) ↔ a (⟨x,h⟩,false))
  have sub : A ⊆ S := filter_subset _ _
  have mem (x : ↥S) : x.val ∈ A ↔ ¬ (a (x,true) ↔ a (x,false)) := by
    simp [A,x.property]
  have ne : A.Nonempty := by
    by_contra h
    have eq (x : ↥S) : a (x,true) ↔ a (x,false) :=
      by_contra fun e => h ⟨x.val,(mem x).mpr e⟩
    rw [Fintype.sum_prod_type] at odd
    simp only [Fintype.sum_bool,eq,sum_add_distrib] at odd
    exact (Nat.not_even_iff_odd.mpr odd) ⟨_,rfl⟩
  let B (p : Double S × Fin d) := bit (p.1.1.val ∈ A ∧ n p.1.1 p.2 ∉ A)
  let D (p : Double S × Fin d) := diff (a p.1) (a (r p).1)
  have tot : ∑ p, B p = 2*cut N A := by
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,B,sum_add_distrib,count nb inj A sub,two_mul]
  have est (x : ↥S) (i : Fin d) :
      ∑ b, (B ((x,b),i) + B (r ((x,b),i))) ≤ 2*∑ b, D ((x,b),i) := by
    by_cases h : n x i ∈ S
    · let y : ↥S := ⟨n x i,h⟩
      have e (b) : (r ((x,b),i)).1 = (y,b) := by rw [fst]; simp [target,h,y]
      have m : n x i ∈ A ↔ ¬ (a (y,true) ↔ a (y,false)) := mem y
      simp only [Fintype.sum_bool,B,D,e,show y.val = n x i from rfl, back x _ i h,
        mem x,m,bit,diff]
      grind
    · have e (b) : (r ((x,b),i)).1 = (x,!b) := by rw [fst]; simp [target,h]
      simp only [Fintype.sum_bool,B,D,e,mem x,Bool.not_true,Bool.not_false,bit,diff]
      grind
  have all : ∑ p, (B p + B (r p)) ≤ 2*∑ p, D p := by
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type D,
      Fintype.sum_prod_type, mul_sum]
    apply sum_le_sum; intro x _
    rw [sum_comm,sum_comm (f := fun b i => D ((x,b),i)), mul_sum]
    exact sum_le_sum fun i _ => est x i
  rw [sum_add_distrib,show ∑ p, B (r p) = ∑ p, B p from Equiv.sum_comp (show _ ≃ _ from ⟨r,r,inv,inv⟩) B,tot] at all
  have := lb A ne
  change 2*d ≤ ∑ p, D p
  omega

lemma degree (con : G.Connected) (hn : ∀ x y, y ∈ N x ↔ G.Adj x y)
    (reg : ∀ x, (N x).card = d) : 2 ≤ d := by
  obtain ⟨v,_,y,hy⟩ := exits con hn {0} (by simp)
  have a := (hn _ _).mp (mem_sdiff.mp hy).1
  obtain ⟨x,hx,z,hz⟩ := exits con hn {v,y} (by simp)
  obtain ⟨hz,out⟩ := mem_sdiff.mp hz
  have inside : ∃ t ∈ N x, t ∈ ({v,y} : Finset ℕ) := by
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨y,(hn _ _).mpr a,by simp⟩
    · exact ⟨v,(hn _ _).mpr a.symm,by simp⟩
  obtain ⟨t,ht,ht'⟩ := inside
  have neq : z ≠ t := fun e => out (e.symm ▸ ht')
  rw [← reg x]
  exact one_lt_card.mpr ⟨z,hz,t,ht,neq⟩

theorem solve (G : SimpleGraph ℕ) (con : G.Connected)
    (loc : ∀ v, (G.neighborSet v).Finite) (tr : ∀ v w, ∃ f : G ≃g G, f v = w)
    (S : Finset ℕ) : ∃ p q : ℕ → ℕ,
    (∀ v ∈ S, G.Adj v (p v) ∧ G.Adj v (q v) ∧ p v ≠ q v) ∧
    ∀ v ∈ S, ∀ w ∈ S, q v = w ↔ p w = v := by
  let N (x : ℕ) := (loc x).toFinset
  let d := (N 0).card
  have hn (x y) : y ∈ N x ↔ G.Adj x y := by simp [N]
  have reg (x) : (N x).card = d := by
    obtain ⟨f,hf⟩ := tr 0 x
    have eq : N x = (N 0).image f := by
      ext y
      obtain ⟨y,rfl⟩ := f.surjective y
      rw [← hf,hn,mem_image]
      simp [hn,f.injective.eq_iff,f.map_rel_iff]
    rw [eq,card_image_of_injective _ f.injective]
  let e (x) : Fin d ≃ ↥(N x) := (Fintype.equivFinOfCardEq (by simpa using reg x)).symm
  let n (x) (i : Fin d) := (e x i).val
  have nb (x y) : y ∈ N x ↔ ∃ i, n x i = y := by
    constructor
    · intro h
      exact ⟨(e x).symm ⟨y,h⟩,by simp [n]⟩
    · rintro ⟨i,rfl⟩; exact (e x i).property
  have inj (x) : Function.Injective (n x) := fun _ _ h => (e x).injective (Subtype.ext h)
  obtain ⟨r,inv,free,fst,back⟩ := mirror hn nb inj S
  obtain ⟨p,q,ne,link⟩ := orient r inv free
    (strongDouble (lower con hn reg tr) nb inj r inv fst back) (degree con hn reg)
  let pick (f : Double S → Fin d) (v : ℕ) := if h : v ∈ S then n v (f (⟨v,h⟩,true)) else v
  have adj (v i) : G.Adj v (n v i) := (hn _ _).mp ((nb _ _).mpr ⟨i,rfl⟩)
  refine ⟨pick p,pick q,?_,?_⟩
  · intro v hv
    simp only [pick,dif_pos hv]
    exact ⟨adj _ _,adj _ _,(inj v).ne (ne _)⟩
  intro v hv w hw
  have eq (x y : ↥S) (i : Fin d) :
      (r ((x,true),i)).1 = (y,true) ↔ n x i = y := by
    rw [fst]
    by_cases h : n x i ∈ S
    · simp [target,h,Subtype.ext_iff]
    · have : n x i ≠ y := fun e => h (e.symm ▸ y.property)
      simp [target,h,this]
  simp only [pick,dif_pos hv,dif_pos hw]
  exact (eq ⟨v,hv⟩ ⟨w,hw⟩ _).symm.trans
    ((link (⟨v,hv⟩,true) (⟨w,hw⟩,true)).trans (eq _ _ _))
end Patch

theorem OMA.solution : OMA.R_mo_440608_R1.H1 := Patch.solve
