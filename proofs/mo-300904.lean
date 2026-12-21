import OMAStatements.S_mo_300904
import Mathlib

-- Problem: mo-300904
-- Upstream: https://mathoverflow.net/questions/300904
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_300904
open OMA.S_mo_300904

lemma zeroD {l : List ℕ} {i : ℕ} (h : l.length ≤ i) : l.getD i 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

def test (a b : Bool) (i : Fin 5) : Prop :=
  let m := if a then [1,1] else [2]
  let l := partS4 i
  if b then IsVertStrip m l 2 else IsHorizStrip m l 2

def small (a b : Bool) (i : Fin 5) : Prop :=
  let m := if a then [1,1] else [2]
  let l := partS4 i
  (∀ j : Fin 4, m.getD j.val 0 ≤ l.getD j.val 0) ∧ l.sum = m.sum + 2 ∧
  ∀ j : Fin 4, if b then l.getD j.val 0 ≤ m.getD j.val 0 + 1 else l.getD (j.val+1) 0 ≤ m.getD j.val 0

instance (a b : Bool) (i : Fin 5) : Decidable (small a b i) := by
  unfold small
  dsimp only
  infer_instance

lemma bound (P : ℕ → Prop) (h : ∀ j, 4 ≤ j → P j) :
    (∀ j, P j) ↔ ∀ j : Fin 4, P j.val :=
  ⟨fun f j => f _, fun f j => if hj : j < 4 then f ⟨j,hj⟩ else h j (by omega)⟩

lemma reduceTest (a b : Bool) (i : Fin 5) : test a b i ↔ small a b i := by
  have hl : (partS4 i).length ≤ 4 := by fin_cases i <;> decide
  have hm : (if a then [1,1] else [2] : List ℕ).length ≤ 4 := by cases a <;> decide
  cases b <;> simp only [test,small,Bool.false_eq_true,if_false,if_true,IsVertStrip,
    IsHorizStrip,PartSubset] <;> apply and_congr (bound _ (by
      intro j hj
      rw [zeroD (hm.trans hj)]
      exact Nat.zero_le _)) <;> apply and_congr_right <;> intro _ <;> apply bound <;>
      intro j hj <;> rw [zeroD (l := partS4 i) (by omega)] <;> exact Nat.zero_le _
lemma orth00 : charInner (Equiv.Perm (Fin 4)) (irrepS4 0) (irrepS4 0) = 24 := by decide +kernel
lemma orth01 : charInner (Equiv.Perm (Fin 4)) (irrepS4 0) (irrepS4 1) = 0 := by decide +kernel
lemma orth02 : charInner (Equiv.Perm (Fin 4)) (irrepS4 0) (irrepS4 2) = 0 := by decide +kernel
lemma orth03 : charInner (Equiv.Perm (Fin 4)) (irrepS4 0) (irrepS4 3) = 0 := by decide +kernel
lemma orth04 : charInner (Equiv.Perm (Fin 4)) (irrepS4 0) (irrepS4 4) = 0 := by decide +kernel
lemma orth10 : charInner (Equiv.Perm (Fin 4)) (irrepS4 1) (irrepS4 0) = 0 := by decide +kernel
lemma orth11 : charInner (Equiv.Perm (Fin 4)) (irrepS4 1) (irrepS4 1) = 24 := by decide +kernel
lemma orth12 : charInner (Equiv.Perm (Fin 4)) (irrepS4 1) (irrepS4 2) = 0 := by decide +kernel
lemma orth13 : charInner (Equiv.Perm (Fin 4)) (irrepS4 1) (irrepS4 3) = 0 := by decide +kernel
lemma orth14 : charInner (Equiv.Perm (Fin 4)) (irrepS4 1) (irrepS4 4) = 0 := by decide +kernel
lemma orth20 : charInner (Equiv.Perm (Fin 4)) (irrepS4 2) (irrepS4 0) = 0 := by decide +kernel
lemma orth21 : charInner (Equiv.Perm (Fin 4)) (irrepS4 2) (irrepS4 1) = 0 := by decide +kernel
lemma orth22 : charInner (Equiv.Perm (Fin 4)) (irrepS4 2) (irrepS4 2) = 24 := by decide +kernel
lemma orth23 : charInner (Equiv.Perm (Fin 4)) (irrepS4 2) (irrepS4 3) = 0 := by decide +kernel
lemma orth24 : charInner (Equiv.Perm (Fin 4)) (irrepS4 2) (irrepS4 4) = 0 := by decide +kernel
lemma orth30 : charInner (Equiv.Perm (Fin 4)) (irrepS4 3) (irrepS4 0) = 0 := by decide +kernel
lemma orth31 : charInner (Equiv.Perm (Fin 4)) (irrepS4 3) (irrepS4 1) = 0 := by decide +kernel
lemma orth32 : charInner (Equiv.Perm (Fin 4)) (irrepS4 3) (irrepS4 2) = 0 := by decide +kernel
lemma orth33 : charInner (Equiv.Perm (Fin 4)) (irrepS4 3) (irrepS4 3) = 24 := by decide +kernel
lemma orth34 : charInner (Equiv.Perm (Fin 4)) (irrepS4 3) (irrepS4 4) = 0 := by decide +kernel
lemma orth40 : charInner (Equiv.Perm (Fin 4)) (irrepS4 4) (irrepS4 0) = 0 := by decide +kernel
lemma orth41 : charInner (Equiv.Perm (Fin 4)) (irrepS4 4) (irrepS4 1) = 0 := by decide +kernel
lemma orth42 : charInner (Equiv.Perm (Fin 4)) (irrepS4 4) (irrepS4 2) = 0 := by decide +kernel
lemma orth43 : charInner (Equiv.Perm (Fin 4)) (irrepS4 4) (irrepS4 3) = 0 := by decide +kernel
lemma orth44 : charInner (Equiv.Perm (Fin 4)) (irrepS4 4) (irrepS4 4) = 24 := by decide +kernel
lemma brfalsefalse0 : charInner (Equiv.Perm (Fin 4)) (irrepS4 0) (indCharSum youngSubgroup22 (irrepS22 false false)) = (if small false false 0 then 96 else 0) := by decide +kernel
lemma brfalsefalse1 : charInner (Equiv.Perm (Fin 4)) (irrepS4 1) (indCharSum youngSubgroup22 (irrepS22 false false)) = (if small false false 1 then 96 else 0) := by decide +kernel
lemma brfalsefalse2 : charInner (Equiv.Perm (Fin 4)) (irrepS4 2) (indCharSum youngSubgroup22 (irrepS22 false false)) = (if small false false 2 then 96 else 0) := by decide +kernel
lemma brfalsefalse3 : charInner (Equiv.Perm (Fin 4)) (irrepS4 3) (indCharSum youngSubgroup22 (irrepS22 false false)) = (if small false false 3 then 96 else 0) := by decide +kernel
lemma brfalsefalse4 : charInner (Equiv.Perm (Fin 4)) (irrepS4 4) (indCharSum youngSubgroup22 (irrepS22 false false)) = (if small false false 4 then 96 else 0) := by decide +kernel
lemma brfalsetrue0 : charInner (Equiv.Perm (Fin 4)) (irrepS4 0) (indCharSum youngSubgroup22 (irrepS22 false true)) = (if small false true 0 then 96 else 0) := by decide +kernel
lemma brfalsetrue1 : charInner (Equiv.Perm (Fin 4)) (irrepS4 1) (indCharSum youngSubgroup22 (irrepS22 false true)) = (if small false true 1 then 96 else 0) := by decide +kernel
lemma brfalsetrue2 : charInner (Equiv.Perm (Fin 4)) (irrepS4 2) (indCharSum youngSubgroup22 (irrepS22 false true)) = (if small false true 2 then 96 else 0) := by decide +kernel
lemma brfalsetrue3 : charInner (Equiv.Perm (Fin 4)) (irrepS4 3) (indCharSum youngSubgroup22 (irrepS22 false true)) = (if small false true 3 then 96 else 0) := by decide +kernel
lemma brfalsetrue4 : charInner (Equiv.Perm (Fin 4)) (irrepS4 4) (indCharSum youngSubgroup22 (irrepS22 false true)) = (if small false true 4 then 96 else 0) := by decide +kernel
lemma brtruefalse0 : charInner (Equiv.Perm (Fin 4)) (irrepS4 0) (indCharSum youngSubgroup22 (irrepS22 true false)) = (if small true false 0 then 96 else 0) := by decide +kernel
lemma brtruefalse1 : charInner (Equiv.Perm (Fin 4)) (irrepS4 1) (indCharSum youngSubgroup22 (irrepS22 true false)) = (if small true false 1 then 96 else 0) := by decide +kernel
lemma brtruefalse2 : charInner (Equiv.Perm (Fin 4)) (irrepS4 2) (indCharSum youngSubgroup22 (irrepS22 true false)) = (if small true false 2 then 96 else 0) := by decide +kernel
lemma brtruefalse3 : charInner (Equiv.Perm (Fin 4)) (irrepS4 3) (indCharSum youngSubgroup22 (irrepS22 true false)) = (if small true false 3 then 96 else 0) := by decide +kernel
lemma brtruefalse4 : charInner (Equiv.Perm (Fin 4)) (irrepS4 4) (indCharSum youngSubgroup22 (irrepS22 true false)) = (if small true false 4 then 96 else 0) := by decide +kernel
lemma brtruetrue0 : charInner (Equiv.Perm (Fin 4)) (irrepS4 0) (indCharSum youngSubgroup22 (irrepS22 true true)) = (if small true true 0 then 96 else 0) := by decide +kernel
lemma brtruetrue1 : charInner (Equiv.Perm (Fin 4)) (irrepS4 1) (indCharSum youngSubgroup22 (irrepS22 true true)) = (if small true true 1 then 96 else 0) := by decide +kernel
lemma brtruetrue2 : charInner (Equiv.Perm (Fin 4)) (irrepS4 2) (indCharSum youngSubgroup22 (irrepS22 true true)) = (if small true true 2 then 96 else 0) := by decide +kernel
lemma brtruetrue3 : charInner (Equiv.Perm (Fin 4)) (irrepS4 3) (indCharSum youngSubgroup22 (irrepS22 true true)) = (if small true true 3 then 96 else 0) := by decide +kernel
lemma brtruetrue4 : charInner (Equiv.Perm (Fin 4)) (irrepS4 4) (indCharSum youngSubgroup22 (irrepS22 true true)) = (if small true true 4 then 96 else 0) := by decide +kernel
lemma frob (G : Type) [Group G] [Fintype G] (H : Subgroup G) [DecidablePred (· ∈ H)]
    (χ : G → ℤ) (ψ : H → ℤ) (hc : IsClassFun G χ) :
    charInner G χ (indCharSum H ψ) = (Fintype.card G : ℤ) * charInner H (fun h => χ h.1) ψ := by
  let f : G → ℤ := fun g => χ g * (if h : g⁻¹ ∈ H then ψ ⟨g⁻¹,h⟩ else 0)
  have he : ∑ g, f g = charInner H (fun h => χ h.1) ψ := by
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ H)]
    have hz : (∑ g : {g // g ∉ H}, f g) = 0 := by
      apply Finset.sum_eq_zero
      intro g _
      simp [f,g.property]
    rw [hz,add_zero]
    unfold charInner
    apply Finset.sum_congr rfl
    intro g _
    simp [f,g.property]
    exact Or.inl rfl
  unfold indCharSum
  rw [charInner]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (show (∑ _x : G, charInner H (fun h => χ h.1) ψ) = _ by simp)
  apply Finset.sum_congr rfl
  intro x _
  rw [← he, ← Equiv.sum_comp (MulAut.conj x).toEquiv f]
  apply Finset.sum_congr rfl
  intro g _
  change _ = f (x * g * x⁻¹)
  unfold f
  rw [hc x g]
  simp only [mul_inv_rev,inv_inv,mul_assoc]

lemma conjInv (G : Type) [Group G] [Fintype G] (H₁ H₂ : Subgroup G)
    [DecidablePred (· ∈ H₁)] [DecidablePred (· ∈ H₂)]
    (σ : G) (hconj : ∀ g : G, σ * g * σ⁻¹ ∈ H₂ ↔ g ∈ H₁)
    (ψ : H₁ → ℤ) (g : G) :
    indCharSum H₁ ψ g =
      indCharSum H₂ (fun h₂ => ψ ⟨σ⁻¹ * h₂.1 * σ, (hconj _).mp (by simp [mul_assoc, h₂.2])⟩) g := by
  unfold indCharSum
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ ?_
  intro x
  have e : σ * x * g * (σ * x)⁻¹ = σ * (x * g * x⁻¹) * σ⁻¹ := by group
  split <;> split
  · congr 1
    apply Subtype.ext
    dsimp
    group
  · rename_i h hn
    exact (hn (e.symm ▸ (hconj _).mpr h)).elim
  · rename_i hn h
    exact (hn ((hconj _).mp (e ▸ h))).elim
  · rfl

variable {m l : List ℕ} {r i j : ℕ} {T U : ℕ → ℕ → ℕ}

def cells (m l : List ℕ) :=
  (List.range l.length).flatMap fun i =>
    ((List.range (l.getD i 0 - m.getD i 0)).map fun k => (i,m.getD i 0 + k)).reverse

lemma read : revReadWord m l T = (cells m l).map fun x => T x.1 x.2 := by
  simp [cells,revReadWord,List.flatMap_def,
    Function.comp_def,List.map_reverse]
  rfl

lemma mem : (i,j) ∈ cells m l ↔ InSkew m l i j := by
  simp only [cells,List.mem_flatMap,List.mem_range,List.mem_reverse,List.mem_map,
    Prod.mk.injEq,InSkew]
  constructor
  · rintro ⟨a,_,k,h,rfl,rfl⟩
    omega
  · intro h
    have hi : i < l.length := by
      by_contra! hn
      rw [zeroD hn] at h
      omega
    exact ⟨i,hi,j-m.getD i 0,by omega,rfl,by omega⟩

lemma orderCells : (cells m l).Pairwise (fun x y => x.1 < y.1 ∨ x.1 = y.1 ∧ y.2 < x.2) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    rw [List.pairwise_reverse,List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => Or.inr ⟨rfl,Nat.add_lt_add_left h _⟩
  · apply List.pairwise_lt_range.imp
    intro a b h x hx y hy
    simp only [List.mem_reverse,List.mem_map] at hx hy
    obtain ⟨_,_,rfl⟩ := hx
    obtain ⟨_,_,rfl⟩ := hy
    exact Or.inl h

lemma sumRows (s : List ℕ) (n : ℕ) (h : s.length ≤ n) :
    ((List.range n).map fun a => s.getD a 0).sum = s.sum := by
  induction n generalizing s with
  | zero => simp at h; simp [h]
  | succ n ih =>
    rw [List.range_succ_eq_map]
    cases s with
    | nil => simp [List.getD_eq_getElem?_getD,Function.comp_def,List.map_const']
    | cons x s =>
      simp only [List.map_cons,List.sum_cons,List.map_map]
      congr 1
      exact ih s (by simpa using h)

lemma size (hs : PartSubset m l) : l.sum = m.sum + (cells m l).length := by
  have hm : ((List.range l.length).map fun a => m.getD a 0).sum = m.sum := by
    by_cases h : m.length ≤ l.length
    · exact sumRows _ _ h
    rw [← sumRows m m.length le_rfl]
    conv_rhs => rw [show m.length = l.length + (m.length-l.length) by omega,List.range_add]
    simp only [List.map_append,List.sum_append,List.map_map]
    symm
    rw [add_eq_left]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
    have hh := hs (l.length+k)
    rw [zeroD (by omega : l.length ≤ l.length+k)] at hh
    exact Nat.eq_zero_of_le_zero hh
  simp only [cells,List.length_flatMap,List.length_reverse,List.length_map,List.length_range]
  rw [← hm,← List.sum_map_add,← sumRows l l.length le_rfl]
  congr 1
  apply List.map_inj_left.mpr
  intro a _
  exact (Nat.add_sub_of_le (hs a)).symm

lemma outside (h : IsSkewSSYT m l T) (hn : ¬ InSkew m l i j) : T i j = 0 :=
  Nat.eq_zero_of_not_pos (mt (h.1 i j).mpr hn)

lemma uniq (h : IsSkewSSYT m l T) (g : IsSkewSSYT m l U)
    (e : revReadWord m l T = revReadWord m l U) : T = U := by
  rw [read,read] at e
  funext a b
  by_cases ha : InSkew m l a b
  · exact List.map_inj_left.mp e (a,b) (mem.mpr ha)
  · rw [outside h ha,outside g ha]

lemma posWord (h : IsSkewSSYT m l T) : ∀ a ∈ revReadWord m l T, 0 < a := by
  rw [read]
  intro a ha
  obtain ⟨⟨x,y⟩,hx,rfl⟩ := List.mem_map.mp ha
  exact (h.1 x y).mp (mem.mp hx)

lemma anti (h : IsPartition l) (hij : i ≤ j) : l.getD j 0 ≤ l.getD i 0 := by
  rcases hij.eq_or_lt with rfl | hij
  · exact le_rfl
  by_cases hj : j < l.length
  · have hi := hij.trans hj
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj]
      using (show l[j] ≤ l[i] from List.pairwise_iff_getElem.mp h.2 i j hi hj hij)
  rw [zeroD (by omega : l.length ≤ j)]
  exact Nat.zero_le _

lemma ones (h : IsLRTableau m l [r] T) :
    revReadWord m l T = List.replicate r 1 := by
  have hc : (revReadWord m l T).count 1 = r := h.2.1 1 le_rfl
  have hall : ∀ b ∈ revReadWord m l T, 1 = b := by
    intro b hb
    have hp := posWord h.1 b hb
    by_contra hn
    have hh := List.count_pos_iff.mpr hb
    rw [h.2.1 b hp,zeroD (by simp; omega)] at hh
    omega
  have he := List.count_eq_length.mpr hall
  rw [← hc,he]
  exact List.eq_replicate_iff.mpr ⟨rfl,fun x hx => (hall x hx).symm⟩

lemma horiz (hm : IsPartition m) (hl : IsPartition l) (hs : PartSubset m l) :
    ((∃ T, IsLRTableau m l [r] T) ↔ IsHorizStrip m l r) ∧
    (∀ T U, IsLRTableau m l [r] T → IsLRTableau m l [r] U → T = U) := by
  refine ⟨⟨?_,?_⟩,fun _ _ h g => uniq h.1 g.1 ((ones h).trans (ones g).symm)⟩
  · rintro ⟨V,h⟩
    have he := ones h
    rw [read] at he
    have hv (a b) (ha : InSkew m l a b) : V a b = 1 :=
      (List.eq_replicate_iff.mp he).2 _ (List.mem_map.mpr ⟨(a,b),mem.mpr ha,rfl⟩)
    have len := congrArg List.length he
    simp only [List.length_map,List.length_replicate] at len
    refine ⟨hs,by rw [size hs,len],?_⟩
    intro a
    by_contra! hn
    have x : InSkew m l a (m.getD a 0) := ⟨le_rfl,hn.trans_le (anti hl (Nat.le_succ a))⟩
    have y : InSkew m l (a+1) (m.getD a 0) := ⟨anti hm (Nat.le_succ a),hn⟩
    have hh := h.1.2.2 _ _ _ x y (by omega)
    rw [hv _ _ x,hv _ _ y] at hh
    omega
  · rintro ⟨_,hsum,hcol⟩
    classical
    let V := fun a b => if InSkew m l a b then 1 else 0
    have len : (cells m l).length = r := by have := size hs; omega
    have he : revReadWord m l V = List.replicate r 1 := by
      rw [read]
      apply List.eq_replicate_iff.mpr
      refine ⟨by simpa only [List.length_map] using len,?_⟩
      intro x hx
      obtain ⟨⟨a,b⟩,ha,rfl⟩ := List.mem_map.mp hx
      exact if_pos (mem.mp ha)
    refine ⟨V,⟨?_,?_,?_⟩,?_,?_⟩
    · intro a b
      by_cases hh : InSkew m l a b <;> simp [V,hh]
    · intro a b c hb hc _
      simp [V,hb,hc]
    · intro a b c ha hb hab
      exact (ha.1.not_gt (hb.2.trans_le ((anti hl hab).trans (hcol a)))).elim
    · intro a ha
      rw [he]
      by_cases e : a = 1
      · subst a; simp
      · rw [zeroD (by simp; omega)]
        simp [List.count_replicate,Ne.symm e]
    · rw [he]
      intro k _ a ha
      simp [List.count_replicate,show a ≠ 0 by omega]

def seqn (n : ℕ) := (List.range n).map Nat.succ

lemma cnt (a n : ℕ) : (seqn n).count (a+1) = if a < n then 1 else 0 := by
  exact (List.count_map_of_injective _ _ Nat.succ_injective a).trans List.count_range

lemma colCnt (a n : ℕ) : (List.replicate n 1).getD a 0 = if a < n then 1 else 0 := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_replicate]
  split <;> rfl

lemma seqWord (h : IsLRTableau m l (List.replicate r 1) T) :
    revReadWord m l T = seqn r := by
  let w := revReadWord m l T
  have hc (a : ℕ) : w.count (a+1) = if a < r then 1 else 0 :=
    (h.2.1 (a+1) (by omega)).trans (colCnt a r)
  have he (k : ℕ) (hk : k ≤ w.length) : w.take k = seqn k := by
    induction k with
    | zero => simp [seqn]
    | succ k ih =>
      have hi := ih (by omega)
      have hpos : 0 < w[k] := posWord h.1 _ (List.getElem_mem hk)
      obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have ht := List.take_succ_eq_append_getElem hk
      rw [hi,ha] at ht
      have hh := List.Sublist.count_le (a+1) (List.take_sublist (k+1) w)
      rw [ht,List.count_append,cnt,hc] at hh
      simp only [List.count_singleton_self] at hh
      have hka : k ≤ a := by split_ifs at hh <;> omega
      have e : a = k := by
        by_contra hn
        obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
        have hl : (w.take (k+1)).count (b+1+1) ≤ (w.take (k+1)).count (b+1) :=
          h.2.2 _ hk _ (by omega)
        rw [ht,List.count_append,List.count_append,cnt,cnt] at hl
        simp [show ¬ b < k by omega,show ¬ b+1 < k by omega] at hl
      rw [ht,e]
      simp [seqn,List.range_succ]
  have hw := he w.length le_rfl
  rw [List.take_length] at hw
  have e : w.length = r := by
    have hh (a : ℕ) := hc a
    conv at hh => intro a; lhs; rw [hw,cnt]
    have h₁ := hh r
    have h₂ := hh w.length
    split_ifs at h₁ h₂ <;> omega
  exact hw.trans (congrArg seqn e)

lemma before {a b c d : ℕ} (x : InSkew m l a b) (y : InSkew m l c d)
    (h : a < c ∨ a = c ∧ d < b) : (cells m l).idxOf (a,b) < (cells m l).idxOf (c,d) := by
  have hx := List.idxOf_lt_length_iff.mpr (mem.mpr x)
  have hy := List.idxOf_lt_length_iff.mpr (mem.mpr y)
  rcases lt_trichotomy ((cells m l).idxOf (a,b)) ((cells m l).idxOf (c,d)) with hh|hh|hh
  · exact hh
  · have eq := List.getElem_idxOf hx
    simp only [hh,List.getElem_idxOf hy] at eq
    simp at eq
    omega
  · have ho := List.pairwise_iff_getElem.mp orderCells _ _ hy hx hh
    rw [List.getElem_idxOf hy,List.getElem_idxOf hx] at ho
    dsimp at ho
    omega

lemma vert (hs : PartSubset m l) :
    ((∃ T, IsLRTableau m l (List.replicate r 1) T) ↔ IsVertStrip m l r) ∧
    (∀ T U, IsLRTableau m l (List.replicate r 1) T →
      IsLRTableau m l (List.replicate r 1) U → T = U) := by
  refine ⟨⟨?_,?_⟩,fun _ _ h g => uniq h.1 g.1 ((seqWord h).trans (seqWord g).symm)⟩
  · rintro ⟨V,h⟩
    have he := seqWord h
    rw [read,seqn] at he
    have len := congrArg List.length he
    simp only [List.length_map,List.length_range] at len
    have hv (a b) (x : InSkew m l a b) : V a b = (cells m l).idxOf (a,b) + 1 := by
      have hx := List.idxOf_lt_length_iff.mpr (mem.mpr x)
      have hh := congrArg (fun w : List ℕ => w[(cells m l).idxOf (a,b)]?) he
      simp only [List.getElem?_map,List.getElem?_eq_getElem hx,List.getElem_idxOf hx,
        List.getElem?_eq_getElem (show (cells m l).idxOf (a,b) < (List.range r).length by simpa [len] using hx),
        List.getElem_range,Option.map_some,Option.some.injEq] at hh
      exact hh
    refine ⟨hs,by rw [size hs,len],?_⟩
    intro a
    by_contra! hn
    have x : InSkew m l a (m.getD a 0) := ⟨le_rfl,by omega⟩
    have y : InSkew m l a (m.getD a 0+1) := ⟨by omega,hn⟩
    have hh := h.1.2.1 _ _ _ x y (by omega)
    rw [hv _ _ x,hv _ _ y] at hh
    have := before y x (by omega)
    omega
  · rintro ⟨_,hsum,hrow⟩
    classical
    let V := fun a b => if InSkew m l a b then (cells m l).idxOf (a,b) + 1 else 0
    have len : (cells m l).length = r := by have := size hs; omega
    have nd : (cells m l).Nodup := by
      apply orderCells.imp
      intro x y h e
      subst y
      simp at h
    have he : revReadWord m l V = seqn r := by
      rw [read,seqn,← len]
      apply List.ext_getElem
      · simp
      intro a ha _
      simp only [List.length_map] at ha
      have hm := List.getElem_mem (l := cells m l) ha
      have hp := mem.mp (show ((cells m l)[a].1,(cells m l)[a].2) ∈ cells m l from hm)
      simp only [List.getElem_map,List.getElem_range,V,if_pos hp,Prod.mk.eta,nd.idxOf_getElem]
    refine ⟨V,⟨?_,?_,?_⟩,?_,?_⟩
    · intro a b
      by_cases hh : InSkew m l a b <;> simp [V,hh]
    · intro a b c hb hc _
      have := hrow a
      unfold InSkew at hb hc
      have : b = c := by omega
      exact this ▸ le_rfl
    · intro a b c ha hb hab
      simpa [V,ha,hb] using before ha hb (Or.inl hab)
    · intro a ha
      obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
      rw [he,cnt,Nat.succ_sub_one,colCnt]
    · rw [he]
      intro k _ a ha
      obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
      have ht : (seqn r).take k = seqn (min k r) := by simp [seqn,← List.map_take,List.take_range]
      rw [ht,cnt,cnt]
      split_ifs <;> omega

lemma diag (a b : ℕ) : InSkew [2,1] [3,2,1] a b ↔
    (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 0) := by
  rw [← mem,show cells [2,1] [3,2,1] = [(0,2),(1,1),(2,0)] by decide]
  simp

def tab (n a b : ℕ) := if a+b = 2 then if a = n then 2 else 1 else 0

lemma std (n : ℕ) : IsSkewSSYT [2,1] [3,2,1] (tab n) := by
  refine ⟨?_,?_,?_⟩
  · intro a b
    rw [diag]
    unfold tab
    split_ifs <;> omega
  · intro a b c hb hc _
    rw [diag] at hb hc
    have e : b = c := by omega
    rw [e]
  · intro a b c ha hb hab
    rw [diag] at ha hb
    omega

lemma word3 (V : ℕ → ℕ → ℕ) : revReadWord [2,1] [3,2,1] V = [V 0 2,V 1 1,V 2 0] := by
  rw [read,show cells [2,1] [3,2,1] = [(0,2),(1,1),(2,0)] by decide]
  rfl

lemma content3 (n : ℕ) (hn : n ≤ 2) : HasContent [2,1] [3,2,1] (tab n) [2,1] := by
  intro a ha
  rw [word3]
  by_cases e : a ≤ 2
  · interval_cases a <;> interval_cases n <;> decide
  rw [zeroD (by simp; omega)]
  apply List.count_eq_zero_of_not_mem
  interval_cases n <;> simp [tab] <;> omega

lemma good (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 2) : IsLRTableau [2,1] [3,2,1] [2,1] (tab n) := by
  refine ⟨std n,content3 n hu,?_⟩
  intro k hk a ha
  by_cases e : a = 1
  · subst a
    rw [word3] at hk ⊢
    change k ≤ 3 at hk
    interval_cases n <;> interval_cases k <;> decide
  have hh := List.Sublist.count_le (a+1) (List.take_sublist k (revReadWord [2,1] [3,2,1] (tab n)))
  rw [content3 n hu _ (by omega),zeroD (by simp; omega)] at hh
  exact hh.trans (Nat.zero_le _)

lemma both (V : ℕ → ℕ → ℕ) (h : IsLRTableau [2,1] [3,2,1] [2,1] V) :
    V = tab 1 ∨ V = tab 2 := by
  have hc : (revReadWord [2,1] [3,2,1] V).count 1 = 2 := h.2.1 1 le_rfl
  have hd : (revReadWord [2,1] [3,2,1] V).count 2 = 1 := h.2.1 2 (by decide)
  have hl := h.2.2 1 (by rw [word3]; simp) 1 le_rfl
  rw [word3] at hc hd hl
  suffices [V 0 2,V 1 1,V 2 0] = [1,2,1] ∨ [V 0 2,V 1 1,V 2 0] = [1,1,2] by
    rcases this with e|e
    · left; apply uniq h.1 (std 1); rw [word3,word3,e]; rfl
    · right; apply uniq h.1 (std 2); rw [word3,word3,e]; rfl
  simp [List.count_cons] at hc hd hl ⊢
  split_ifs at hc hd hl <;> omega

lemma bridge (a b : Bool) (i : Fin 5) :
    charInner (Equiv.Perm (Fin 4)) (irrepS4 i) (indCharSum youngSubgroup22 (irrepS22 a b)) =
      if small a b i then 96 else 0 := by
  cases a <;> cases b <;> fin_cases i
  · exact brfalsefalse0
  · exact brfalsefalse1
  · exact brfalsefalse2
  · exact brfalsefalse3
  · exact brfalsefalse4
  · exact brfalsetrue0
  · exact brfalsetrue1
  · exact brfalsetrue2
  · exact brfalsetrue3
  · exact brfalsetrue4
  · exact brtruefalse0
  · exact brtruefalse1
  · exact brtruefalse2
  · exact brtruefalse3
  · exact brtruefalse4
  · exact brtruetrue0
  · exact brtruetrue1
  · exact brtruetrue2
  · exact brtruetrue3
  · exact brtruetrue4

end OMA.Aux_mo_300904

open OMA.Aux_mo_300904 in
theorem OMA.solution : type_of% @OMA.S_mo_300904.main := by
  refine ⟨frob,conjInv,fun _ _ _ hm hl hs _ => horiz hm hl hs,
    fun _ _ _ _ _ hs _ => vert hs,?_,?_,?_,?_⟩
  · refine ⟨tab 1,tab 2,?_,good 1 le_rfl (by decide),good 2 (by decide) le_rfl,both⟩
    intro e
    have := congrFun (congrFun e 1) 1
    contradiction
  · refine ⟨tab 0,std 0,content3 0 (by decide),?_⟩
    rw [word3]
    intro h
    exact absurd (h 1 (by decide) 1 le_rfl) (by decide)
  · intro i j
    fin_cases i <;> fin_cases j
    · exact orth00
    · exact orth01
    · exact orth02
    · exact orth03
    · exact orth04
    · exact orth10
    · exact orth11
    · exact orth12
    · exact orth13
    · exact orth14
    · exact orth20
    · exact orth21
    · exact orth22
    · exact orth23
    · exact orth24
    · exact orth30
    · exact orth31
    · exact orth32
    · exact orth33
    · exact orth34
    · exact orth40
    · exact orth41
    · exact orth42
    · exact orth43
    · exact orth44
  · intro a b i
    dsimp only
    rw [bridge]
    exact ⟨fun h => if_pos ((reduceTest a b i).mp h),
      fun h => if_neg (mt (reduceTest a b i).mpr h)⟩
