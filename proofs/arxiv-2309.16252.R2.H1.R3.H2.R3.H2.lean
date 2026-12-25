import OMAReductions.R_arxiv_2309_16252_R2_H1_R3_H2_R3
import Mathlib

-- Step arxiv-2309.16252.R2.H1.R3.H2.R3.H2: hypothesis H2 of reduction arxiv-2309.16252.R2.H1.R3.H2.R3
-- Credit: @wholien

/-!
Act on the first m letters, then diagonally on all full blocks of length m,
then diagonally on a shifted grid. The shift bridges each boundary and covers
the final partial block. A nontrivial block through zero therefore contains
every letter. Jordan's theorem applies to a three-cycle in the first copy.
-/
namespace ThreeCopies
open Equiv Equiv.Perm MulAction
open scoped Pointwise
variable {m n : ℕ}

noncomputable def extend {α : Type} [Fintype α] [DecidableEq α] (e : α ↪ Fin n) :
    alternatingGroup α →* alternatingGroup (Fin n) :=
  ((viaEmbeddingHom e).comp (alternatingGroup α).subtype).codRestrict _ (by
    intro g
    rw [mem_alternatingGroup]
    change sign (g.val.viaEmbedding e) = 1
    unfold viaEmbedding
    rw [sign_extendDomain]
    exact mem_alternatingGroup.mp g.property)

abbrev Row (m n d : ℕ) := {i : Fin n // d + m*i.val + m ≤ n}

def grid (m n d : ℕ) : Row m n d × Fin m ↪ Fin n where
  toFun p := ⟨d + m*p.1.val.val + p.2.val, by have := p.1.property; omega⟩
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    have e : d + m*i.val.val + a.val = d + m*j.val.val + b.val := congrArg Fin.val h
    have hi : i.val.val = j.val.val := by
      rcases lt_trichotomy i.val.val j.val.val with l|l|l
      · have := Nat.mul_le_mul_left m l; rw [Nat.mul_succ] at this; omega
      · exact l
      · have := Nat.mul_le_mul_left m l; rw [Nat.mul_succ] at this; omega
    have : i = j := Subtype.ext (Fin.ext hi)
    subst j
    exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel e))

noncomputable def diagonal (m n d : ℕ) : alternatingGroup (Fin m) →* alternatingGroup (Fin n) :=
  let f : alternatingGroup (Fin m) →* Perm (Row m n d × Fin m) :=
    { toFun := fun g => prodCongrRight (fun _ => g.val)
      map_one' := Perm.ext fun _ => rfl
      map_mul' := fun _ _ => Perm.ext fun _ => rfl }
  (extend (grid m n d)).comp (f.codRestrict _ (by
    intro g
    rw [mem_alternatingGroup]
    change sign (prodCongrRight (fun _ : Row m n d => g.val)) = 1
    simp [sign_prodCongrRight, mem_alternatingGroup.mp g.property]))

lemma move (hm : 5 ≤ m) (a b : Fin m) (z : ℕ) (hz : z ≠ a.val) (hz' : z ≠ b.val)
    (hab : a ≠ b) : ∃ g : alternatingGroup (Fin m), g.val a = b ∧
      g.val.IsThreeCycle ∧ ∀ i : Fin m, i.val = z → g.val i = i := by
  obtain ⟨c,_,hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({a.val,b.val,z} : Finset ℕ)) (t := Finset.range m) (by
      rw [Finset.card_range]; exact lt_of_le_of_lt (Finset.card_insert_le ..) (by
        have := Finset.card_insert_le b.val ({z} : Finset ℕ); simp only [Finset.card_singleton] at this; omega))
  rename_i hmem
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  let t : Fin m := ⟨c, Finset.mem_range.mp hmem⟩
  have hat : a ≠ t := fun h => hc.1 (congrArg Fin.val h.symm)
  have hbt : b ≠ t := fun h => hc.2.1 (congrArg Fin.val h.symm)
  have h3 := isThreeCycle_swap_mul_swap_same hat hab hbt.symm
  refine ⟨⟨_,h3.mem_alternatingGroup⟩,?_,h3,?_⟩
  · change (swap a t * swap a b) a = b
    rw [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hab.symm hbt]
  · intro i hi
    have hia : i ≠ a := fun h => hz (hi.symm.trans (congrArg Fin.val h))
    have hib : i ≠ b := fun h => hz' (hi.symm.trans (congrArg Fin.val h))
    have hit : i ≠ t := fun h => hc.2.2 ((congrArg Fin.val h.symm).trans hi)
    change (swap a t * swap a b) i = i
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hia hib, swap_apply_of_ne_of_ne hia hit]

lemma fill {G : Subgroup (Perm (Fin n))} {B : Set (Fin n)} (hB : IsBlock G B)
    {g : Perm (Fin n)} (hg : g ∈ G) {a b : Fin n} (ha : a ∈ B) (hga : g a ∈ B)
    (hb : b ∈ B) : g b ∈ B := by
  let u : G := ⟨g,hg⟩
  have h : u • b ∈ u • B := Set.smul_mem_smul_set hb
  rw [hB.smul_eq_of_mem (g := u) ha hga] at h
  exact h

lemma cover (hm : 5 ≤ m) (x : Fin n) (hx : m ≤ x.val) :
    ∃ d, (d = 0 ∨ d = max 1 (n % m)) ∧ ∃ i : Row m n d, ∃ j : Fin m,
      grid m n d (i,j) = x ∧ (grid m n d (i,⟨0,by omega⟩)).val < x.val := by
  have pos : 0 < m := by omega
  let q := x.val / m
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le pos).mpr (by simpa)
  have qn : q ≤ x.val := Nat.div_le_self ..
  have ex : m*q + x.val % m = x.val := Nat.div_add_mod ..
  have er := Nat.mod_lt x.val pos
  by_cases h : m*q < x.val ∧ m*q + m ≤ n
  · refine ⟨0,Or.inl rfl,⟨⟨q,by omega⟩,by change 0 + m*q + m ≤ n; omega⟩,
      ⟨x.val % m,er⟩,Fin.ext (by change 0 + m*q + x.val % m = x.val; omega),?_⟩
    change 0 + m*q + 0 < x.val; omega
  let d := max 1 (n % m)
  have hd : d < m := by have := Nat.mod_lt n pos; unfold d; omega
  have hdn : m*q + d ≤ n := by
    have en := Nat.div_add_mod n m
    have le : q ≤ n / m := Nat.div_le_div_right (Nat.le_of_lt x.isLt)
    have := Nat.mul_le_mul_left m le
    unfold d; omega
  have hdx : x.val < m*q + d := by
    by_cases h' : m*q < x.val
    · have le : n / m < q+1 := (Nat.div_lt_iff_lt_mul pos).mpr (by rw [Nat.succ_mul,mul_comm q]; omega)
      have := Nat.mul_le_mul_left m (Nat.le_of_lt_succ le)
      have := Nat.div_add_mod n m
      unfold d; omega
    · unfold d; omega
  have e : m*(q-1) + m = m*q := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hq]
  refine ⟨d,Or.inr rfl,⟨⟨q-1,by omega⟩,by change d + m*(q-1) + m ≤ n; omega⟩,
    ⟨x.val - (d + m*(q-1)),by omega⟩,Fin.ext ?_,?_⟩
  · change d + m*(q-1) + (x.val - (d + m*(q-1))) = x.val; omega
  · change d + m*(q-1) + 0 < x.val; omega

lemma diag_apply (d : ℕ) (i : Row m n d) (j : Fin m) (g : alternatingGroup (Fin m)) :
    (diagonal m n d g).val (grid m n d (i,j)) = grid m n d (i,g.val j) :=
  viaEmbedding_apply (prodCongrRight fun _ : Row m n d => g.val) (grid m n d) (i,j)

lemma diag_small (hm : 5 ≤ m) (hn : m + 2 ≤ n) (d : ℕ) (g : alternatingGroup (Fin m)) :
    ((diagonal m n d g).val ⟨0,by omega⟩).val < m := by
  by_cases h : d = 0
  · subst d
    let i : Row m n 0 := ⟨⟨0,by omega⟩,by simp; omega⟩
    let a : Fin m := ⟨0,by omega⟩
    have he : (⟨0,by omega⟩ : Fin n) = grid m n 0 (i,a) := by ext; simp [grid,i,a]
    rw [he, diag_apply]
    simp [grid,i]
  · let z : Fin n := ⟨0,by omega⟩
    have hz : z ∉ Set.range (grid m n d) := by
      rintro ⟨⟨i,j⟩,e⟩
      have he : d + m*i.val.val + j.val = 0 := congrArg Fin.val e
      omega
    have e : (diagonal m n d g).val z = z := viaEmbedding_apply_of_notMem
      (prodCongrRight fun _ : Row m n d => g.val) (grid m n d) z hz
    change ((diagonal m n d g).val z).val < m
    rw [e]; exact Nat.lt_of_lt_of_le (by decide : 0 < 5) hm

end ThreeCopies

open ThreeCopies Equiv Equiv.Perm MulAction

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_arxiv_2309_16252_R2_H1_R3_H2_R3.H2 := by
  intro m n hm hn
  let e : Fin m ↪ Fin n := Fin.castLEEmb (by omega)
  let f : Fin 3 → alternatingGroup (Fin m) →* alternatingGroup (Fin n) :=
    ![ThreeCopies.extend e, diagonal m n 0, diagonal m n (max 1 (n % m))]
  let H := ⨆ i, (f i).range
  let G := H.map (alternatingGroup (Fin n)).subtype
  have mem (i : Fin 3) (g : alternatingGroup (Fin m)) : (f i g).val ∈ G :=
    Subgroup.mem_map_of_mem _ ((le_iSup (fun j => (f j).range) i : (f i).range ≤ H)
      (show f i g ∈ (f i).range from ⟨g,rfl⟩))
  have small (g : alternatingGroup (Fin m)) : g.val.viaEmbedding e ∈ G := mem 0 g
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  have ab : a ≠ b := by intro h; have : 0 = (1 : ℕ) := congrArg Fin.val h; omega
  obtain ⟨g,hg,h3,_⟩ := move hm a b m (Ne.symm a.isLt.ne) (Ne.symm b.isLt.ne) ab
  have nf : e a ∉ fixedPoints G (Fin n) := by
    intro h
    have eq : g.val.viaEmbedding e (e a) = e a := h ⟨_,small g⟩
    rw [viaEmbedding_apply,hg] at eq
    exact ab (e.injective eq.symm)
  have prim : IsPreprimitive G (Fin n) := by
    apply IsPreprimitive.of_isTrivialBlock_of_notMem_fixedPoints nf
    intro B h0 hB
    by_cases hs : B.Subsingleton
    · exact Or.inl hs
    obtain ⟨y,hy,hya⟩ : ∃ y ∈ B, y ≠ e a := by
      by_contra! h
      exact hs (fun x hx y hy => (h x hx).trans (h y hy).symm)
    have base (x : Fin n) (hx : x.val < m) : x ∈ B := by
      by_cases h : x = e a
      · exact h.symm ▸ h0
      by_cases h' : x = y
      · exact h'.symm ▸ hy
      let j : Fin m := ⟨x.val,hx⟩
      obtain ⟨u,hu,_,fix⟩ := move hm a j y.val (fun h => hya (Fin.ext h))
        (fun h => h' (Fin.ext h.symm)) (fun h => ‹x ≠ e a› (congrArg e h.symm))
      have fy : u.val.viaEmbedding e y = y := by
        by_cases he : y ∈ Set.range e
        · obtain ⟨i,rfl⟩ := he
          rw [viaEmbedding_apply, fix i rfl]
        exact viaEmbedding_apply_of_notMem _ _ _ he
      have := fill hB (small u) hy (fy.symm ▸ hy) h0
      rw [viaEmbedding_apply,hu] at this
      exact this
    right
    apply Set.eq_univ_of_forall
    intro x
    induction x using WellFounded.induction (measure (fun x : Fin n => x.val)).wf with
    | h x ih =>
      by_cases hx : x.val < m
      · exact base x hx
      obtain ⟨d,hd,i,j,eq,lt⟩ := cover hm x (le_of_not_gt hx)
      have ne : a ≠ j := by intro h; subst j; rw [eq] at lt; exact lt_irrefl _ lt
      obtain ⟨u,hu,_,_⟩ := move hm a j m a.isLt.ne' j.isLt.ne' ne
      have hmem : (diagonal m n d u).val ∈ G := by
        rcases hd with rfl|rfl
        · exact mem 1 u
        · exact mem 2 u
      have h := fill hB hmem h0 (base _ (diag_small hm hn d u)) (ih (grid m n d (i,a)) lt)
      rw [diag_apply,hu,eq] at h
      exact h
  have hc : (g.val.viaEmbedding e).IsThreeCycle := by
    exact (@cycleType_extendDomain (Fin m) _ _ (Fin n) _ _ (Set.range e)
      (fun x => Classical.propDecidable (x ∈ Set.range e))
      (Equiv.ofInjective e e.injective) g.val).trans h3
  have incl := alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem prim hc (small g)
  refine ⟨f,eq_top_iff.mpr ?_⟩
  intro x _
  obtain ⟨y,hy,he⟩ := Subgroup.mem_map.mp (incl x.property)
  exact (show y = x from Subtype.ext he) ▸ hy
