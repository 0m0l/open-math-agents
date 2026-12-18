import OMAStatements.S_mo_381201
import Mathlib
open OMA.S_mo_381201
universe u
private theorem mem_graph {b a : Ordinal.{u}} {f : Ordinal.{u} → ZFSet.{u}} {v : ZFSet.{u}} : ZFSet.pair a.toZFSet v ∈ graph b f ↔ a < b ∧ f a = v := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := ZFSet.mem_range.mp h
    obtain ⟨he,hv⟩ := ZFSet.pair_inj.mp hi
    have e := Ordinal.toZFSet_injective he
    exact ⟨e ▸ i.property,e ▸ hv⟩
  · rintro ⟨ha,rfl⟩
    exact ZFSet.mem_range.mpr ⟨⟨a,ha⟩,rfl⟩
set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_381201.main := by
  classical
  intro M trans inst hp hi hm j k fixed moved
  let base := graph k (fun a => stage a ∅)
  let F := fun (c : ZFSet) => insert (ZFSet.pair k.toZFSet (stage k c)) base
  have jp (x y : ZFSet) : (j (ZFSet.pair x y) : ZFSet) = ZFSet.pair (j x) (j y) := by
    have h := j.map_fun Op.pair ![x,y]
    have e : j ∘ ![x,y] = ![j x,j y] := by ext i; fin_cases i <;> rfl
    rw [e] at h
    exact (congrArg Subtype.val h).trans (hp _ _)
  have ji (x y : ZFSet) : (j (insert x y) : ZFSet) = insert (j x : ZFSet) (j y : ZFSet) := by
    have h := j.map_fun Op.ins ![x,y]
    have e : j ∘ ![x,y] = ![j x,j y] := by ext i; fin_cases i <;> rfl
    rw [e] at h
    exact (congrArg Subtype.val h).trans (hi _ _)
  have ne : k.toZFSet ≠ (j k.toZFSet : ZFSet) := by intro e; rw [← e] at moved; exact ZFSet.mem_irrefl _ moved
  have same (c v : ZFSet) : entry (j (F c)) k 0 v ↔ entry (j base) k 0 v := by
    unfold F entry
    rw [ji,jp]
    have he : (fun y : ZFSet => ZFSet.pair k.toZFSet y ∈ insert (ZFSet.pair (j k.toZFSet) (j (stage k c))) (j base : ZFSet)) = (fun y => ZFSet.pair k.toZFSet y ∈ (j base : ZFSet)) := by
      funext y; apply propext; simp [ZFSet.mem_insert_iff,ZFSet.pair_inj,ne]
    have valEq {f g x : ZFSet} (e : (fun y => ZFSet.pair x y ∈ f) = (fun y => ZFSet.pair x y ∈ g)) : value f x = value g x := by
      let ev (P : ZFSet → Prop) := if h : ∃ y, P y then Classical.choose h else ∅
      exact congrArg ev e
    rw [valEq he]
  have shape (c : ZFSet) : F c = graph (k+1) (fun a => stage a (if a = k then c else ∅)) := by
    ext x
    rw [ZFSet.mem_insert_iff]
    change (_ ∨ x ∈ ZFSet.range _) ↔ x ∈ ZFSet.range _
    simp only [ZFSet.mem_range]
    constructor
    · rintro (rfl | ⟨i,rfl⟩)
      · exact ⟨⟨k,Order.lt_succ k⟩,by simp⟩
      · exact ⟨⟨i.val,lt_trans i.property (Order.lt_succ k)⟩,by simp [ne_of_lt (show i.val < k from i.property)]⟩
    · rintro ⟨i,rfl⟩
      by_cases h : i.val = k
      · left; simp [h]
      · right
        exact ⟨⟨i.val,lt_of_le_of_ne (Order.lt_succ_iff.mp i.property) h⟩,by simp [h]⟩
  let v := fun (c : ZFSet) => graph (Ordinal.omega k) fun _ => c
  have own (c : ZFSet) : entry (F c) k 0 (v c) := by
    rw [shape]
    unfold entry
    have vg (a b : Ordinal) (f : Ordinal → ZFSet) (h : a < b) : value (graph b f) a.toZFSet = f a := by
      unfold value
      have ex : ∃ y, ZFSet.pair a.toZFSet y ∈ graph b f := ⟨f a, mem_graph.mpr ⟨h,rfl⟩⟩
      rw [dif_pos ex]
      exact (mem_graph.mp (Classical.choose_spec ex)).2.symm
    rw [vg k (k+1) (fun a => stage a (if a = k then c else ∅)) (Order.lt_succ k)]
    simp only [if_pos rfl]
    exact vg _ _ _ (Ordinal.omega_pos _)
  have unique (c d : ZFSet) (h : entry (j base) k 0 (v c)) (g : entry (j base) k 0 (v d)) : c = d := by
    have e := h.symm.trans g
    have hx : ZFSet.pair (0 : Ordinal).toZFSet c ∈ v c := mem_graph.mpr ⟨Ordinal.omega_pos _,rfl⟩
    rw [e] at hx
    exact (mem_graph.mp hx).2.symm
  by_contra! bad
  have get (c : ZFSet) (hc : c = (0 : Ordinal).toZFSet ∨ c = (1 : Ordinal).toZFSet) : entry (j base) k 0 (v c) := by
    apply (same c (v c)).mp
    apply bad (F c) _ (v c) (own c)
    refine ⟨_,shape c,?_⟩
    intro a ha hl
    refine ⟨_,rfl,fun i _ => ⟨_,rfl,fun t _ => ?_⟩⟩
    have h0 := Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega_pos a)
    have h1 := Ordinal.toZFSet_mem_toZFSet_iff.mpr (show (1 : Ordinal) < Ordinal.omega a from lt_of_lt_of_le (by simpa using (Ordinal.natCast_lt_omega0 1 : (1 : ℕ) < Ordinal.omega0.{_})) (Ordinal.omega_le_omega.mpr (show 0 ≤ a from zero_le)))
    change (if a = k then c else ∅) ∈ _
    split
    · rcases hc with rfl | rfl
      · exact h0
      · exact h1
    · simpa using h0
  have eq := unique _ _ (get _ (Or.inl rfl)) (get _ (Or.inr rfl))
  exact zero_ne_one (Ordinal.toZFSet_injective eq)
