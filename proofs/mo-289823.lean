import OMAStatements.S_mo_289823
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_289823.StationaryHuge

def rel : {n : ℕ} → Fm n → Fm (n+1)
  | _, .eq i k => .eq i.castSucc k.castSucc
  | _, .mem i k => .mem i.castSucc k.castSucc
  | _, .neg p => .neg (rel p)
  | _, .conj p q => .conj (rel p) (rel q)
  | _, .ex p => .ex (.conj (.mem 0 (Fin.last _)) (rel p))

theorem sat_rel (D : V → Prop) (a : V) (hD : ∀ x ∈ a, D x) {n : ℕ} (p : Fm n) :
    ∀ v : Fin n → V, Sat D (rel p) (Fin.snoc (α := fun _ => V) v a) ↔ Sat (fun x => x ∈ a) p v := by
  induction p with
  | eq i k => intro v; simp [rel, Sat]
  | mem i k => intro v; simp [rel, Sat]
  | neg p ih => intro v; simp only [rel, Sat, ih]
  | conj p q ih1 ih2 => intro v; simp only [rel, Sat, ih1, ih2]
  | ex p ih =>
    intro v
    simp only [rel, Sat]
    refine exists_congr fun x => ?_
    have h1 : (Fin.cons x (Fin.snoc (α := fun _ => V) v a) : Fin _ → V)
        = Fin.snoc (α := fun _ => V) (Fin.cons x v : Fin _ → V) a :=
      Fin.cons_snoc_eq_snoc_cons x v a
    rw [h1, ih, Fin.snoc_last, ← h1, Fin.cons_zero]
    exact ⟨fun h => h.2, fun h => ⟨hD x h.1, h⟩⟩

abbrev Idx (a : OrdinalV) : Type 1 :=
  Σ n : ℕ, Fm (n+1) × (Fin n → {x : V // x ∈ ZFSet.vonNeumann (Order.succ a)})

open Classical in
noncomputable def wit {n : ℕ} (p : Fm (n+1)) (v : Fin n → V) : V :=
  if h : ∃ x, Sat allSets p (Fin.cons x v) then h.choose else ∅

noncomputable def F (a : OrdinalV) : OrdinalV :=
  ⨆ i : Idx a, (wit i.2.1 (fun k => (i.2.2 k).1)).rank

instance smallMem (y : V) : Small.{0} {x : V // x ∈ y} :=
  inferInstanceAs (Small.{0} y)

theorem elem (t : OrdinalV) (h0 : 0 < t) (ht : ∀ a < t, F a < t) {n : ℕ} (p : Fm n) :
    ∀ v : Fin n → V, (∀ i, level t (v i)) → (Sat (level t) p v ↔ Sat allSets p v) := by
  induction p with
  | eq i k => intro v _; rfl
  | mem i k => intro v _; rfl
  | neg p ih => intro v hv; simp only [Sat, ih v hv]
  | conj p q ih1 ih2 => intro v hv; simp only [Sat, ih1 v hv, ih2 v hv]
  | @ex n p ih =>
    intro v hv
    have hc : ∀ x, level t x → ∀ i, level t ((Fin.cons x v : Fin _ → V) i) := by
      intro x hx i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hx
      · simpa using hv i
    simp only [Sat]
    constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨x, trivial, (ih _ (hc x hx)).1 h⟩
    · rintro ⟨x, -, h⟩
      have hex : ∃ x, Sat allSets p (Fin.cons x v) := ⟨x, h⟩
      have hw : Sat allSets p (Fin.cons (wit p v) v) := by
        unfold wit; rw [dif_pos hex]; exact hex.choose_spec
      let a : OrdinalV := Finset.univ.sup fun i => (v i).rank
      have ha : a < t := (Finset.sup_lt_iff h0).2 fun i _ => ZFSet.mem_vonNeumann.1 (hv i)
      have hva : ∀ i, v i ∈ ZFSet.vonNeumann (Order.succ a) := fun i =>
        ZFSet.mem_vonNeumann.2 (Order.lt_succ_of_le
          (Finset.le_sup (f := fun i => (v i).rank) (Finset.mem_univ i)))
      have hle : (wit p v).rank ≤ F a :=
        le_ciSup (f := fun i : Idx a => (wit i.2.1 (fun k => (i.2.2 k).1)).rank)
          (Ordinal.bddAbove_of_small) ⟨n, p, fun i => ⟨v i, hva i⟩⟩
      have hl : level t (wit p v) := ZFSet.mem_vonNeumann.2 (hle.trans_lt (ht a ha))
      exact ⟨_, hl, (ih _ (hc _ hl)).2 hw⟩

end OMA_Helpers

open OMA.S_mo_289823.StationaryHuge OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_289823.main := by
  intro κ hκ n p v hv
  obtain ⟨t, ⟨hkt, M, j, htr, hjM, hel, -, hfix, hjV, -⟩, ht⟩ := hκ F
  have hvt : ∀ i, level t (v i) := fun i =>
    ZFSet.mem_vonNeumann.2 ((ZFSet.mem_vonNeumann.1 (hv i)).trans hkt)
  rw [← elem t (bot_le.trans_lt hkt) ht p v hvt]
  have h1 := sat_rel allSets (ZFSet.vonNeumann κ.ord) (fun _ _ => trivial) p v
  have hMt : M (ZFSet.vonNeumann t) := hjV ▸ hjM _
  have h2 := sat_rel M (ZFSet.vonNeumann t) (htr _ hMt) p v
  have h3 := hel _ (rel p) (Fin.snoc (α := fun _ => V) v (ZFSet.vonNeumann κ.ord))
  have h4 : j ∘ (Fin.snoc (α := fun _ => V) v (ZFSet.vonNeumann κ.ord))
      = Fin.snoc (α := fun _ => V) v (ZFSet.vonNeumann t) := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [hjV]
    · simp [hfix _ (hv i)]
  rw [h4] at h3
  exact h1.symm.trans (h3.trans h2)
