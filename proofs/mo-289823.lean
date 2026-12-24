import OMAStatements.S_mo_289823
import Mathlib
namespace OMA_H_O
open OMA.S_mo_289823 OMA.S_mo_289823.StationaryHuge

def rel : {n : ℕ} → Fm n → Fm (n+1)
  | _, .eq i k => .eq i.castSucc k.castSucc
  | _, .mem i k => .mem i.castSucc k.castSucc
  | _, .neg p => .neg (rel p)
  | _, .conj p q => .conj (rel p) (rel q)
  | _, .ex p => .ex (.conj (.mem 0 (Fin.last _)) (rel p))

abbrev sn {n : ℕ} (v : Fin n → V) (a : V) : Fin (n+1) → V := Fin.snoc (α := fun _ => V) v a

lemma cons_sn {n : ℕ} (x : V) (v : Fin n → V) (a : V) :
    (Fin.cons x (sn v a) : Fin (n+2) → V) = sn (Fin.cons x v) a :=
  Fin.cons_snoc_eq_snoc_cons (β := V) x v a

lemma rel_sat (D : V → Prop) (a : V) (hD : ∀ x ∈ a, D x) : ∀ {n : ℕ} (p : Fm n) (v : Fin n → V),
    Sat D (rel p) (sn v a) ↔ Sat (fun x => x ∈ a) p v := by
  intro n p
  induction p with
  | eq i k => intro v; simp [rel, Sat, sn]
  | mem i k => intro v; simp [rel, Sat, sn]
  | neg p ih => intro v; exact not_congr (ih v)
  | conj p q ih1 ih2 => intro v; exact and_congr (ih1 v) (ih2 v)
  | ex p ih =>
    intro v
    change (∃ x, D x ∧ ((Fin.cons x (sn v a) : Fin _ → V) 0 ∈
      (Fin.cons x (sn v a) : Fin _ → V) (Fin.last _) ∧ Sat D (rel p) (Fin.cons x (sn v a)))) ↔
      ∃ x, x ∈ a ∧ Sat (fun x => x ∈ a) p (Fin.cons x v)
    refine exists_congr fun x => ?_
    rw [cons_sn, ih]
    have h1 : (sn (Fin.cons x v) a) (Fin.last _) = a := by simp [sn]
    have h0 : (sn (Fin.cons x v) a) 0 = x := by rw [← cons_sn]; rfl
    rw [h1, h0]
    exact ⟨fun h => h.2, fun h => ⟨hD x h.1, h⟩⟩

lemma refl {n : ℕ} (p : Fm n) : ∃ f : OrdinalV → OrdinalV, ∀ t, 0 < t → (∀ a < t, f a < t) →
    ∀ v : Fin n → V, (∀ i, level t (v i)) → (Sat (level t) p v ↔ Sat allSets p v) := by
  classical
  induction p with
  | eq i k => exact ⟨id, fun _ _ _ _ _ => Iff.rfl⟩
  | mem i k => exact ⟨id, fun _ _ _ _ _ => Iff.rfl⟩
  | neg p ih =>
    obtain ⟨f, hf⟩ := ih
    exact ⟨f, fun t h0 ht v hv => not_congr (hf t h0 ht v hv)⟩
  | conj p q ih1 ih2 =>
    obtain ⟨f, hf⟩ := ih1
    obtain ⟨g, hg⟩ := ih2
    exact ⟨fun a => max (f a) (g a), fun t h0 ht v hv => and_congr
      (hf t h0 (fun a ha => (le_max_left _ _).trans_lt (ht a ha)) v hv)
      (hg t h0 (fun a ha => (le_max_right _ _).trans_lt (ht a ha)) v hv)⟩
  | @ex n p ih =>
    obtain ⟨f, hf⟩ := ih
    let W : (Fin n → V) → OrdinalV := fun v =>
      if h : ∃ x, Sat allSets p (Fin.cons x v) then ZFSet.rank h.choose else 0
    let g : OrdinalV → OrdinalV := fun a =>
      ⨆ v : Fin n → (ZFSet.vonNeumann (Order.succ a) : V), W (fun i => (v i).val)
    refine ⟨fun a => max (f a) (g a), fun t h0 ht v hv => ?_⟩
    have hf' := hf t h0 (fun a ha => (le_max_left _ _).trans_lt (ht a ha))
    have hcons : ∀ x, level t x → ∀ i, level t ((Fin.cons x v : Fin (n+1) → V) i) := by
      intro x hx i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact hx
      · exact hv i
    constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨x, trivial, (hf' _ (hcons x hx)).1 h⟩
    · rintro ⟨x, _, h⟩
      have hex : ∃ x, Sat allSets p (Fin.cons x v) := ⟨x, h⟩
      let a : OrdinalV := Finset.univ.sup fun i => ZFSet.rank (v i)
      have ha : a < t := (Finset.sup_lt_iff (by simpa using h0)).2
        fun i _ => ZFSet.mem_vonNeumann.1 (hv i)
      have hva : ∀ i, v i ∈ ZFSet.vonNeumann (Order.succ a) := fun i =>
        ZFSet.mem_vonNeumann.2 (Order.lt_succ_iff.2
          (Finset.le_sup (f := fun i => ZFSet.rank (v i)) (Finset.mem_univ i)))
      have hW : W v ≤ g a :=
        Ordinal.le_iSup (fun v : Fin n → (ZFSet.vonNeumann (Order.succ a) : V) =>
          W (fun i => (v i).val)) (fun i => ⟨v i, hva i⟩)
      have hWv : W v = ZFSet.rank hex.choose := dif_pos hex
      have hlt : level t hex.choose := ZFSet.mem_vonNeumann.2 (by
        rw [← hWv]
        exact (hW.trans (le_max_right _ _)).trans_lt (ht a ha))
      exact ⟨hex.choose, hlt, (hf' _ (hcons _ hlt)).2 hex.choose_spec⟩
end OMA_H_O

open OMA.S_mo_289823.StationaryHuge OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_289823.main := by
  intro κ hS n p v hv
  obtain ⟨f, hf⟩ := refl p
  obtain ⟨t, ⟨hkt, M, j, htr, hM, hel, _, hfix, hV, _⟩, ht⟩ := hS f
  have hvt : ∀ i, level t (v i) := fun i =>
    ZFSet.mem_vonNeumann.2 ((ZFSet.mem_vonNeumann.1 (hv i)).trans hkt)
  rw [← hf t (lt_of_le_of_lt (zero_le) hkt) ht v hvt]
  have h1 := rel_sat allSets (ZFSet.vonNeumann κ.ord) (fun _ _ => trivial) p v
  have hMt : M (ZFSet.vonNeumann t) := hV ▸ hM _
  have h2 := rel_sat M (ZFSet.vonNeumann t) (htr _ hMt) p v
  have h3 := hel _ (rel p) (sn v (ZFSet.vonNeumann κ.ord))
  have h4 : j ∘ sn v (ZFSet.vonNeumann κ.ord) = sn v (ZFSet.vonNeumann t) := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [sn, hV]
    · simp [sn, hfix _ (hv i)]
  rw [h4] at h3
  exact h1.symm.trans (h3.trans h2)
