import OMAStatements.S_mo_421395
import Mathlib.Order.WellFounded

namespace OMA.SchubertProof

private theorem index_gap {k n : ℕ} {f : Fin k → Fin n} (hf : StrictMono f)
    (i j : Fin k) (hij : i ≤ j) :
    (f i).val + j.val ≤ (f j).val + i.val := by
  have step (d : ℕ) (j : Fin k) (hj : j.val = i.val + d) :
      (f i).val + d ≤ (f j).val := by
    induction d generalizing j with
    | zero =>
      have h : j = i := Fin.ext (by omega)
      simp [h]
    | succ d ih =>
      let p : Fin k := ⟨i.val + d, by have := j.isLt; omega⟩
      have hp : p < j := by
        change i.val + d < j.val
        omega
      have hl := ih p rfl
      have hr : (f p).val < (f j).val := hf hp
      omega
  have h : i.val ≤ j.val := hij
  have hgap := step (j.val - i.val) j (by omega)
  omega

private theorem index_le {k n : ℕ} {f : Fin k → Fin n} (hf : StrictMono f)
    (i : Fin k) : i.val ≤ (f i).val := by
  let z : Fin k := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  have h := index_gap hf z i (Nat.zero_le i.val)
  change (f z).val + i.val ≤ (f i).val + 0 at h
  omega

private def diagram {k n : ℕ} (f : Fin k → Fin n) (hf : StrictMono f) :
    {l : Fin k → ℕ // (∀ i, l i ≤ n - k) ∧ Antitone l} :=
  ⟨fun i => (f i.rev).val - i.rev.val, by
    constructor
    · intro i
      let j : Fin k := ⟨k - 1, by have := i.isLt; omega⟩
      have hle : i.rev ≤ j := by
        change i.rev.val ≤ k - 1
        have := i.rev.isLt
        omega
      have h := index_gap hf i.rev j hle
      change (f i.rev).val + (k - 1) ≤ (f j).val + i.rev.val at h
      have hj := (f j).isLt
      change (f i.rev).val - i.rev.val ≤ n - k
      omega
    · intro i j hij
      have h := index_gap hf j.rev i.rev (Fin.rev_le_rev.mpr hij)
      change (f j.rev).val - j.rev.val ≤ (f i.rev).val - i.rev.val
      omega⟩

private def indices {k n : ℕ} (hkn : k ≤ n)
    (l : {l : Fin k → ℕ // (∀ i, l i ≤ n - k) ∧ Antitone l}) (i : Fin k) : Fin n :=
  ⟨l.val i.rev + i.val, by
    have := l.property.1 i.rev
    have := i.isLt
    omega⟩

private theorem indices_strictMono {k n : ℕ} (hkn : k ≤ n)
    (l : {l : Fin k → ℕ // (∀ i, l i ≤ n - k) ∧ Antitone l}) :
    StrictMono (indices hkn l) := by
  intro i j hij
  have h := l.property.2 (Fin.rev_le_rev.mpr hij.le)
  change l.val i.rev + i.val < l.val j.rev + j.val
  have hv : i.val < j.val := hij
  omega

end OMA.SchubertProof

open OMA.SchubertProof in
theorem OMA.solution : type_of% @OMA.S_mo_421395.main := by
  intro k n hkn
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro l m heq
    have himage : Finset.univ.image (indices hkn l) = Finset.univ.image (indices hkn m) :=
      congrArg Subtype.val heq
    have hrange : Set.range (indices hkn l) = Set.range (indices hkn m) := by
      simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
        congrArg (fun s : Finset (Fin n) => (s : Set (Fin n))) himage
    have hf := ((indices_strictMono hkn l).range_inj (indices_strictMono hkn m)).mp hrange
    apply Subtype.ext
    funext i
    have hv := congrArg (fun f : Fin k → Fin n => (f i.rev).val) hf
    change l.val i.rev.rev + i.rev.val = m.val i.rev.rev + i.rev.val at hv
    exact Nat.add_right_cancel (by simpa only [Fin.rev_rev] using hv)
  · intro s
    let e := s.val.orderEmbOfFin s.property
    have he : StrictMono e := e.strictMono
    refine ⟨diagram e he, Subtype.ext ?_⟩
    change Finset.univ.image (indices hkn (diagram e he)) = s.val
    have hf : indices hkn (diagram e he) = (e : Fin k → Fin n) := by
      funext i
      apply Fin.ext
      change (e i.rev.rev).val - i.rev.rev.val + i.val = (e i).val
      rw [Fin.rev_rev, Nat.sub_add_cancel (index_le he i)]
    rw [hf]
    apply Finset.coe_injective
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
      Finset.range_orderEmbOfFin s.val s.property
  · rw [Finset.card_powersetCard, Finset.card_fin]
