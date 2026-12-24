import OMAStatements.S_mo_288477
import Mathlib

namespace NormalProof
open OMA.S_mo_288477
variable {G H : Type} [Group G] [Fintype G] [DecidableEq G]
  [Group H] [Fintype H] [DecidableEq H]

lemma tables_nonempty : (tables G).Nonempty := by
  classical
  exact ⟨_, Finset.mem_image.mpr ⟨(Fintype.equivFin G).symm, Finset.mem_univ _, rfl⟩⟩

lemma least_mem : least G ∈ tables G := by
  unfold least
  rw [dif_pos tables_nonempty]
  exact Finset.min'_mem _ _

lemma table_iso {n m : ℕ} (e : Fin n ≃ G) (f : Fin m ≃ H)
    (h : table G e = table H f) : Nonempty (G ≃* H) := by
  have hn : n = m := by
    have := congrArg List.length h
    simpa [table] using this
  subst m
  have he (i j : Fin n) : e.symm (e i * e j) = f.symm (f i * f j) := by
    apply Fin.ext
    have hh := congrArg (fun l : List (List ℕ) => (l.getD i.val []).getD j.val 0) h
    simpa [table] using hh
  refine ⟨{ e.symm.trans f with map_mul' := ?_ }⟩
  intro x y
  have hh := he (e.symm x) (e.symm y)
  simpa using congrArg f hh

lemma transport {n : ℕ} (e : Fin n ≃ G) (a : G ≃* H) :
    table H (e.trans a.toEquiv) = table G e := by
  simp [table, ← map_mul]

lemma tables_iso (a : G ≃* H) : tables G = tables H := by
  have hc : Fintype.card G = Fintype.card H := Fintype.card_congr a.toEquiv
  unfold tables
  rw [← hc]
  ext t
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.trans a.toEquiv, transport e a⟩
  · rintro ⟨e, rfl⟩
    exact ⟨e.trans a.symm.toEquiv, transport e a.symm⟩

end NormalProof

theorem OMA.solution : type_of% @OMA.S_mo_288477.main := by
  intro G H _ _ _ _ _ _
  classical
  open OMA.S_mo_288477 in
    constructor
    · intro h
      have hl : least G = least H := by
        apply Encodable.encode_injective
        have hh := congrArg (fun s : String => s.toList.length) h
        simpa [normalForm] using hh
      obtain ⟨e, _, he⟩ := Finset.mem_image.mp (NormalProof.least_mem (G := G))
      obtain ⟨f, _, hf⟩ := Finset.mem_image.mp (NormalProof.least_mem (G := H))
      exact NormalProof.table_iso e f (he.trans (hl.trans hf.symm))
    · rintro ⟨a⟩
      have ht := NormalProof.tables_iso a
      have hl : least G = least H := by
        unfold least
        simp only [ht]
      simp only [normalForm, hl]
