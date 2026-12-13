import OMAStatements.S_mo_412664
import Mathlib

namespace OMA.W211

theorem prec_of_subset {n : ℕ} (x y : Finset (Fin n)) (hxy : x ⊆ y) :
    OMA.S_mo_412664.prec x y := by
  refine ⟨Finset.card_le_card hxy, ?_⟩
  intro k hx hy
  set f := x.orderEmbOfFin rfl
  set e := y.orderIsoOfFin rfl
  let φ : Fin x.card → Fin y.card := fun i =>
    e.symm ⟨f i, hxy (Finset.orderEmbOfFin_mem x rfl i)⟩
  have hφ : StrictMono φ := by
    intro i j hij
    have : f i < f j := f.strictMono hij
    exact e.symm.strictMono (by exact_mod_cast this)
  have key : ∀ d i : ℕ, ∀ h : i + d < x.card,
      (φ ⟨i, by omega⟩ : ℕ) + d ≤ φ ⟨i + d, h⟩ := by
    intro d
    induction d with
    | zero => intro i h; simp
    | succ d ih =>
      intro i h
      have h1 := ih i (by omega)
      have h2 : φ ⟨i + d, by omega⟩ < φ ⟨i + (d + 1), h⟩ :=
        hφ (by simp [Fin.lt_def])
      rw [Fin.lt_def] at h2
      omega
  have h3 := key k (x.card - 1 - k) (by omega)
  have h4 : (φ ⟨x.card - 1 - k + k, by omega⟩ : ℕ) < y.card := Fin.is_lt _
  have h5 : φ ⟨x.card - 1 - k, by omega⟩ ≤ ⟨y.card - 1 - k, by omega⟩ := by
    rw [Fin.le_def]; simp only; omega
  have h6 := e.monotone h5
  have h7 : e (φ ⟨x.card - 1 - k, by omega⟩) = ⟨f ⟨x.card - 1 - k, by omega⟩, hxy (Finset.orderEmbOfFin_mem x rfl _)⟩ := by
    simp [φ]
  rw [h7] at h6
  have h8 := Subtype.coe_le_coe.mpr h6
  simpa [e, f] using h8

end OMA.W211

theorem OMA.solution : type_of% @OMA.S_mo_412664.main := by
  intro n A hA
  have hA' : IsAntichain (· ⊆ ·) (SetLike.coe A) := by
    intro a ha b hb hab hsub
    exact hA ha hb hab (OMA.W211.prec_of_subset a b hsub)
  have := hA'.sperner
  simpa using this
