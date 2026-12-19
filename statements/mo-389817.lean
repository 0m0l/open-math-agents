import Mathlib

/-!
# Counting Reed–Muller evaluations with no consecutive ones
Source: https://mathoverflow.net/questions/389817
The ordering is any Gray path, with no edge from the last word back to the first.
The proposed exact answer uses inclusion–exclusion and binary matrix ranks.
-/
namespace OMA.S_mo_389817

abbrev Point (m : ℕ) := Fin m → ZMod 2
abbrev Monomial (m r : ℕ) := {s : Finset (Fin m) // s.card ≤ r}

def column {m r : ℕ} (x : Point m) (s : Monomial m r) : ZMod 2 :=
  ∏ j ∈ s.val, x j

def word {m r : ℕ} (order : Fin (2^m) ≃ Point m)
    (a : Monomial m r → ZMod 2) (i : Fin (2^m)) : ZMod 2 :=
  ∑ s, a s * column (order i) s

def gray {m : ℕ} (order : Fin (2^m) ≃ Point m) : Prop :=
  ∀ i j, i.val + 1 = j.val →
    (Finset.univ.filter (fun k => order i k ≠ order j k)).card = 1

abbrev Edge (m : ℕ) := {i : Fin (2^m) // i.val + 1 < 2^m}

def rightEnd {m : ℕ} (e : Edge m) : Fin (2^m) := ⟨e.val.val+1,e.property⟩

noncomputable def code {m : ℕ} (r : ℕ) (order : Fin (2^m) ≃ Point m) :=
  Finset.univ.image (word (r:=r) order)

noncomputable def endpointRank {m : ℕ} (r : ℕ) (order : Fin (2^m) ≃ Point m)
    (edges : Finset (Edge m)) : ℕ :=
  Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
    ((fun i => column (r:=r) (order i)) '' ((↑(edges.image Subtype.val ∪ edges.image rightEnd)) : Set (Fin (2^m)))))

theorem main : ∀ (m r : ℕ) (order : Fin (2^m) ≃ Point m), gray order →
    (((code r order).filter (fun w => ∀ e : Edge m,
      ¬ (w e.val = 1 ∧ w (rightEnd e) = 1))).card : ℤ) =
    ∑ edges : Finset (Edge m), (-1 : ℤ)^edges.card *
      2^(Fintype.card (Monomial m r) - endpointRank r order edges) := by
  sorry

end OMA.S_mo_389817
