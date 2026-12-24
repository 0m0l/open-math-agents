import OMAStatements.S_mo_508574

open OMA.S_mo_508574

namespace OMA.P_mo_508574

def combine (B C : Basis) : Basis where
  code S := B.code S ⊕ C.code S
  sat S a := Sum.elim (B.sat S) (C.sat S) a
  iso S a D E M N e h := by
    cases a with
    | inl b => exact B.iso S b D E M N e h
    | inr c => exact C.iso S c D E M N e h
  rename S T i a := by
    cases a with
    | inl b =>
      obtain ⟨b', hb'⟩ := B.rename S T i b
      exact ⟨.inl b', hb'⟩
    | inr c =>
      obtain ⟨c', hc'⟩ := C.rename S T i c
      exact ⟨.inr c', hc'⟩

def mapStage {B C : Basis} (f : ∀ S, B.code S → C.code S) :
    (k : ℕ) → (S : Sig) → Stage B k S → Stage C k S
  | 0, S, a => f S a
  | k+1, S, a => show Step S (Stage C k) from
    match (show Step S (Stage B k) from a) with
    | .keep b => .keep (mapStage f k S b)
    | .eq b c => .eq b c
    | .pred b c => .pred b c
    | .prop b => .prop b
    | .graph n b v c => .graph n b v c
    | .rel n b v => .rel n b v
    | .neg b => .neg (mapStage f k S b)
    | .and b c => .and (mapStage f k S b) (mapStage f k S c)
    | .ex b => .ex (mapStage f k _ b)
    | .cut A b => .cut A (mapStage f k _ b)
    | .relativize u b => .relativize u (mapStage f k S b)
    | .subst b c => .subst (mapStage f k _ b) (mapStage f k _ c)

theorem eval_mapStage {B C : Basis} (f : ∀ S, B.code S → C.code S)
    (h : ∀ S a, C.sat S (f S a) = B.sat S a) (k : ℕ) (S : Sig) (a : Stage B k S) :
    eval C k S (mapStage f k S a) = eval B k S a := by
  induction k generalizing S with
  | zero => exact h S a
  | succ k ih =>
    change Step S (Stage B k) at a
    cases a <;> simp only [mapStage, eval, ih]

theorem spectrum_subset {B C : Basis} (f : ∀ S, B.code S → C.code S)
    (h : ∀ S a, C.sat S (f S a) = B.sat S a) (φ : Sentence) :
    spectrum φ C ⊆ spectrum φ B := by
  intro o ho
  refine ⟨ho.1, ?_⟩
  intro n k a v
  have htest := ho.2 n k (mapStage f k _ a) v
  rwa [eval_mapStage f h] at htest

theorem stationary_cof (a : Ordinal.{0}) (ha : Order.IsSuccLimit a) :
    Stationary {o | o.cof = a.cof} := by
  intro t ht
  let b := (Order.enum t ht.isCofinal a)
  refine ⟨b.val, ?_, b.property⟩
  exact Ordinal.cof_map_of_isNormal ht.isNormal_enum ha

end OMA.P_mo_508574

open OMA.P_mo_508574
open Ordinal Cardinal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508574.main) := by
  rintro ⟨φ, _, unbounded, cofinal⟩
  have hω₁ : Order.IsSuccLimit (ω₁ : Ordinal.{0}) := by
    rw [← Ordinal.one_lt_cof_iff, Cardinal.cof_omega_one]
    exact one_lt_aleph0.trans aleph0_lt_aleph_one
  obtain ⟨B, hB⟩ := cofinal _ (stationary_cof ω isSuccLimit_omega0)
  obtain ⟨C, hC⟩ := cofinal _ (stationary_cof ω₁ hω₁)
  obtain ⟨β, hβ, _⟩ := unbounded (combine B C) 0
  have h₀ : β.cof = (ω : Ordinal.{0}).cof :=
    hB (spectrum_subset (fun _ => Sum.inl) (fun _ _ => rfl) φ hβ)
  have h₁ : β.cof = (ω₁ : Ordinal.{0}).cof :=
    hC (spectrum_subset (fun _ => Sum.inr) (fun _ _ => rfl) φ hβ)
  exact aleph0_lt_aleph_one.ne (by simpa only [cof_omega0, cof_omega_one] using h₀.symm.trans h₁)
