import OMAStatements.S_mo_166193
import Mathlib

namespace OMA.MO166193

open OMA.S_mo_166193

open OMA.S_mo_166193

open OMA.S_mo_166193
theorem main' : 
    ∀ (I Q K : Type) (zero : K) (add : K → K → K)
    (deg : I → Nat) (bad : I → List Nat) (rank det : Q → Nat)
    (terms : Q → List K) (factors : Q → K → List I),
    add zero zero = zero →
    (∀ i, 12 * deg i = sum (fun j => j+1) (bad i)) →
    (∀ q, 0 < rank q) →
    (∀ q, expand add zero (terms q) ≠ zero) →
    (∀ q t, t ∈ terms q → t ≠ zero →
      (factors q t).length = rank q ∧ ∃ z, det q = sum deg (factors q t) + z) →
    ((∀ i, bad i ≠ []) → ∀ q, rank q ≤ det q) ∧
    ((∀ i, ∃ q, det q = deg i) →
      ((∀ q, 0 < det q) ↔ ∀ i, bad i ≠ []))
    := by
  intro I Q K zero add deg bad rank det terms factors hzero hdeg hrank hexp hfac
  have hexp0 : ∀ l : List K, (∀ t ∈ l, t = zero) → expand add zero l = zero := by
    intro l
    induction l with
    | nil =>
      intro _
      rfl
    | cons x xs ih =>
      intro h
      show add x (expand add zero xs) = zero
      rw [h x (by simp), ih (fun t ht => h t (List.mem_cons_of_mem x ht)), hzero]
  have hsum : ∀ l : List I, (∀ i, 1 ≤ deg i) → l.length ≤ sum deg l := by
    intro l hpos
    induction l with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
      show xs.length + 1 ≤ deg x + sum deg xs
      have hx := hpos x
      omega
  have hbadpos : ∀ i, bad i ≠ [] → 1 ≤ deg i := by
    intro i hi
    have h12 := hdeg i
    cases hb : bad i with
    | nil => exact absurd hb hi
    | cons j js =>
      rw [hb] at h12
      have h1 : sum (fun j => j + 1) (j :: js) = (j + 1) + sum (fun j => j + 1) js := rfl
      omega
  have hA : (∀ i, bad i ≠ []) → ∀ q, rank q ≤ det q := by
    intro hbad q
    have hex : ∃ t ∈ terms q, t ≠ zero := by
      by_contra hcon
      exact hexp q (hexp0 (terms q) (fun t ht => Classical.byContradiction (fun htz => hcon ⟨t, ht, htz⟩)))
    obtain ⟨t, ht, htz⟩ := hex
    obtain ⟨hlen, z, hz⟩ := hfac q t ht htz
    have h1 := hsum (factors q t) (fun i => hbadpos i (hbad i))
    omega
  refine ⟨hA, ?_⟩
  intro hdet
  constructor
  · intro hpos i hi
    obtain ⟨q, hq⟩ := hdet i
    have h1 := hpos q
    have h12 := hdeg i
    rw [hi] at h12
    have h0 : sum (fun j => j + 1) ([] : List Nat) = 0 := rfl
    omega
  · intro hbad q
    have h1 := hA hbad q
    have h2 := hrank q
    omega

end OMA.MO166193

theorem OMA.solution : type_of% @OMA.S_mo_166193.main := by
  exact OMA.MO166193.main'
