import OMAStatements.S_mo_166193

open OMA.S_mo_166193

namespace OMA.P_mo_166193

theorem exists_nonzero {K : Type} (zero : K) (add : K → K → K)
    (hzero : add zero zero = zero) (xs : List K)
    (h : expand add zero xs ≠ zero) : ∃ t ∈ xs, t ≠ zero := by
  classical
  induction xs with
  | nil => exact (h rfl).elim
  | cons x xs ih =>
    by_cases hx : x = zero
    · have hs : expand add zero xs ≠ zero := by
        intro hs
        apply h
        simp [expand, hx, hs, hzero]
      obtain ⟨t, ht, hn⟩ := ih hs
      exact ⟨t, List.mem_cons_of_mem _ ht, hn⟩
    · exact ⟨x, by simp, hx⟩

theorem length_le_sum {I : Type} (deg : I → Nat) (h : ∀ i, 0 < deg i)
    (xs : List I) : xs.length ≤ sum deg xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have hx := h x
    change xs.length + 1 ≤ deg x + sum deg xs
    omega

end OMA.P_mo_166193

theorem OMA.solution : type_of% @OMA.S_mo_166193.main := by
  intro I Q K zero add deg bad rank det terms factors hzero hdeg hrank hterms hfactors
  have positive (hb : ∀ i, bad i ≠ []) (i : I) : 0 < deg i := by
    have he := hdeg i
    cases hi : bad i with
    | nil => exact (hb i hi).elim
    | cons n ns =>
      rw [hi] at he
      change 12 * deg i = n + 1 + sum (fun j => j + 1) ns at he
      omega
  have bound (hb : ∀ i, bad i ≠ []) (q : Q) : rank q ≤ det q := by
    obtain ⟨t, ht, hn⟩ :=
      OMA.P_mo_166193.exists_nonzero zero add hzero (terms q) (hterms q)
    obtain ⟨hl, z, hz⟩ := hfactors q t ht hn
    have hs := OMA.P_mo_166193.length_le_sum deg (positive hb) (factors q t)
    omega
  refine ⟨bound, ?_⟩
  intro hquot
  constructor
  · intro hdet i hi
    obtain ⟨q, hq⟩ := hquot i
    have hp := hdet q
    have he := hdeg i
    rw [hi] at he
    change 12 * deg i = 0 at he
    omega
  · intro hb q
    exact Nat.lt_of_lt_of_le (hrank q) (bound hb q)
