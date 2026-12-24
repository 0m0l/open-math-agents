import OMAStatements.S_mo_380663
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_380663.main := by
  intro L _ _ r w c b n hr hrn hwb hs htop hex hbot
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Int.exists_greatest_of_bdd (P := fun z => ∃ x, w x = z)
    ⟨b, by rintro _ ⟨x, rfl⟩; exact hwb x⟩ ⟨_, ⊤, rfl⟩
  obtain ⟨_, ⟨m, hm, rfl⟩, hmr⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ x, (∀ y, w y ≤ w x) ∧ (r x : ℤ) = z)
    ⟨n, by rintro _ ⟨x, _, rfl⟩; exact_mod_cast hrn x⟩ ⟨_, a, fun y => ha _ ⟨y, rfl⟩, rfl⟩
  have hsup : ∀ x, w x ≤ w (x ⊔ m) := fun x => by
    have h1 := hs x m
    have h2 := hm (x ⊓ m)
    omega
  have hmax : ∀ x, w x = w m → x ≤ m := by
    intro x hx
    have h1 : (r (x ⊔ m) : ℤ) ≤ r m :=
      hmr _ ⟨x ⊔ m, fun y => (hm y).trans (hx ▸ hsup x), rfl⟩
    by_contra hne
    have h2 : m < x ⊔ m := right_lt_sup.2 hne
    have h3 := hr h2
    omega
  obtain ⟨x0, hx0, hc0⟩ := hex
  have hcm : c ≤ w m := hc0.trans (hm x0)
  have hmbot : m ≠ ⊥ := by
    rintro rfl
    have h1 := hm x0
    exact hx0 (le_bot_iff.1 (hmax x0 (by omega)))
  have hnt : ∀ x, c ≤ w x → x ≠ ⊤ := by
    rintro x hx rfl
    omega
  refine ⟨m, ⟨hmbot, hnt m hcm, hcm⟩, hm, hmax, fun x y h => sup_le_sup_right h m, ?_⟩
  rintro x ⟨_, _, hx⟩
  have hx' := hx.trans (hsup x)
  exact ⟨⟨fun h => hmbot (sup_eq_bot_iff.1 h).2, hnt _ hx', hx'⟩, le_sup_left, le_sup_right,
    by rw [sup_assoc, sup_idem]⟩
