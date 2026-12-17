import OMAStatements.S_mo_281895

open OMA.S_mo_281895

namespace OMA.P_mo_281895

def f : ENat →o Prop where
  toFun x := x = ⊤
  monotone' := by
    intro x y hxy hx
    have hx' : x = ⊤ := hx
    subst hx'
    exact top_le_iff.mp hxy

def g (k : ℕ) : ENat →o Prop where
  toFun x := (k : ENat) < x
  monotone' := by
    intro x y hxy hx
    have hx' : (k : ENat) < x := hx
    exact lt_of_lt_of_le hx' hxy

lemma pres_g (k : ℕ) : Pres (g k) := by
  intro s _ _ a ha
  refine ⟨?_, ?_⟩
  · rintro p ⟨x, hx, rfl⟩
    exact (g k).monotone (ha.1 hx)
  · intro p hp hka
    have hka' : (k : ENat) < a := hka
    obtain ⟨c, hc, hkc⟩ := (lt_isLUB_iff ha).mp hka'
    have hle : (g k) c ≤ p := hp ⟨c, hc, rfl⟩
    exact hle hkc

lemma f_le_g (k : ℕ) : f ≤ g k := by
  intro x hx
  have hx' : x = ⊤ := hx
  subst hx'
  exact ENat.coe_lt_top k

lemma lub_range : IsLUB (Set.range (fun n : ℕ => (n : ENat))) ⊤ := by
  refine ⟨fun _ _ => le_top, ?_⟩
  intro b hb
  by_contra hne
  have hb' : b ≠ ⊤ := fun h => hne (h ▸ le_rfl)
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp hb'
  have h1 : ((m + 1 : ℕ) : ENat) ≤ (m : ENat) := hb ⟨m + 1, rfl⟩
  have h2 : m + 1 ≤ m := Nat.cast_le.mp h1
  omega

end OMA.P_mo_281895

open OMA.P_mo_281895

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281895.main) := by
  intro h
  obtain ⟨r, hr, hfr, hmin⟩ := h ENat Prop OMA.P_mo_281895.f
  have hfalse : ∀ n : ℕ, ¬ r (n : ENat) := by
    intro n hn
    have hle : r ≤ g n := hmin (g n) (pres_g n) (f_le_g n)
    have h0 : r (n : ENat) ≤ (g n) (n : ENat) := hle (n : ENat)
    have h1 : (n : ENat) < (n : ENat) := h0 hn
    exact lt_irrefl _ h1
  have hne : (Set.range (fun n : ℕ => (n : ENat))).Nonempty := ⟨_, ⟨0, rfl⟩⟩
  have hdir : DirectedOn (· ≤ ·) (Set.range (fun n : ℕ => (n : ENat))) := by
    intro x hx y hy
    rcases le_total x y with hxy | hxy
    · exact ⟨y, hy, hxy, le_rfl⟩
    · exact ⟨x, hx, le_rfl, hxy⟩
  have h2 := hr _ hne hdir ⊤ lub_range
  have hub : False ∈ upperBounds (r '' Set.range (fun n : ℕ => (n : ENat))) := by
    rintro p ⟨x, ⟨n, rfl⟩, rfl⟩
    exact hfalse n
  have h3 : r ⊤ ≤ False := h2.2 hub
  have h4 : f ⊤ ≤ r ⊤ := hfr ⊤
  have h5 : f ⊤ := (rfl : (⊤ : ENat) = ⊤)
  exact h3 (h4 h5)
