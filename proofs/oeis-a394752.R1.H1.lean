import OMAReductions.R_oeis_a394752_R1

namespace OMA.P394752

open OMA.S_oeis_a394752

def C : ℕ := 1124840588243752173084374564136322735256846094543897754652124515042506338148568464628289332469368293061637484372580442455621335137168988335520702798753557083090644083168544035842337575660785824436779553923109089603065874752715364658810225530825339210440949861669464074122716522468558699456160416818979172327580843411637323277150386127322076444859924638448199865540670599170274621521600793941660081069743186962792882955217288869080178472302123484792617717106017908799188283555867049901137006664341895921872959315558258607381541510211877558320549924639088080801185135982609199195765893144587056081513302828660632081139943137762417077195365290508752101135530959781777115493344215229532209152

def vv (i : ℕ) : ℕ := (C >>> (8 * i)) % 256

def S (n : ℕ) : Finset ℕ :=
  ((({1, 3} : Finset ℕ) ×ˢ Finset.range n).filter (fun p => 1 ≤ p.2 ∧ p.1 + p.2 < n)).image
    (fun p => vv p.2 ^^^ vv (n - p.1 - p.2))

def P (n : ℕ) : Prop :=
  (∀ a < n, 1 ≤ a → 1 + a < n → (vv a ^^^ vv (n - 1 - a)) ≠ vv n) ∧
  (∀ a < n, 1 ≤ a → 3 + a < n → (vv a ^^^ vv (n - 3 - a)) ≠ vv n) ∧
  (∀ m < vv n, ∃ a < n, (1 ≤ a ∧ 1 + a < n ∧ (vv a ^^^ vv (n - 1 - a)) = m) ∨
    (1 ≤ a ∧ 3 + a < n ∧ (vv a ^^^ vv (n - 3 - a)) = m))

instance : DecidablePred P := fun n => by unfold P; infer_instance

theorem c0 : ∀ n < 100, P n := by decide +kernel
theorem c1 : ∀ n < 100, P (n + 100) := by decide +kernel
theorem c2 : ∀ n < 87, P (n + 200) := by decide +kernel

theorem all (n : ℕ) (hn : n < 287) : P n := by
  by_cases h0 : n < 100
  · exact c0 n h0
  by_cases h1 : n < 200
  · simpa [show n - 100 + 100 = n by omega] using c1 (n - 100) (by omega)
  · simpa [show n - 200 + 200 = n by omega] using c2 (n - 200) (by omega)

theorem mex_eq (s : Finset ℕ) (v : ℕ) (h1 : v ∉ s) (h2 : ∀ m < v, m ∈ s) : mex s = v := by
  unfold mex
  rw [Nat.find_eq_iff]
  exact ⟨h1, fun m hm => not_not.mpr (h2 m hm)⟩

theorem S_spec (n : ℕ) (hn : P n) : mex (S n) = vv n := by
  apply mex_eq
  · simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_range, Prod.exists, not_exists, not_and]
    intro k a hka he
    obtain ⟨⟨hk, ha⟩, h1, h2⟩ := hka
    rcases hk with rfl | rfl
    · exact hn.1 a ha h1 (by omega) he
    · exact hn.2.1 a ha h1 (by omega) he
  · intro m hm
    obtain ⟨a, ha, h⟩ := hn.2.2 m hm
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_range, Prod.exists]
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨1, a, ⟨⟨Or.inl rfl, ha⟩, h1, h2⟩, h3⟩
    · exact ⟨3, a, ⟨⟨Or.inr rfl, ha⟩, h1, h2⟩, h3⟩

theorem G_eq (n : ℕ) : n < 287 → G n = vv n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [← S_spec n (all n hn), G]
    congr 1
    apply Finset.image_congr
    intro p hp
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_range, Set.mem_setOf_eq] at hp
    obtain ⟨⟨hk, ha⟩, h1, h2⟩ := hp
    have hk1 : 1 ≤ p.1 := by omega
    simp only [if_pos (show p.2 < n by omega), if_pos (show n - p.1 - p.2 < n by omega)]
    rw [ih _ (by omega) (by omega), ih _ (by omega) (by omega)]

end OMA.P394752

theorem OMA.solution : OMA.R_oeis_a394752_R1.H1 := by
  show OMA.S_oeis_a394752.G 286 = 0
  rw [OMA.P394752.G_eq 286 (by norm_num)]
  decide +kernel
