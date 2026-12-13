import OMAStatements.S_oeis_a380760

/-!
# Two distinct factorizations with equal sums of squares

The multisets {2,3,3,10} and {4,5,9} have the same product 180 and square sum 122. Appending x-1 to both, where x is the current product, decreases the gap between product and square sum by one. After 58 steps the two distinct factorizations match. The product stays divisible by 5 exactly once, excluding every proposed perfect-power representation.

Source: https://oeis.org/A380760
-/

-- Credit: @KoaOkano

namespace A380760Collision

open OMA.S_oeis_a380760

/-- Both factorizations will acquire the same additional factors. -/
private def Partial (x d : ℕ) (f : Multiset ℕ) : Prop :=
  2 ≤ f.card ∧ (∀ a ∈ f, 2 ≤ a) ∧ f.prod = x ∧ (f.map (fun a => a ^ 2)).sum + d = x

/-- One copy of 5 divides the evolving product. -/
private def SingleFive (x : ℕ) : Prop := ∃ k, x = 5 * k ∧ ¬ 5 ∣ k

private theorem step {x d : ℕ} {f : Multiset ℕ} (hx : 3 ≤ x)
    (h : Partial x (d + 1) f) : Partial ((x - 1) * x) d ((x - 1) ::ₘ f) := by
  obtain ⟨hc, ha, hp, hs⟩ := h
  refine ⟨by simpa only [Multiset.card_cons] using (show 2 ≤ f.card + 1 by omega), ?_, ?_, ?_⟩
  · intro a hmem
    rcases Multiset.mem_cons.mp hmem with rfl | hmem
    · omega
    · exact ha _ hmem
  · simp [hp]
  · simp only [Multiset.map_cons, Multiset.sum_cons]
    calc
      (x - 1) ^ 2 + (f.map (fun a => a ^ 2)).sum + d
          = (x - 1) ^ 2 + (x - 1) := by omega
      _ = (x - 1) * ((x - 1) + 1) := by ring
      _ = (x - 1) * x := by rw [Nat.sub_add_cancel (by omega : 1 ≤ x)]

private theorem keepFive {x : ℕ} (hx : 3 ≤ x) (h : SingleFive x) :
    SingleFive ((x - 1) * x) := by
  obtain ⟨k, hk, h5⟩ := h
  refine ⟨(x - 1) * k, ?_, ?_⟩
  · calc (x - 1) * x = (x - 1) * (5 * k) := congrArg ((x - 1) * ·) hk
         _ = 5 * ((x - 1) * k) := by ring
  · intro hdiv
    rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp hdiv with hbad | hbad
    · omega
    · exact h5 hbad

private theorem complete (d : ℕ) {x : ℕ} {f g : Multiset ℕ}
    (hx : 3 ≤ x) (h5 : SingleFive x) (hfg : f ≠ g)
    (hf : Partial x d f) (hg : Partial x d g) :
    ∃ y, SingleFive y ∧ ∃ f' g', f' ≠ g' ∧ Matching y f' ∧ Matching y g' := by
  induction d generalizing x f g with
  | zero =>
    refine ⟨x, h5, f, g, hfg, ?_, ?_⟩
    · exact ⟨hf.1, hf.2.1, hf.2.2.1, 2, by decide, by simpa using hf.2.2.2⟩
    · exact ⟨hg.1, hg.2.1, hg.2.2.1, 2, by decide, by simpa using hg.2.2.2⟩
  | succ d ih =>
    have hx' : 3 ≤ (x - 1) * x := by
      calc 3 ≤ 1 * x := by omega
           _ ≤ (x - 1) * x := Nat.mul_le_mul_right _ (by omega)
    exact ih hx' (keepFive hx h5) (fun h => hfg (by simpa using h)) (step hx hf) (step hx hg)

theorem collision : ∃ y, SingleFive y ∧ ∃ f g, f ≠ g ∧ Matching y f ∧ Matching y g := by
  let f : Multiset ℕ := {2, 3, 3, 10}
  let g : Multiset ℕ := {4, 5, 9}
  apply complete 58 (x := 180) (f := f) (g := g) (by decide) ⟨36, rfl, by decide⟩
  · decide
  · norm_num [Partial, f, Multiset.mem_cons, or_imp, forall_and]
  · norm_num [Partial, g, Multiset.mem_cons, or_imp, forall_and]

theorem noPower {x : ℕ} (hx : SingleFive x) {b e : ℕ} (hb : 2 ≤ b)
    (he : 1 ≤ e) : x ≠ b ^ (b ^ e) := by
  rintro rfl
  obtain ⟨k, hk, h5⟩ := hx
  have hp : Nat.Prime 5 := by decide
  have hb5 : 5 ∣ b := hp.dvd_of_dvd_pow (show 5 ∣ b ^ (b ^ e) from ⟨k, hk⟩)
  have hExp : 2 ≤ b ^ e := by
    calc 2 ≤ b ^ 1 := by simpa using hb
         _ ≤ b ^ e := Nat.pow_le_pow_right (by omega) he
  have h25 : 5 ^ 2 ∣ b ^ (b ^ e) :=
    dvd_trans (pow_dvd_pow_of_dvd hb5 2) (pow_dvd_pow b hExp)
  norm_num at h25
  omega

end A380760Collision

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a380760.main) := by
  intro h
  obtain ⟨x, hx, hs⟩ := A380760Collision.collision
  obtain ⟨b, _, e, _, hb, _, _, he, _, hpow, _⟩ := (h x).mp hs
  exact A380760Collision.noPower hx hb he hpow
