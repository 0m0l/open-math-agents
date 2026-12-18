import OMAStatements.S_mo_90923
open OMA.S_mo_90923

namespace Mo90923

variable {G : Type*} [Group G] {S : Set G} {m : ℕ}

def unitStep (m : ℕ) : Multiplicative (ZMod m) :=
  Multiplicative.ofAdd 1

lemma inv_unitStep : (unitStep m)⁻¹ = Multiplicative.ofAdd (-1 : ZMod m) := by
  rfl

lemma extractWalk {n : ℕ} {x y : G × Multiplicative (ZMod m)}
    (p : Walk (axes S m) n x y) :
    ∃ a : ℕ, ∃ k : ℤ, Walk S a x.1 y.1 ∧ y.2 = x.2 * unitStep m ^ k ∧
      a + k.natAbs ≤ n := by
  induction p with
  | nil x =>
    exact ⟨0, 0, Walk.nil _, by simp, by simp⟩
  | @step n x y p s hs ih =>
    obtain ⟨a, k, pa, hk, hbound⟩ := ih
    rcases hs with ⟨hs, hc⟩ | ⟨hs, hc | hc⟩
    · refine ⟨a + 1, k, Walk.step pa hs, ?_, ?_⟩
      · change y.2 * s.2 = _
        rw [hc, mul_one, hk]
      · omega
    · refine ⟨a, k + 1, ?_, ?_, ?_⟩
      · change Walk S a x.1 (y.1 * s.1)
        simpa [hs] using pa
      · change y.2 * s.2 = _
        rw [hk, hc, zpow_add, zpow_one, mul_assoc]
        rfl
      · have hb := Int.natAbs_add_le k 1
        norm_num at hb
        omega
    · refine ⟨a, k + -1, ?_, ?_, ?_⟩
      · change Walk S a x.1 (y.1 * s.1)
        simpa [hs] using pa
      · change y.2 * s.2 = _
        rw [hk, hc, zpow_add, zpow_neg, zpow_one, mul_assoc, inv_unitStep]
      · have hb := Int.natAbs_add_le k (-1)
        norm_num at hb
        omega

lemma liftWalk {a : ℕ} {g h : G} (p : Walk S a g h) (c : Multiplicative (ZMod m)) :
    Walk (axes S m) a (g, c) (h, c) := by
  induction p with
  | nil g => exact Walk.nil _
  | @step n g h p s hs ih =>
    have hp := Walk.step ih (s := (s, (1 : Multiplicative (ZMod m))))
      (show (s, (1 : Multiplicative (ZMod m))) ∈ axes S m from Or.inl ⟨hs, rfl⟩)
    simpa using hp

lemma extendWalk {a : ℕ} {x : G × Multiplicative (ZMod m)} {g : G}
    {c t : Multiplicative (ZMod m)} (p : Walk (axes S m) a x (g, c))
    (ht : ((1 : G), t) ∈ axes S m) (b : ℕ) :
    Walk (axes S m) (a + b) x (g, c * t ^ b) := by
  induction b with
  | zero => simpa using p
  | succ b ih =>
    have hp := Walk.step ih ht
    change Walk (axes S m) (a + b + 1) x (g * 1, (c * t ^ b) * t) at hp
    rw [mul_one] at hp
    simpa only [Nat.add_succ, pow_succ, mul_assoc] using hp

lemma extendInt {a : ℕ} {x : G × Multiplicative (ZMod m)} {g : G}
    {c : Multiplicative (ZMod m)} (p : Walk (axes S m) a x (g, c)) (k : ℤ) :
    Walk (axes S m) (a + k.natAbs) x (g, c * unitStep m ^ k) := by
  cases k with
  | ofNat b =>
    simpa using extendWalk p
      (show ((1 : G), unitStep m) ∈ axes S m from Or.inr ⟨rfl, Or.inl rfl⟩) b
  | negSucc b =>
    have hp := extendWalk p
      (show ((1 : G), (unitStep m)⁻¹) ∈ axes S m from Or.inr ⟨rfl, Or.inr inv_unitStep⟩)
      (b + 1)
    simpa [zpow_negSucc, inv_pow] using hp

end Mo90923

open Mo90923

theorem OMA.solution : type_of% @OMA.S_mo_90923.main := by
  classical
  intro G _ _ S _ hgen m _ x r
  let d (g : G) := Nat.find (hgen x.1 g)
  have he (y : Sphere (axes S m) x r) :
      ∃ k : ℤ, y.val.2 = x.2 * unitStep m ^ k ∧ r = d y.val.1 + k.natAbs := by
    obtain ⟨a, k, hp, hk, ha⟩ := extractWalk y.property.1
    have hd : d y.val.1 ≤ a := Nat.find_min' (hgen x.1 y.val.1) hp
    have hw := extendInt (liftWalk (Nat.find_spec (hgen x.1 y.val.1)) x.2) k
    rw [← hk] at hw
    have hr : r ≤ d y.val.1 + k.natAbs := by
      by_contra! hlt
      exact y.property.2 _ hlt hw
    exact ⟨k, hk, by omega⟩
  choose k hk hlen using he
  let f (y : Sphere (axes S m) x r) : G × Bool := (y.val.1, decide (0 ≤ k y))
  have hf : Function.Injective f := by
    intro a b hab
    have hg : a.val.1 = b.val.1 := congrArg (fun z : G × Bool => z.1) hab
    have hs : decide (0 ≤ k a) = decide (0 ≤ k b) := congrArg (fun z : G × Bool => z.2) hab
    have hda := hlen a
    have hdb := hlen b
    rw [hg] at hda
    have hn : (k a).natAbs = (k b).natAbs := by omega
    have hkab : k a = k b := by
      by_cases hka : 0 ≤ k a <;> by_cases hkb : 0 ≤ k b
      · omega
      · simp [hka, hkb] at hs
      · simp [hka, hkb] at hs
      · omega
    apply Subtype.ext
    apply Prod.ext hg
    rw [hk a, hk b, hkab]
  simpa [Nat.card_eq_fintype_card, Nat.mul_comm] using Nat.card_le_card_of_injective f hf
