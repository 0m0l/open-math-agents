import OMAReductions.R_Rule30_centerColumn_not_eventually_periodic_R2

-- Reduction Rule30.centerColumn_not_eventually_periodic.R2.H2.R1 of step Rule30.centerColumn_not_eventually_periodic.R2.H2
-- Credit: @TexanJimBo

namespace OMA.R_Rule30_centerColumn_not_eventually_periodic_R2_H2_R1

/- The invisible forcing observation is due to desk notes #590087 and #981615.
   Here we separate the phase problem into nonconfinement and reflection.
   For arbitrary sets neither condition implies the other. Even times are
   reflection closed but confined modulo two. The union of classes zero
   and one modulo three is nonconfined but lacks the reflection of zero
   in one modulo three. -/

/-- Two white phases suffice at each prime. Neither phase is specified. -/
def H1 : Prop := ∀ X : ℕ → ℕ → Bool,
  (∃ K, ∀ j, K ≤ j → X 0 j = false) →
  (∀ t, X (t+1) 0 = xor (X t 1) (X t 0)) →
  (∀ t j, X (t+1) (j+1) = xor (X t (j+2)) (X t (j+1) || X t j)) →
  ∀ q : ℕ, Nat.Prime q → ∃ a b, X a 0 = false ∧ X b 0 = false ∧ a % q ≠ b % q

/-- Two white times prescribe a third phase, with no assertion about its first visit. -/
def H2 : Prop := ∀ X : ℕ → ℕ → Bool,
  (∃ K, ∀ j, K ≤ j → X 0 j = false) →
  (∀ t, X (t+1) 0 = xor (X t 1) (X t 0)) →
  (∀ t j, X (t+1) (j+1) = xor (X t (j+2)) (X t (j+1) || X t j)) →
  ∀ p : ℕ, 0 < p → ∀ a b, X a 0 = false → X b 0 = false →
    ∃ c, X c 0 = false ∧ (a+c) % p = (b+b) % p

lemma pulse_shift (w : ℕ → Bool) (p : ℕ) (h : ∀ t, w (t+p) = w t)
    {a b : ℕ} (he : a % p = b % p) : w a = w b := by
  have shift (t n : ℕ) : w (t + n*p) = w t := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_mul, ← Nat.add_assoc, h, ih]
  have red (t : ℕ) : w t = w (t % p) := by
    have ht := shift (t % p) (t / p)
    rwa [Nat.mul_comm, Nat.mod_add_div] at ht
  exact (red a).trans (by rw [he, ← red b])

/-- The least positive gap propagates. Any departure from the resulting progression
    would produce a smaller gap, reflecting forward first if necessary. -/
lemma gap_one (P : ℕ → Prop)
    (refl : ∀ a d, P a → P (a+d) → P (a+d+d))
    (split : ∀ q : ℕ, Nat.Prime q → ∃ a b, P a ∧ P b ∧ a % q ≠ b % q) :
    ∃ a, ∀ n, P (a+n) := by
  classical
  let good (d : ℕ) := 0 < d ∧ ∃ a, P a ∧ P (a+d)
  have ex : ∃ d, good d := by
    obtain ⟨x,y,hx,hy,hne⟩ := split 2 Nat.prime_two
    rcases lt_or_gt_of_ne (show x ≠ y from fun h => hne (h ▸ rfl)) with h | h
    · exact ⟨y-x, by omega, x, hx, by rwa [Nat.add_sub_of_le h.le]⟩
    · exact ⟨x-y, by omega, y, hy, by rwa [Nat.add_sub_of_le h.le]⟩
  let d := Nat.find ex
  obtain ⟨hd,a,ha,had⟩ : good d := Nat.find_spec ex
  have run (n : ℕ) : P (a+n*d) ∧ P (a+n*d+d) := by
    induction n with
    | zero => simpa using And.intro ha had
    | succ n ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact ⟨ih.2, refl _ _ ih.1 ih.2⟩
  have late (x : ℕ) (hle : a ≤ x) (hx : P x) : x ≡ a [MOD d] := by
    let n := (x-a) / d
    let r := (x-a) % d
    have dec : a + n*d + r = x := by
      have eq := Nat.mod_add_div (x-a) d
      rw [Nat.mul_comm d] at eq
      dsimp [n, r]
      omega
    have hr : r = 0 := by
      by_contra hn
      have smaller : good r := ⟨Nat.pos_of_ne_zero hn, a+n*d, (run n).1, by rwa [dec]⟩
      exact (Nat.not_le_of_gt (Nat.mod_lt (x-a) hd)) (Nat.find_min' ex smaller)
    rw [hr, Nat.add_zero] at dec
    rw [← dec]
    exact Nat.add_mul_mod_self_right a n d
  have all (x : ℕ) (hx : P x) : x ≡ a [MOD d] := by
    rcases le_total a x with h | h
    · exact late x h hx
    have hx' := refl x (a-x) hx (by rwa [Nat.add_sub_of_le h])
    rw [Nat.add_sub_of_le h] at hx'
    have eq := late (a+(a-x)) (by omega) hx'
    apply eq.add_right_cancel
    rw [show x + (a + (a-x)) = a+a by omega]
  have one : d = 1 := by
    by_contra hn
    obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd hn
    obtain ⟨x,y,hx,hy,hne⟩ := split q hq
    exact hne (((all x hx).trans (all y hy).symm).of_dvd hqd)
  refine ⟨a, fun n => ?_⟩
  simpa [one] using (run n).1

theorem main : H1 → H2 → OMA.R_Rule30_centerColumn_not_eventually_periodic_R2.H2 := by
  intro split reflect w X p hp per pulse isolated fin edge inner
  by_contra miss
  have free (t : ℕ) : X (t+1) 0 = xor (X t 1) (X t 0) := by
    rw [edge]
    cases hw : w t with
    | false => simp
    | true =>
      cases hx : X t 0 with
      | true => rfl
      | false => exact False.elim (miss ⟨t, hw, hx.trans (isolated t hw).symm⟩)
  let P (n : ℕ) := ∃ u, X u 0 = false ∧ u ≡ n [MOD p]
  have step (a d : ℕ) (ha : P a) (hb : P (a+d)) : P (a+d+d) := by
    obtain ⟨u,hu,eu⟩ := ha
    obtain ⟨v,hv,ev⟩ := hb
    obtain ⟨c,hc,ec⟩ := reflect X fin free inner p hp u v hu hv
    refine ⟨c,hc,eu.add_left_cancel ?_⟩
    rw [show a + (a+d+d) = (a+d)+(a+d) by omega]
    exact (show u+c ≡ v+v [MOD p] from ec).trans (ev.add ev)
  obtain ⟨a,run⟩ := gap_one P step (by
    intro q hq
    obtain ⟨x,y,hx,hy,hne⟩ := split X fin free inner q hq
    exact ⟨x,y,⟨x,hx,Nat.ModEq.rfl⟩,⟨y,hy,Nat.ModEq.rfl⟩,hne⟩)
  obtain ⟨t,ht⟩ := pulse
  have le : a ≤ t + a*p := by
    have h := Nat.mul_le_mul_left a hp
    rw [Nat.mul_one] at h
    omega
  have hit := run (t+a*p-a)
  rw [Nat.add_sub_of_le le] at hit
  obtain ⟨u,hu,eu⟩ := hit
  have lit : w u = true := by
    rw [pulse_shift w p per (a := u) (b := t) (eu.trans
      (show t + a*p ≡ t [MOD p] from Nat.add_mul_mod_self_right t a p)), ht]
  exact miss ⟨u,lit,hu.trans (isolated u lit).symm⟩

end OMA.R_Rule30_centerColumn_not_eventually_periodic_R2_H2_R1
