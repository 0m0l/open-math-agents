import OMAReductions.R_oeis_a343387_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Credit: @Zihanbubu
Source: OEIS A343387
One shift, two possible norm tests. The two choices correspond to an
even (or unit) and an odd middle variable. A square box suffices in
the norm argument because twice a represented target can be halved.
-/
namespace OMA.R_oeis_a343387_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop := ∀ m : ℕ, 500450 < m → ∃ z : ℕ, 0 < z ∧ z^4/16 ≤ m ∧
  let R := m-z^4/16
  (0 < R ∧ ∃ t : ZMod R, t^2 = -2) ∨ (∃ t : ZMod (4*R+1), t^2 = -2)

def H2 : Prop := ∀ N : ℕ, 0 < N → (∃ t : ZMod N, t^2 = -2) →
    ∃ a b : ℕ, N = a^2 + 2*b^2

lemma box_norm : H2 := by
  rintro N hn ⟨t,ht⟩
  let _ : NeZero N := ⟨hn.ne'⟩
  let k := Nat.sqrt N
  have kn : k^2 ≤ N := Nat.sqrt_le' N
  by_cases sq : k^2 = N
  · exact ⟨k,0,by omega⟩
  let f := fun u : Fin (k+1) × Fin (k+1) =>
    (u.1.val : ZMod N) + t * u.2.val
  have count : Fintype.card (ZMod N) < Fintype.card (Fin (k+1) × Fin (k+1)) := by
    rw [ZMod.card,Fintype.card_prod,Fintype.card_fin,← pow_two]
    exact Nat.lt_succ_sqrt' N
  obtain ⟨u,v,ne,hit⟩ := Fintype.exists_ne_map_eq_of_card_lt f count
  let d := fun x y : ℕ => x-y+(y-x)
  have ds (x y : ℕ) : ((d x y : ℕ) : ZMod N)^2 = ((x : ZMod N)-y)^2 := by
    unfold d
    rcases le_total x y with h|h
    · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h]
      ring
    rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]
  let a := d u.1 v.1
  let b := d u.2 v.2
  have mult : N ∣ a^2+2*b^2 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    have e : (u.1.val:ZMod N)-v.1.val = -(t*((u.2.val:ZMod N)-v.2.val)) := by
      unfold f at hit
      linear_combination hit
    unfold a b
    rw [ds,ds,e,neg_sq,mul_pow,ht]
    ring
  have ha : a ≤ k := by unfold a d; omega
  have hb : b ≤ k := by unfold b d; omega
  have lo : 0 < a^2 + 2*b^2 := by
    by_contra! bad
    have az : a = 0 := by nlinarith
    have bz : b = 0 := by nlinarith
    unfold a d at az
    unfold b d at bz
    exact ne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have hi : a^2 + 2*b^2 < 3*N := by
    have s : k^2 < N := by omega
    nlinarith [Nat.pow_le_pow_left ha 2, Nat.pow_le_pow_left hb 2]
  obtain ⟨j,hj⟩ := mult
  have jt : j < 3 := by
    by_contra! h
    nlinarith
  interval_cases j
  · rw [Nat.mul_zero] at hj; omega
  · exact ⟨a,b,by omega⟩
  · have ev : Even (a^2) := by rw [even_iff_two_dvd]; omega
    obtain ⟨q,hq⟩ := (Nat.even_pow' (by decide : 2 ≠ 0)).mp ev
    exact ⟨b,q,by rw [hq] at hj; nlinarith⟩

theorem main : H1 → H2 → OMA.R_oeis_a343387_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro find norm m hm
  obtain ⟨z,hz,le,h⟩ := find m hm
  let R := m-z^4/16
  have sub : m = R+z^4/16 := by unfold R;omega
  rcases h with ⟨hp,hp'⟩|hp
  · obtain ⟨a,b,e⟩ := norm R hp hp'
    by_cases ha : a = 0
    · subst a
      exact ⟨b,1,z,by decide,hz,by omega⟩
    refine ⟨b,2*a,z,by omega,hz,?_⟩
    rw [mul_pow]
    omega
  obtain ⟨a,b,e⟩ := norm (4*R+1) (by omega) hp
  have rem (x : ℕ) : x^2 % 4 = x%2 := by
    rw [Nat.pow_mod]
    have t : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases t with t | t | t | t <;> rw [t] <;> norm_num <;> omega
  have aa := rem a
  have bb := rem b
  have B : b = 2*(b/2) := by omega
  refine ⟨b/2,a,z,by omega,hz,?_⟩
  rw [B,mul_pow] at e
  omega

end OMA.R_oeis_a343387_R1_H2_R1_H1_R1_H2_R1_H2_R1
