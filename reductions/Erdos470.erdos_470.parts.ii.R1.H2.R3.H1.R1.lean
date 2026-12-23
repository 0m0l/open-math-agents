import OMAReductions.R_Erdos470_erdos_470_parts_ii_R1_H2_R3
import Mathlib.Data.Finset.Card

/-!
The grid n²/96 has local mesh asymptotic to √(x/24). Two mesh widths
give the desired leading constant. The open input counts prime powers
on this fixed grid, with only a logarithmic threshold. Proper powers
contribute at most one point per exponent, even allowing composite bases.
-/
namespace OMA.R_Erdos470_erdos_470_parts_ii_R1_H2_R3_H1_R1


/-- A lower bound on the support of the von Mangoldt function. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ S : Finset ℕ,
    (n+1)^2 < 2^S.card ∧
    ∀ x ∈ S, (n^2 < 96*x ∧ 96*x ≤ (n+1)^2) ∧ ∃ a k : ℕ, a.Prime ∧ 0 < k ∧ x = a^k

/-- An elementary upper bound for the proper perfect powers in one cell. -/
def H2 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ),
    (∀ x ∈ S, (n^2 < 96*x ∧ 96*x ≤ (n+1)^2) ∧ ∃ a k : ℕ, 2 ≤ a ∧ x = a^(k+2)) →
    2^S.card ≤ (n+1)^2

lemma separated {n a b k : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (hx : (n^2 < 96*(a^(k+2)) ∧ 96*(a^(k+2)) ≤ (n+1)^2)) (hy : (n^2 < 96*(b^(k+2)) ∧ 96*(b^(k+2)) ≤ (n+1)^2)) : False := by
  have low := hx.1
  have high := hy.2
  rw [pow_add] at low high
  have hp : 1 ≤ a^k := Nat.one_le_pow k a (by omega)
  have hs : a^k * a^2 ≤ (a^k*a)^2 := by
    have h := Nat.mul_le_mul_right (a^2) (Nat.mul_le_mul_left (a^k) hp)
    nlinarith
  have hn : n < 10*(a^k*a) := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h 2
    nlinarith
  have step := Nat.mul_le_mul (Nat.pow_le_pow_left hab.le k)
    (Nat.pow_le_pow_left (show a+1 ≤ b from hab) 2)
  nlinarith

theorem proper_bound : H2 := by
  intro n S h
  classical
  have ex : ∀ x : ℕ, ∃ k : ℕ, x ∈ S → ∃ a : ℕ, 2 ≤ a ∧ x = a^(k+2) := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨a,k,ha,e⟩ := (h x hx).2
      exact ⟨k, fun _ => ⟨a,ha,e⟩⟩
    · exact ⟨0, fun m => (hx m).elim⟩
  let f := fun x => Classical.choose (ex x)
  have spec (x : ℕ) (m : x ∈ S) : ∃ a : ℕ, 2 ≤ a ∧ x = a^(f x+2) :=
    Classical.choose_spec (ex x) m
  by_contra! bad
  have maps : Set.MapsTo f S (Finset.range (S.card-1)) := by
    intro x mx
    obtain ⟨a,ha,e⟩ := spec x mx
    have hi := (h x mx).1.2
    apply Finset.mem_range.mpr
    by_contra! ge
    have t : 2^S.card ≤ x := by
      rw [e]
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : S.card ≤ f x+2)).trans
        (Nat.pow_le_pow_left ha _)
    omega
  have pos : 0 < S.card := by
    by_contra! hz
    rw [show S.card = 0 by omega, pow_zero] at bad
    exact bad.not_ge (Nat.one_le_pow 2 (n+1) (by omega))
  obtain ⟨x,mx,y,my,ne,eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (show (Finset.range (S.card-1)).card < S.card by rw [Finset.card_range]; omega) maps
  obtain ⟨a,ha,ea⟩ := spec x mx
  obtain ⟨b,hb,eb⟩ := spec y my
  rw [eq] at ea
  have cx := (h x mx).1
  have cy := (h y my).1
  rw [ea] at cx
  rw [eb] at cy
  rcases lt_trichotomy a b with lt | same | gt
  · exact separated ha lt cx cy
  · exact ne (ea.trans (by rw [same]; exact eb.symm))
  · exact separated hb gt cy cx

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_ii_R1_H2_R3.H1 := by
  rintro ⟨N, count⟩ bound
  refine ⟨N^2, ?_⟩
  intro p q _ _ base pq empty
  let m := Nat.sqrt (96*p)
  have ml : m^2 ≤ 96*p := Nat.sqrt_le' _
  have mu : 96*p < (m+1)^2 := Nat.lt_succ_sqrt' _
  have Nm : N ≤ m := Nat.le_sqrt'.mpr (by omega)
  obtain ⟨S,large,mem⟩ := count (m+1) (by omega)
  have upper : 96*q ≤ (m+1+1)^2 := by
    by_contra! far
    apply large.not_ge
    apply bound
    intro x mx
    obtain ⟨cell,a,k,pa,hk,e⟩ := mem x mx
    refine ⟨cell,a,k-2,pa.two_le,?_⟩
    have comp : ¬ x.Prime := empty x (by have := cell.1; omega) (by have := cell.2; omega)
    have kn : k ≠ 1 := by
      intro one
      rw [one,pow_one] at e
      exact comp (e.symm ▸ pa)
    rw [show k-2+2 = k by omega]
    exact e
  have gap : 24*(q-p) ≤ m+1 := by
    have eq : q = p + (q-p) := by omega
    nlinarith
  by_cases small : q-p ≤ 2
  · simp [Nat.sub_eq_zero_of_le small]
  have sub : q-p-2+2 = q-p := by omega
  have prod := congrArg (fun z : ℕ => (q-p)*z) sub
  have sharp : 24*(q-p)-1 ≤ m := by omega
  have t := Nat.pow_le_pow_left sharp 2
  have u : 24*(q-p)-1+1 = 24*(q-p) := by omega
  nlinarith [congrArg (fun z : ℕ => z^2) u]

end OMA.R_Erdos470_erdos_470_parts_ii_R1_H2_R3_H1_R1
