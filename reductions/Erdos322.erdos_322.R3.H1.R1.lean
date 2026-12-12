import OMAReductions.R_Erdos322_erdos_322_R3

namespace OMA.R_Erdos322_erdos_322_R3_H1_R1


-- Seek a polynomial excess in a single modular fiber of a box.
-- The lower cutoff keeps the resulting integer sums unbounded.
def H1 : Prop := ∀ k : ℕ, 3 ≤ k → ∃ d : ℕ, ∀ B : ℕ,
    ∃ X q r t : ℕ, B < q ∧ X^k ≤ q ∧ 2*(k*q) ≤ t^d ∧
      (k+1)*t < ((Finset.univ : Finset (Fin k → Fin (X+1))).filter
        (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ q < (∑ i, (a i : ℕ)^k) ∧ (∑ i, (a i : ℕ)^k) % q = r)).card

-- Bounded lifting for a general integer-valued map on a finite set.
def H2 : Prop := ∀ (α : Type) (s : Finset α) (f : α → ℕ) (q r k t : ℕ),
    0 < q → (∀ a ∈ s, f a ≤ k*q ∧ f a % q = r) →
    (k+1)*t < s.card → ∃ n : ℕ, t < (s.filter (fun a ↦ f a = n)).card

theorem lifting : H2 := by
  intro α s f q r k t hq hf hs
  have maps : ∀ a ∈ s, f a / q ∈ Finset.range (k+1) := by
    intro a ha
    rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hq, Nat.succ_mul]
    exact lt_of_le_of_lt (hf a ha).1 (by omega)
  obtain ⟨j, _, hj⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := fun a ↦ f a / q) maps (n := t) (by simpa using hs)
  refine ⟨r + q*j, lt_of_lt_of_le hj (Finset.card_le_card ?_)⟩
  intro a ha
  obtain ⟨has, he⟩ := Finset.mem_filter.mp ha
  refine Finset.mem_filter.mpr ⟨has, ?_⟩
  change f a / q = j at he
  rw [← he, ← (hf a has).2, Nat.mod_add_div]

theorem main : H1 → H2 → OMA.R_Erdos322_erdos_322_R3.H1 := by
  intro boxes lift k hk
  obtain ⟨d, hd⟩ := boxes k hk
  refine ⟨2*d, ?_⟩
  intro B
  obtain ⟨X,q,r,t,hB,hX,ht,hs⟩ := hd B
  let weight : (Fin k → Fin (X+1)) → ℕ := fun a ↦ ∑ i, (a i : ℕ)^k
  let s := (Finset.univ : Finset (Fin k → Fin (X+1))).filter
    (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ q < weight a ∧ weight a % q = r)
  have bound : ∀ a ∈ s, weight a ≤ k*q ∧ weight a % q = r := by
    intro a ha
    refine ⟨?_, (Finset.mem_filter.mp ha).2.2.2⟩
    calc
      weight a ≤ ∑ _i : Fin k, q := Finset.sum_le_sum fun i _ ↦
        le_trans (Nat.pow_le_pow_left (Nat.le_of_lt_succ (a i).isLt) k) hX
      _ = k*q := by simp
  obtain ⟨n, hn⟩ := lift _ s weight q r k t (by omega) bound hs
  let u := s.filter (fun a ↦ weight a = n)
  change t < u.card at hn
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hn)
  obtain ⟨has,han⟩ := Finset.mem_filter.mp ha
  have lo : q < n := han ▸ (Finset.mem_filter.mp has).2.2.1
  have hi : n ≤ k*q := han ▸ (bound a has).1
  let N := n-1
  have hN : n ∈ Finset.Ioc N (2*N) := Finset.mem_Ioc.mpr (by unfold N; omega)
  have hx : X ≤ X^k := Nat.le_self_pow (by omega) X
  let e : Fin (X+1) → Fin (2*N+1) := fun x ↦ ⟨x.val, by
    have := x.isLt
    unfold N
    omega⟩
  let F : (Fin (2*d+1) → ↥u) → Fin (2*d+1) → Fin k → Fin (2*N+1) :=
    fun b j i ↦ e ((b j).val i)
  refine ⟨N, by unfold N; omega, ?_⟩
  have big : (2*N)^2 < Fintype.card (Fin (2*d+1) → ↥u) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    calc
      (2*N)^2 ≤ (t^d)^2 := Nat.pow_le_pow_left (by unfold N; omega) _
      _ = t^(2*d) := by rw [← pow_mul, Nat.mul_comm d]
      _ ≤ u.card^(2*d) := Nat.pow_le_pow_left hn.le _
      _ < u.card^(2*d+1) := by
        have htwo : 1 < t := by
          by_contra! h
          have hp := Nat.pow_le_pow_left h d
          rw [one_pow] at hp
          omega
        exact pow_lt_pow_right₀ (by omega) (by omega)
  apply lt_of_lt_of_le big
  rw [← Fintype.card_coe]
  apply Fintype.card_le_of_injective
    (fun b ↦ (⟨F b, by
      have eqn (j : Fin (2*d+1)) : (∑ i, (F b j i : ℕ)^k) = n :=
        (Finset.mem_filter.mp (b j).property).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_, by rw [eqn]; exact hN, fun j ↦ (eqn j).trans (eqn 0).symm⟩
      intro j i
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp (b j).property).1).2.1 i
      ⟩ : ↥(_ : Finset (Fin (2*d+1) → Fin k → Fin (2*N+1)))))
  intro b c h
  have he : F b = F c := congrArg Subtype.val h
  funext j
  apply Subtype.ext
  funext i
  have hval := congrArg Fin.val (congrFun (congrFun he j) i)
  exact Fin.ext hval

end OMA.R_Erdos322_erdos_322_R3_H1_R1
