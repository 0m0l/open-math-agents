import OMAReductions.R_Erdos854_erdos_854_parts_ii_R2

-- Reduction Erdos854.erdos_854.parts.ii.R2.H2.R1 of step Erdos854.erdos_854.parts.ii.R2.H2
-- Credit: @bravehon8690

namespace OMA.R_Erdos854_erdos_854_parts_ii_R2_H2_R1

open Filter Erdos854

theorem one_factor {d x : ℕ} {R : Finset ℕ}
    (prime : ∀ p ∈ R, Nat.Prime p)
    (large : ∀ p ∈ R, ∀ q ∈ R, p ≠ q → d < p*q)
    (hx : 0 < x) (hxd : x ≤ d) :
    (R.filter fun p => p ∣ x).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  obtain ⟨pr,pd⟩ := Finset.mem_filter.mp hp
  obtain ⟨qr,qd⟩ := Finset.mem_filter.mp hq
  by_contra ne
  have co := (Nat.coprime_primes (prime p pr) (prime q qr)).mpr ne
  exact (large p pr q qr ne).not_ge
    ((Nat.le_of_dvd hx (co.mul_dvd_of_dvd_of_dvd pd qd)).trans hxd)

theorem spare {d x : ℕ} {R : Finset ℕ}
    (prime : ∀ p ∈ R, Nat.Prime p)
    (large : ∀ p ∈ R, ∀ q ∈ R, p ≠ q → d < p*q)
    (hx : 0 < x) (hxd : x < d) (hc : 2 < R.card) :
    ∃ p ∈ R, x % p ≠ 0 ∧ x % p ≠ d % p := by
  have h := Finset.card_union_le (R.filter fun p => p ∣ x)
    (R.filter fun p => p ∣ d-x)
  have small := h.trans (Nat.add_le_add (one_factor prime large hx hxd.le)
    (one_factor prime large (Nat.sub_pos_of_lt hxd) (Nat.sub_le d x)))
  obtain ⟨p,pr,hp⟩ := Finset.exists_mem_notMem_of_card_lt_card (small.trans_lt hc)
  refine ⟨p,pr,fun he => hp (Finset.mem_union.mpr
    (.inl (Finset.mem_filter.mpr ⟨pr,Nat.dvd_of_mod_eq_zero he⟩))),?_⟩
  intro he
  exact hp (Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr
    ⟨pr,(Nat.modEq_iff_dvd' hxd.le).mp he⟩)))

/-- Only reserve coordinates change. Each insertion consumes a single prime. -/
theorem fill {d : ℕ} (S R : Finset ℕ) (f : ℕ → ℕ)
    (inside : ∀ x ∈ S, 0 < x ∧ x < d)
    (prime : ∀ p ∈ R, Nat.Prime p)
    (large : ∀ p ∈ R, ∀ q ∈ R, p ≠ q → d < p*q)
    (size : S.card + 2 ≤ R.card) :
    ∃ g : ℕ → ℕ, (∀ p, p ∉ R → g p = f p) ∧
      (∀ p, g p = f p ∨ (g p ≠ 0 ∧ g p ≠ d % p ∧ (0 < p → g p < p))) ∧
      ∀ x ∈ S, ∃ p ∈ R, g p = x % p := by
  induction S using Finset.induction_on generalizing R with
  | empty => exact ⟨f,fun _ _ => rfl,fun _ => .inl rfl,by simp⟩
  | @insert x S hx ih =>
    rw [Finset.card_insert_of_notMem hx] at size
    obtain ⟨hl,hr⟩ := inside x (Finset.mem_insert_self _ _)
    obtain ⟨p,hp,hzero,hend⟩ := spare prime large hl hr (by omega)
    have sub := Finset.erase_subset p R
    obtain ⟨g,same,good,cov⟩ := ih (R.erase p)
      (fun y hy => inside y (Finset.mem_insert_of_mem hy))
      (fun q hq => prime q (sub hq))
      (fun q hq r hr' => large q (sub hq) r (sub hr'))
      (by rw [Finset.card_erase_of_mem hp]; omega)
    refine ⟨fun q => if q = p then x % p else g q,?_,?_,?_⟩
    · intro q hq
      simp only [if_neg (show q ≠ p from fun e => hq (e ▸ hp))]
      exact same q (fun h => hq (sub h))
    · intro q
      by_cases e : q = p
      · subst q
        simp only [if_true]
        exact .inr ⟨hzero,hend,fun hp => Nat.mod_lt _ hp⟩
      simp only [if_neg e]
      exact good q
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | h
      · exact ⟨p,hp,if_pos rfl⟩
      obtain ⟨q,hq,he⟩ := cov y h
      exact ⟨q,sub hq,(if_neg (Finset.mem_erase.mp hq).1).trans he⟩

/-- A positive proportion of lengths admit sparse partial sieves. -/
def H1 : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ᶠ k : ℕ in atTop,
    ∃ D : Finset ℕ, maxGap (kthPrimorial k) ≤ m * D.card ∧
      ∀ d ∈ D, 2 < d ∧ ∃ (R S : Finset ℕ) (f : ℕ → ℕ),
        R ⊆ (kthPrimorial k).primeFactors ∧
        (∀ p ∈ R, ∀ q ∈ R, p ≠ q → d < p*q) ∧
        (∀ p ∈ (kthPrimorial k).primeFactors, f p ≠ 0 ∧ f p ≠ d % p ∧ f p < p) ∧
        (∀ x ∈ S, 0 < x ∧ x < d) ∧ S.card + 2 ≤ R.card ∧
        ∀ x, 0 < x → x < d → x ∉ S →
          ∃ p ∈ (kthPrimorial k).primeFactors, p ∉ R ∧ f p = x % p

/-- Realize a completed residue cover as a non-wrapping gap by CRT. -/
def H2 : Prop :=
  ∀ k d : ℕ, 2 < d → ∀ g : ℕ → ℕ,
    (∀ p ∈ (kthPrimorial k).primeFactors, g p ≠ 0 ∧ g p ≠ d % p ∧ g p < p) →
    (∀ x, 0 < x → x < d → ∃ p ∈ (kthPrimorial k).primeFactors, g p = x % p) →
    d ∈ gapSet (kthPrimorial k)

theorem main : H1 → H2 → OMA.R_Erdos854_erdos_854_parts_ii_R2.H2 := by
  rintro ⟨m,hm,h⟩ crt
  refine ⟨m,hm,?_⟩
  filter_upwards [h] with k hk
  obtain ⟨D,hD,partialSieve⟩ := hk
  refine hD.trans (Nat.mul_le_mul_left m (Finset.card_le_card ?_))
  intro d hd
  obtain ⟨hd',R,S,f,sub,large,safe,inside,size,cov⟩ := partialSieve d hd
  obtain ⟨g,same,good,fillS⟩ := fill S R f inside
    (fun p hp => Nat.prime_of_mem_primeFactors (sub hp)) large size
  apply crt k d hd' g
  · intro p hp
    rcases good p with e | hgood
    · rw [e]
      exact safe p hp
    exact ⟨hgood.1,hgood.2.1,hgood.2.2 (Nat.prime_of_mem_primeFactors hp).pos⟩
  intro x hx hxd
  by_cases hs : x ∈ S
  · obtain ⟨p,hp,he⟩ := fillS x hs
    exact ⟨p,sub hp,he⟩
  obtain ⟨p,hp,hn,he⟩ := cov x hx hxd hs
  exact ⟨p,hp,(same p hn).trans he⟩

end OMA.R_Erdos854_erdos_854_parts_ii_R2_H2_R1
