import OMAStatements.S_oeis_a352801

namespace OMA.R_oeis_a352801_R1
open Finset OMA.S_oeis_a352801
theorem rowCount {n : ℕ} (S : Finset (Fin n × Fin n)) :
    ∑ i, (((univ : Finset (Fin n)).filter (fun j => (i,j) ∈ S))).card = S.card := by
  rw [← card_sigma]
  apply card_bij (fun p _ => (p.1,p.2))
  · simp [Finset.mem_filter]
  · rintro ⟨i,j⟩ _ ⟨a,b⟩ _ h
    simpa using h
  · rintro ⟨a,b⟩ h
    exact ⟨⟨a,b⟩, by simpa [Finset.mem_filter] using h, rfl⟩

theorem pairCount {n : ℕ} {S : Finset (Fin n × Fin n)} (hS : RectFree S) :
    ∑ i, ((((univ : Finset (Fin n)).filter (fun j => (i,j) ∈ S))).offDiag).card ≤ (univ : Finset (Fin n)).offDiag.card := by
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun p => p.2)
  · intro p hp
    obtain ⟨_, hx⟩ := mem_sigma.mp hp
    exact mem_offDiag.mpr ⟨mem_univ _, mem_univ _, (mem_offDiag.mp hx).2.2⟩
  · rintro ⟨i, j, k⟩ hp ⟨a, b, c⟩ hq he
    change (j,k) = (b,c) at he
    cases he
    have H := mem_offDiag.mp (mem_sigma.mp hp).2
    have K := mem_offDiag.mp (mem_sigma.mp hq).2
    simp [Finset.mem_filter] at H K
    have : i = a := by
      by_contra hn
      exact hS i a j k hn H.2.2 ⟨H.1,H.2.1,K.1,K.2.1⟩
    subst a
    rfl

theorem linearBound {n : ℕ} {S : Finset (Fin n × Fin n)} (hs : RectFree S) :
    4*S.card ≤ n*n-n+6*n := by
  have bound (d : ℕ) : 4*d ≤ (d*d-d)+6 := by
    rcases d with _|d
    · decide
    rcases d with _|d
    · decide
    rcases d with _|d
    · decide
    have h : d.succ.succ.succ ≤ d.succ.succ.succ * d.succ.succ.succ := by nlinarith
    have hd := Nat.sub_add_cancel h
    nlinarith [Nat.zero_le (d*d)]
  have h := Finset.sum_le_sum (s := (univ : Finset (Fin n)))
    (fun i _ => bound (((univ : Finset (Fin n)).filter (fun j => (i,j) ∈ S))).card)
  simp only [← mul_sum, rowCount, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul] at h
  have hp := pairCount hs
  simp only [offDiag_card, card_univ, Fintype.card_fin] at hp
  omega

theorem tangent (d q : ℕ) :
    2*q*d ≤ d*d-d+q*(q+1) := by
  by_cases hd : d = 0
  · simp [hd]
  have h : d ≤ d*d := by nlinarith
  have he := Nat.sub_add_cancel h
  by_cases hq : d ≤ q
  · nlinarith [Nat.sub_add_cancel hq, Nat.zero_le ((q-d)*(q-d+1))]
  · have hq' : q+1 ≤ d := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hq'
    subst d
    nlinarith [Nat.zero_le (k*k)]

theorem planeBound {q n : ℕ} (hq : 0 < q) (hn : n = q*(q+1)+1)
    {S : Finset (Fin n × Fin n)} (hs : RectFree S) : S.card ≤ n*(q+1) := by
  have h := Finset.sum_le_sum (s := (univ : Finset (Fin n)))
    (fun i _ => tangent (((univ : Finset (Fin n)).filter (fun j => (i,j) ∈ S))).card q)
  simp only [← mul_sum, rowCount, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul] at h
  have hp := pairCount hs
  simp only [offDiag_card, card_univ, Fintype.card_fin] at hp
  have h1 : n ≤ n*n := by nlinarith
  have he := Nat.sub_add_cancel h1
  have h2 : 2*q*S.card ≤ n*n-n+n*(q*(q+1)) := by
    apply h.trans
    convert Nat.add_le_add_right hp (n*(q*(q+1))) using 1 <;> first | ring | rfl
  have h3 : n*n-n+n*(q*(q+1)) = 2*q*(n*(q+1)) := by
    have H : n*n = n*(q*(q+1)+1) := congrArg (n*·) hn
    nlinarith
  rw [h3] at h2
  exact Nat.le_of_mul_le_mul_left h2 (by omega)

theorem starSymm (n : ℕ) : Symm (univ.filter (fun p : Fin n × Fin n => (p.1.val = 0 ∧ p.2.val ≠ 0) ∨ (p.2.val = 0 ∧ p.1.val ≠ 0) ∨ (p.1 = p.2 ∧ p.1.val ≠ 0))) := by
  intro i j
  simp [Finset.mem_filter]
  tauto

theorem starFree (n : ℕ) : RectFree (univ.filter (fun p : Fin n × Fin n => (p.1.val = 0 ∧ p.2.val ≠ 0) ∨ (p.2.val = 0 ∧ p.1.val ≠ 0) ∨ (p.1 = p.2 ∧ p.1.val ≠ 0))) := by
  intro i a j b hia hjb h
  simp [Finset.mem_filter] at h
  grind [Fin.ext_iff]


-- A cyclic perfect difference set supplies the incidence matrix via i+j ∈ D.
def H1 : Prop := ∀ q : ℕ, IsPrimePow q →
  ∃ D : Finset (Fin (q*(q+1)+1)), D.card = q+1 ∧
    ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D,
      a ≠ b → a-b = c-d → a = c

-- At the remaining orders it suffices to dominate each incidence packing.
def H2 : Prop := ∀ n : ℕ, 6 ≤ n → (∀ q : ℕ, IsPrimePow q → n ≠ q*(q+1)+1) →
  ∀ S : Finset (Fin n × Fin n), RectFree S →
  ∃ T : Finset (Fin n × Fin n), Symm T ∧ RectFree T ∧ S.card ≤ T.card

theorem cyclicMatrix {n : ℕ} [NeZero n] (D : Finset (Fin n))
    (hD : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D,
      a ≠ b → a-b = c-d → a = c) :
    ∃ T : Finset (Fin n × Fin n), Symm T ∧ RectFree T ∧ T.card = n*D.card := by
  let T := univ.filter (fun p : Fin n × Fin n => p.1+p.2 ∈ D)
  refine ⟨T, ?_, ?_, ?_⟩
  · intro i j
    simp [T, add_comm]
  · intro i k j l hik hjl H
    simp [T] at H
    have eq := hD _ H.1 _ H.2.1 _ H.2.2.1 _ H.2.2.2
      (fun he => hjl (add_left_cancel he)) (by abel)
    exact hik (add_right_cancel eq)
  · rw [← rowCount]
    have h (i : Fin n) : (univ.filter (fun j => (i,j) ∈ T)).card = D.card := by
      apply card_bij (fun j _ => i+j)
      · simp [T]
      · intro a _ b _ he
        exact add_left_cancel he
      · intro a ha
        refine ⟨a-i, ?_, by abel⟩
        simpa [T, add_comm] using ha
    simp [h]

theorem small {n : ℕ} (hn : 1 ≤ n) (hn' : n < 6)
    (S : Finset (Fin n × Fin n)) (hs : RectFree S) :
    ∃ T : Finset (Fin n × Fin n), Symm T ∧ RectFree T ∧ S.card ≤ T.card := by
  by_cases h : n = 1
  · subst n
    exact ⟨univ, by intro i j; simp, by intro i i' j j' hi; exact (hi (Subsingleton.elim _ _)).elim,
      card_le_univ S⟩
  have B := linearBound hs
  refine ⟨_, starSymm n, starFree n, ?_⟩
  have hc : (univ.filter (fun p : Fin n × Fin n => (p.1.val = 0 ∧ p.2.val ≠ 0) ∨ (p.2.val = 0 ∧ p.1.val ≠ 0) ∨ (p.1 = p.2 ∧ p.1.val ≠ 0))).card = 3*(n-1) := by
    interval_cases n <;> first | omega | decide
  rw [hc]
  interval_cases n <;> simp_all <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352801.main := by
  intro h1 h2 n hn m
  have dom (S : Finset (Fin n × Fin n)) (hs : RectFree S) :
      ∃ T : Finset (Fin n × Fin n), Symm T ∧ RectFree T ∧ S.card ≤ T.card := by
    by_cases h : n < 6
    · exact small hn h S hs
    by_cases hp : ∃ q : ℕ, IsPrimePow q ∧ n = q*(q+1)+1
    · obtain ⟨q,hq,rfl⟩ := hp
      obtain ⟨D,hc,hd⟩ := h1 q hq
      obtain ⟨T,ht,hf,he⟩ := cyclicMatrix D hd
      refine ⟨T,ht,hf,?_⟩
      rw [he,hc]
      exact planeBound hq.pos rfl hs
    · exact h2 n (by omega) (fun q hq he => hp ⟨q,hq,he⟩) S hs
  constructor
  · rintro ⟨⟨T,ht,hf,hm⟩,hb⟩
    refine ⟨⟨T,hf,hm⟩, ?_⟩
    rintro k ⟨S,hs,rfl⟩
    obtain ⟨U,hu,hf',hle⟩ := dom S hs
    exact hle.trans (hb ⟨U,hu,hf',rfl⟩)
  · rintro ⟨⟨S,hs,rfl⟩,hb⟩
    obtain ⟨T,ht,hf,hle⟩ := dom S hs
    refine ⟨⟨T,ht,hf,le_antisymm (hb ⟨T,hf,rfl⟩) hle⟩, ?_⟩
    rintro k ⟨U,_,hf',rfl⟩
    exact hb ⟨U,hf',rfl⟩

end OMA.R_oeis_a352801_R1
