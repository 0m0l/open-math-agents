import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R2

/-!
# Sendov's weighted direction inequality from eleven classes onward

H1 bounds the unweighted system at eleven classes. H2 transfers any
unweighted bound to binary copies at each vertex. H3 concerns arbitrary
orientations with separated incoming and outgoing layers. At any even
layer it gives a matching whose edges extend to chains spanning all even
layers. This leaves H4, an unweighted problem for n ≥ 7 with these
matchings available at every cut.
-/

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R2_H2_R1

def H1 : Prop :=
  ∀ {N : ℕ}, 2 ≤ N → ∀ (d : Fin N → Fin N → ℕ),
    (∀ x y, d x y < 22) →
    (∀ x y, x ≠ y → d y x + 11 = d x y ∨ d x y + 11 = d y x) →
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let a := (d y z + 22 - d x y) % 22
      let b := (d z x + 22 - d y z) % 22
      let c := (d x y + 22 - d z x) % 22
      (2 ≤ a ∧ a ≤ 11 ∧ 2 ≤ b ∧ b ≤ 11 ∧ 2 ≤ c ∧ c ≤ 11) ∨
      (11 ≤ a ∧ a + 2 ≤ 22 ∧ 11 ≤ b ∧ b + 2 ≤ 22 ∧ 11 ≤ c ∧ c + 2 ≤ 22)) →
    N ≤ 40

def H2 : Prop :=
  ∀ {K L : ℕ}, 3 ≤ K → (
  ∀ {N : ℕ}, 2 ≤ N → ∀ (d : Fin N → Fin N → ℕ),
    (∀ x y, d x y < (2*K)) →
    (∀ x y, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x) →
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let a := (d y z + (2*K) - d x y) % (2*K)
      let b := (d z x + (2*K) - d y z) % (2*K)
      let c := (d x y + (2*K) - d z x) % (2*K)
      (2 ≤ a ∧ a ≤ K ∧ 2 ≤ b ∧ b ≤ K ∧ 2 ≤ c ∧ c ≤ K) ∨
      (K ≤ a ∧ a + 2 ≤ (2*K) ∧ K ≤ b ∧ b + 2 ≤ (2*K) ∧ K ≤ c ∧ c + 2 ≤ (2*K))) →
    N ≤ L) →
  ∀ {N : ℕ}, ∀ (d : Fin N → Fin N → ℕ) (P : Finset (Fin N)), 2 ≤ P.card →
  (∀ x ∈ P, ∀ y ∈ P, d x y < 2 * K) →
  (∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x) →
  (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
  let a := (d y z + 2 * K - d x y) % (2 * K); let b := (d z x + 2 * K - d y z) % (2 * K); let c := (d x y + 2 * K - d z x) % (2 * K);
  (2 ≤ a ∧ a ≤ K ∧ 2 ≤ b ∧ b ≤ K ∧ 2 ≤ c ∧ c ≤ K) ∨
  (K ≤ a ∧ a + 2 ≤ 2 * K ∧ K ≤ b ∧ b + 2 ≤ 2 * K ∧ K ≤ c ∧ c + 2 ≤ 2 * K)) →
  (∑ v ∈ P, 2 ^ ((((Finset.range K).filter (fun i => ∀ w ∈ P, w ≠ v →
  2 ≤ min ((i + K - d v w % K) % K) ((d v w % K + K - i) % K))).powerset.filter
  (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K))).sup
  Finset.card)) ≤ L

def H3 : Prop :=
  ∀ {N m p : ℕ} (E : ℕ → Fin N → Fin N → Prop), p ≤ m →
    (∀ x y, x ≠ y → ∃ k ≤ 2*m, E k x y ∨ E k y x) →
    (∀ i j x y z, E i x y → E j y z → i+2 ≤ j ∨ j+2 ≤ i) →
    ∃ (T : Finset (Fin N)) (f : Fin N → Fin N), N ≤ T.card + 2^m ∧
      Set.InjOn f ↑T ∧ ∀ x ∈ T, f x ∉ T ∧
      ∃ g : ℕ → Fin N × Fin N, g p = (x,f x) ∧
        (∀ i ≤ m, E (2*i) (g i).1 (g i).2) ∧
        (∀ i < m, (g i).2 = (g (i+1)).1 ∨ (g i).1 = (g (i+1)).2)

def H4 : Prop :=
  ∀ {n K : ℕ}, K = 2*n-1 → 7 ≤ n → ∀ {N : ℕ}, 2 ≤ N → ∀ (d : Fin N → Fin N → ℕ),
    (∀ x y, d x y < (2*K)) →
    (∀ x y, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x) →
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let a := (d y z + (2*K) - d x y) % (2*K)
      let b := (d z x + (2*K) - d y z) % (2*K)
      let c := (d x y + (2*K) - d z x) % (2*K)
      (2 ≤ a ∧ a ≤ K ∧ 2 ≤ b ∧ b ≤ K ∧ 2 ≤ c ∧ c ≤ K) ∨
      (K ≤ a ∧ a + 2 ≤ (2*K) ∧ K ≤ b ∧ b + 2 ≤ (2*K) ∧ K ≤ c ∧ c + 2 ≤ (2*K))) →
    (∀ t < K, ∀ p ≤ n-1,
      ∃ (T : Finset (Fin N)) (f : Fin N → Fin N), N ≤ T.card + 2^(n-1) ∧
        Set.InjOn f ↑T ∧ ∀ x ∈ T, f x ∉ T ∧
        ∃ g : ℕ → Fin N × Fin N, g p = (x,f x) ∧
          (∀ i ≤ n-1, (g i).1 ≠ (g i).2 ∧ d (g i).1 (g i).2 = t+2*i) ∧
          (∀ i < n-1, (g i).2 = (g (i+1)).1 ∨ (g i).1 = (g (i+1)).2)) →
    N ≤ 2^(n-1) + 2^(n-3)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R2.H2 := by
  intro small clone matchings large n N K hk hn d P size bd rev tri _ _
  refine clone (by omega) ?_ d P size bd rev tri
  intro M hM D b r g
  by_cases hn6 : n = 6
  · subst n
    subst K
    exact small hM D b r g
  refine large hk (by omega) hM D b r g ?_
  intro t ht p hp
  let E (i : ℕ) (x y : Fin M) := x ≠ y ∧ D x y = t+i
  apply matchings E hp
  · intro x y ne
    have := r x y ne
    have := b x y
    have := b y x
    by_cases h : t ≤ D x y ∧ D x y < t+K
    · exact ⟨D x y-t,by omega,.inl ⟨ne,by omega⟩⟩
    · exact ⟨D y x-t,by omega,.inr ⟨ne.symm,by omega⟩⟩
  · rintro i j x y z ⟨xy,u⟩ ⟨yz,v⟩
    by_cases xz : x = z
    · subst z
      have := r x y xy
      omega
    have turn : 2 ≤ (D y z + 2*K - D x y) % (2*K) ∧
        (D y z + 2*K - D x y) % (2*K) + 2 ≤ 2*K := by
      rcases g _ _ _ xy yz xz with h|h <;> obtain ⟨h1,h2,_⟩ := h <;> omega
    have := b x y
    have := b y z
    by_cases lo : D x y ≤ D y z
    · rw [show D y z + 2*K - D x y = (D y z - D x y) + 2*K by omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)] at turn
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at turn
      omega

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R2_H2_R1
