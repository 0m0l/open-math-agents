import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1_H2_R1

-- Credit: @kimihiro64
/-!
# A small-prime sieve and two cofactor searches

For the upper part of Hercher's finite range (arXiv:2411.01964, Theorem 5),
separate the primes at 2^17. The small sieve needs only primes below this
threshold. A large square leaves a cofactor below 2^16. If two such squares
occur, their cofactors must differ and the two products are separated by
the difference of two of the thirteen shifts.

H1 asks for a survivor of the small sieve. H2 needs a second survivor only
on the explicitly parameterized large-square progressions. H3 only checks
collisions of two different progressions, where a full squarefree witness
is required. No enumeration is assumed by the reduction.
-/

namespace OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, Odd n → 2 ^ 40 ≤ n → n < 2 ^ 50 → 3 ∣ n →
    ∃ i : Fin 13, ∀ p : ℕ, p.Prime → 3 < p → p < 2 ^ 17 →
      ¬ p ^ 2 ∣ n - 2 ^ (i.val + 1)

def H2 : Prop :=
  ∀ (i : Fin 13) (p u : ℕ), p.Prime → 2 ^ 17 ≤ p → p < 2 ^ 25 →
    0 < u → u < 2 ^ 16 →
    let n := p ^ 2 * u + 2 ^ (i.val + 1)
    Odd n → 2 ^ 40 ≤ n → n < 2 ^ 50 → 3 ∣ n →
    ∃ j : Fin 13, j ≠ i ∧ ∀ q : ℕ, q.Prime → 3 < q → q < 2 ^ 17 →
      ¬ q ^ 2 ∣ n - 2 ^ (j.val + 1)

def H3 : Prop :=
  ∀ (i j : Fin 13) (p q u v : ℕ), j ≠ i → p ≠ q →
    p.Prime → 2 ^ 17 ≤ p → p < 2 ^ 25 →
    q.Prime → 2 ^ 17 ≤ q → q < 2 ^ 25 →
    0 < u → u < 2 ^ 16 → 0 < v → v < 2 ^ 16 → u ≠ v →
    p ^ 2 * u + 2 ^ (i.val + 1) = q ^ 2 * v + 2 ^ (j.val + 1) →
    let n := p ^ 2 * u + 2 ^ (i.val + 1)
    Odd n → 2 ^ 40 ≤ n → n < 2 ^ 50 → 3 ∣ n →
    ∃ k : Fin 13, Squarefree (n - 2 ^ (k.val + 1))

private theorem shift_bound (i : Fin 13) : 2 ^ (i.val + 1) ≤ (8192 : ℕ) :=
  Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show i.val + 1 ≤ 13 by omega)

private theorem cofactor {n p : ℕ} (i : Fin 13)
    (lo : 2 ^ 40 ≤ n) (hi : n < 2 ^ 50) (big : 2 ^ 17 ≤ p)
    (h : p ^ 2 ∣ n - 2 ^ (i.val + 1)) :
    ∃ u : ℕ, 0 < u ∧ u < 2 ^ 16 ∧ n = p ^ 2 * u + 2 ^ (i.val + 1) := by
  obtain ⟨u, hu⟩ := h
  have hshift := shift_bound i
  have hprod : p ^ 2 * u < 2 ^ 50 := by
    rw [← hu]
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi
  have hmul := Nat.mul_le_mul_right u (Nat.pow_le_pow_left big 2)
  refine ⟨u, ?_, ?_, ?_⟩
  · by_contra hn
    have hz : u = 0 := by omega
    rw [hz, Nat.mul_zero] at hu
    omega
  · omega
  · omega

private theorem separate {p q u : ℕ} (hp : 2 ^ 17 ≤ p) (hlt : p < q)
    (hu : 0 < u) : p ^ 2 * u + 8192 < q ^ 2 * u := by
  have h := Nat.pow_le_pow_left (show p + 1 ≤ q from hlt) 2
  have he : (p + 1) ^ 2 = p ^ 2 + p + p + 1 := by
    simp only [pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  rw [he] at h
  have hh := Nat.mul_le_mul_right u (show p ^ 2 + 8193 ≤ q ^ 2 by omega)
  rw [Nat.add_mul] at hh
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1_H2_R1.H2 := by
  intro one two three n odd lo hi h3 p inj hp
  obtain ⟨i, good⟩ := one n odd lo hi h3
  obtain ⟨pi, li, ui, di⟩ := hp i
  have bi : 2 ^ 17 ≤ p i := Nat.le_of_not_gt fun h => good (p i) pi li h di
  obtain ⟨u, up, ub, ei⟩ := cofactor i lo hi bi di
  have second := two i (p i) u pi bi ui up ub
  dsimp only at second
  rw [← ei] at second
  obtain ⟨j, ji, good'⟩ := second odd lo hi h3
  obtain ⟨pj, lj, uj, dj⟩ := hp j
  have bj : 2 ^ 17 ≤ p j := Nat.le_of_not_gt fun h => good' (p j) pj lj h dj
  obtain ⟨v, vp, vb, ej⟩ := cofactor j lo hi bj dj
  have ne : p i ≠ p j := fun h => ji (inj h.symm)
  have uv : u ≠ v := by
    intro eq
    subst v
    have si := shift_bound i
    have sj := shift_bound j
    have left : p i ^ 2 * u ≤ n := by rw [ei]; exact Nat.le_add_right _ _
    have right : p j ^ 2 * u ≤ n := by rw [ej]; exact Nat.le_add_right _ _
    rcases Nat.lt_or_gt_of_ne ne with h | h
    · have := separate bi h up
      omega
    · have := separate bj h up
      omega
  have last := three i j (p i) (p j) u v ji ne pi bi ui pj bj uj up ub vp vb uv
    (ei.symm.trans ej)
  dsimp only at last
  rw [← ei] at last
  obtain ⟨k, hs⟩ := last odd lo hi h3
  exact (Nat.squarefree_iff_prime_squarefree.mp hs (p k) (hp k).1)
    (by simpa only [pow_two] using (hp k).2.2.2)

end OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1_H2_R1_H2_R1
