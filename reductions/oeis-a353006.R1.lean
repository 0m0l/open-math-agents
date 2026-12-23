import OMAStatements.S_oeis_a353006

/-!
For the greedy sequence A353006, the permutation question is equivalent to
recurrence modulo every prime of equal squares at adjacent indices.
-/

-- Credit: @vick33
namespace OMA.R_oeis_a353006_R1

open OMA.S_oeis_a353006

private theorem pre_succ (n : ℕ) : pre (n+1)=pre n++[a n] := rfl

private theorem length_pre (n : ℕ) : (pre n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pre_succ,ih]

private theorem mem_pre (m n : ℕ) : m∈pre n ↔ ∃ k < n, a k=m := by
  induction n with
  | zero => simp [pre]
  | succ n ih =>
    rw [pre_succ,List.mem_append,List.mem_singleton,ih]
    constructor
    · rintro (⟨k,hk,h⟩ | he)
      · exact ⟨k,by omega,h⟩
      · exact ⟨n,by omega,he.symm⟩
    · rintro ⟨k,hk,h⟩
      by_cases hl : k < n
      · exact Or.inl ⟨k,hl,h⟩
      · have : k=n := by omega
        exact Or.inr (this ▸ h).symm

private theorem first_value : a 0=1 := by simp [a,pre,next]

private theorem second_value : a 1=2 := by
  simp [a,pre,next]

private theorem a_recurrence (n : ℕ) :
    a (n+2) = sInf {m | 0 < m ∧ m ∉ pre (n+2) ∧
      1 < Nat.gcd m ((a (n+1)+a n)*Nat.dist (a (n+1)) (a n))} := by
  have hn : pre (n+2) ≠ [] := by
    intro h
    simpa [h] using length_pre (n+2)
  have hn1 : pre (n+2) ≠ [1] := by
    intro h
    have := length_pre (n+2)
    rw [h] at this
    simp at this
  have hl : (pre (n+2)).getLastD 0 = a (n+1) := by
    rw [show n+2=(n+1)+1 by omega,pre_succ,List.getLastD_concat]
  have hll : (pre (n+2)).dropLast.getLastD 0 = a n := by
    rw [show n+2=(n+1)+1 by omega,pre_succ,List.dropLast_concat,pre_succ,List.getLastD_concat]
  change next (pre (n+2)) = _
  rw [next,if_neg hn,if_neg hn1,hl,hll]

private theorem admissible_nonempty {l : List ℕ} {x y : ℕ}
    (hx : 0<x) (hy : 0<y) (hne : x≠y) :
    {m | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m ((x+y)*Nat.dist x y)}.Nonempty := by
  let B := (x+y)*Nat.dist x y
  have hd : 0<Nat.dist x y := by
    rcases le_total x y with h|h
    · rw [Nat.dist_eq_sub_of_le h]
      omega
    · rw [Nat.dist_eq_sub_of_le_right h]
      omega
  have hB : 1<B := by
    dsimp [B]
    nlinarith
  let m := (l.sum+1)*B
  have hlarge : l.sum < m := by
    have : 0<B := by omega
    dsimp [m]
    have := Nat.le_mul_of_pos_right (l.sum+1) this
    omega
  have hdiv : B ∣ m := dvd_mul_left _ _
  have hg := Nat.le_of_dvd (show 0<Nat.gcd m B from Nat.gcd_pos_of_pos_left B (by omega))
    (Nat.dvd_gcd hdiv (dvd_refl B))
  exact ⟨m,by
    change 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m B
    refine ⟨by omega,fun hm => ?_,by omega⟩
    have := List.le_sum_of_mem hm
    omega⟩

private theorem step_spec_of_ne {n : ℕ}
    (hx : 0 < a (n+1)) (hy : 0 < a n) (hne : a (n+1)≠a n) :
    0 < a (n+2) ∧ a (n+2)∉pre (n+2) ∧
      1 < Nat.gcd (a (n+2)) ((a (n+1)+a n)*Nat.dist (a (n+1)) (a n)) := by
  rw [a_recurrence n]
  exact Nat.sInf_mem (admissible_nonempty hx hy hne)

theorem pos_fresh (n : ℕ) : 0 < a n ∧ a n∉pre n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _|n
    · simp [first_value,pre]
    rcases n with _|n
    · simp [second_value,pre,next]
    · have h₀ := ih n (by omega)
      have h₁ := ih (n+1) (by omega)
      have hne : a (n+1)≠a n := by
        intro h
        exact h₁.2 ((mem_pre _ _).mpr ⟨n,by omega,h.symm⟩)
      have hs := step_spec_of_ne h₁.1 h₀.1 hne
      exact ⟨hs.1,hs.2.1⟩

theorem sequence_injective : Function.Injective a := by
  intro i j h
  rcases lt_trichotomy i j with hij|hij|hij
  · exact ((pos_fresh j).2 ((mem_pre _ _).mpr ⟨i,hij,h⟩)).elim
  · exact hij
  · exact ((pos_fresh i).2 ((mem_pre _ _).mpr ⟨j,hij,h.symm⟩)).elim

private theorem step_gcd (n : ℕ) :
    1 < Nat.gcd (a (n+2)) ((a (n+1)+a n)*Nat.dist (a (n+1)) (a n)) :=
  (step_spec_of_ne (pos_fresh (n+1)).1 (pos_fresh n).1
    (fun h => by have := sequence_injective h; omega)).2.2

private theorem step_le {n m : ℕ} (hm : 0 < m) (hf : m ∉ pre (n+2))
    (hg : 1 < Nat.gcd m ((a (n+1)+a n)*Nat.dist (a (n+1)) (a n))) :
    a (n+2) ≤ m := by
  rw [a_recurrence n]
  apply Nat.sInf_le
  exact ⟨hm,hf,hg⟩

/-- A prime is active exactly when the preceding two terms have the same
square modulo that prime. This equivalence holds for any natural modulus. -/
theorem dvd_trigger_iff (p x y : ℕ) :
    p ∣ (x+y)*Nat.dist x y ↔ x^2 ≡ y^2 [MOD p] := by
  rcases le_total x y with h|h
  · rw [Nat.dist_eq_sub_of_le h,add_comm x y,←Nat.pow_two_sub_pow_two]
    exact (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left h 2)).symm
  · rw [Nat.dist_eq_sub_of_le_right h,←Nat.pow_two_sub_pow_two]
    exact (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left h 2)).symm.trans Nat.ModEq.comm

/-- If a prime is active arbitrarily late, every positive multiple of
that prime eventually occurs. -/
theorem multiples_of_recurrent_prime {p : ℕ} (hp : p.Prime)
    (recurrent : ∀ N : ℕ, ∃ n ≥ N, (a (n+1))^2 ≡ (a n)^2 [MOD p])
    {m : ℕ} (hm : 0 < m) (hd : p ∣ m) : ∃ n, a n=m := by
  by_contra absent
  let B := Finset.Icc 1 m
  have hf (n : ℕ) : m ∉ pre n := fun h =>
    let ⟨k,_,hk⟩ := (mem_pre _ _).mp h
    absent ⟨k,hk⟩
  classical
  let finite := B.filter (fun m => ∃ n, a n=m)
  have h_index (v : ℕ) (hv : v∈finite) : ∃ n, a n=v := (Finset.mem_filter.mp hv).2
  let index (v : ℕ) := if hv : v∈finite then Classical.choose (h_index v hv) else 0
  let N := (finite.image index).sup id + 1
  obtain ⟨n,hn,hs⟩ := recurrent N
  have hg : 1 < Nat.gcd m ((a (n+1)+a n)*Nat.dist (a (n+1)) (a n)) :=
    lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm)
      (Nat.dvd_gcd hd ((dvd_trigger_iff _ _ _).mpr hs)))
  have hle := step_le hm (hf _) hg
  have h_mem : a (n+2)∈finite :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(pos_fresh _).1,hle⟩,⟨n+2,rfl⟩⟩
  have h_index' : a (index (a (n+2)))=a (n+2) := by
    simp only [index,dif_pos h_mem]
    exact Classical.choose_spec (h_index _ h_mem)
  have he := sequence_injective h_index'
  have hb : index (a (n+2)) ≤ (finite.image index).sup id :=
    Finset.le_sup (f:=id) (Finset.mem_image_of_mem index h_mem)
  dsimp [N] at hn
  omega

/-- If every positive power of a prime occurs, that prime is active
arbitrarily late. -/
theorem prime_recurrent_of_power_cover {p : ℕ} (hp : p.Prime)
    (cover : ∀ k : ℕ, 0 < k → ∃ n, a n=p^k) (N : ℕ) :
    ∃ n ≥ N, (a (n+1))^2 ≡ (a n)^2 [MOD p] := by
  let U := (pre (N+2)).sum
  have he : U+1 ≤ p^(U+1) := by
    have h₁ : ∀ k : ℕ, k ≤ p^k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]
        have := Nat.pow_pos hp.pos (n:=k)
        nlinarith [hp.two_le]
    exact h₁ _
  obtain ⟨j,hj⟩ := cover (U+1) (by omega)
  have hj' : N+2≤j := by
    by_contra hn
    have hm := (mem_pre (p^(U+1)) (N+2)).mpr ⟨j,by omega,hj⟩
    have : p^(U+1)≤U := List.le_sum_of_mem hm
    omega
  let n := j-2
  have hne : n+2=j := by dsimp [n]; omega
  have hg := step_gcd n
  rw [hne,hj] at hg
  have hcop : ¬(p^(U+1)).Coprime ((a (n+1)+a n)*Nat.dist (a (n+1)) (a n)) := by
    intro h
    exact (Nat.ne_of_gt hg) h
  obtain ⟨q,hq,hqp,hqd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
  have hr := hq.dvd_of_dvd_pow hqp
  have hqeq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hr
  exact ⟨n,by dsimp [n]; omega,(dvd_trigger_iff _ _ _).mp (hqeq ▸ hqd)⟩


/-- For a fixed prime, recurrence, coverage of its pure powers, and
coverage of all positive multiples give equivalent conditions. -/
theorem prime_recurrence_iff_powers {p : ℕ} (hp : p.Prime) :
    (∀ N : ℕ, ∃ n ≥ N, (a (n+1))^2 ≡ (a n)^2 [MOD p]) ↔
      ∀ k : ℕ, 0 < k → ∃ n, a n=p^k := by
  constructor
  · intro h k hk
    exact multiples_of_recurrent_prime hp h (pow_pos hp.pos _) (dvd_pow_self _ hk.ne')
  · exact prime_recurrent_of_power_cover hp

theorem prime_recurrence_iff_multiples {p : ℕ} (hp : p.Prime) :
    (∀ N : ℕ, ∃ n ≥ N, (a (n+1))^2 ≡ (a n)^2 [MOD p]) ↔
      ∀ m : ℕ, 0 < m → p ∣ m → ∃ n, a n=m := by
  constructor
  · intro h m hm hd
    exact multiples_of_recurrent_prime hp h hm hd
  · intro h
    apply prime_recurrent_of_power_cover hp
    intro k hk
    exact h _ (pow_pos hp.pos _) (dvd_pow_self _ hk.ne')

/-- The project conjecture is equivalent to arbitrarily late activations
for every prime. -/
theorem permutation_iff_prime_recurrence :
    (∀ n, 0 < a n) ∧ Function.Injective a ∧ (∀ m, 0 < m → ∃ n, a n=m) ↔
      ∀ p : ℕ, p.Prime → ∀ N : ℕ, ∃ n ≥ N, (a (n+1))^2 ≡ (a n)^2 [MOD p] := by
  constructor
  · intro h p hp
    exact prime_recurrent_of_power_cover hp (fun k _ => h.2.2 (p^k) (pow_pos hp.pos _))
  · intro h
    refine ⟨fun n => (pos_fresh n).1,sequence_injective,?_⟩
    intro m hm
    by_cases h₁ : m=1
    · exact ⟨0,first_value.trans h₁.symm⟩
    · obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h₁
      exact multiples_of_recurrent_prime hp (h p hp) hm hd


private theorem squares_mod_two (x y : ℕ) :
    x^2 ≡ y^2 [MOD 2] ↔ x%2=y%2 := by
  change x^2%2=y^2%2 ↔ _
  rw [Nat.pow_mod x,Nat.pow_mod y]
  have hx : x%2=0 ∨ x%2=1 := by omega
  have hy : y%2=0 ∨ y%2=1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx,hy]

private theorem squares_mod_three (x y : ℕ) :
    x^2 ≡ y^2 [MOD 3] ↔ (3 ∣ x ↔ 3 ∣ y) := by
  change x^2%3=y^2%3 ↔ _
  rw [Nat.pow_mod x,Nat.pow_mod y,Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero]
  have hx : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  have hy : y%3=0 ∨ y%3=1 ∨ y%3=2 := by omega
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> norm_num [hx,hy]

/-- At arbitrarily late adjacent pairs, both terms have the same parity. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, a (n+1)%2=a n%2

/-- At arbitrarily late adjacent pairs, either both terms are divisible
by three or neither is divisible by three. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, (3 ∣ a (n+1) ↔ 3 ∣ a n)

/-- At every prime at least five, arbitrarily late adjacent pairs have
equal squares modulo that prime. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 5≤p → ∀ N : ℕ, ∃ n ≥ N, (a (n+1))^2 ≡ (a n)^2 [MOD p]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a353006.main := by
  intro h₂ h₃ h₅
  apply permutation_iff_prime_recurrence.mpr
  intro p hp N
  by_cases hp₂ : p=2
  · subst p
    obtain ⟨n,hn,hh⟩ := h₂ N
    exact ⟨n,hn,(squares_mod_two _ _).mpr hh⟩
  by_cases hp₃ : p=3
  · subst p
    obtain ⟨n,hn,hh⟩ := h₃ N
    exact ⟨n,hn,(squares_mod_three _ _).mpr hh⟩
  apply h₅ p hp _ N
  have h₄ : p≠4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
  have := hp.two_le
  omega

end OMA.R_oeis_a353006_R1

