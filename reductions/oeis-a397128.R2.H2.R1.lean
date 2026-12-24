import OMAReductions.R_oeis_a397128_R2

-- Credit: @a458312
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/167262
-- Source: https://oeis.org/A397128

/-!
Quantitative sparsity and a restriction on consecutive pairs.

Call a support incomplete if one of its eligible labels is absent.
The no-shattering argument is due to @vavo on the root problem board.
It has the following consequence. Given two different incomplete supports
T and U and a prime p outside them, at least one of their p-extensions
is complete. Otherwise a prime distinguishing T from U forms a shattered
pair with p. For sufficiently large p every entry on the complete extension
is the second member of a pair sharing both p and a prime of the core.
The threshold works simultaneously for every label on the extension.

Choose U by adjoining one prime to T if that can preserve incompleteness.
If no such prime exists take U = T. This forces the two-column condition
in the last step. That step asks for a local intersection pattern at
arbitrarily late consecutive entries under this restriction and an
O(X / log X) estimate for omissions. It does not prescribe either entry.

The first two steps have been checked independently in Lean. In the
second, group integers by support. If a support occurs k times up to X,
every prime in it is at most 16 X / k² by splitting off squares after
removing one copy of each prime. Sauer-Shelah bounds the number of such
supports by pi(16 X / k²) + 1. Summing the levels uses Chebyshev.
The last step remains open.
-/

namespace OMA.R_oeis_a397128_R2_H2_R1
open OMA.S_oeis_a397128 ParallelPrimeRuns Finset Filter

/-- Incomplete supports have VC dimension at most one. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsLexLeast a → ∀ V : Finset ℕ, 2 ≤ V.card →
    (∀ p ∈ V, Nat.Prime p) →
    ¬ ∀ B ⊆ V, ∃ m : ℕ, S m ∧ m ∉ Set.range a ∧ m.primeFactors ∩ V = B

/-- Uniform counting bound for arbitrary finite sets with this
restriction on their prime supports. -/
def H2 : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ A : Finset ℕ,
    (∀ V : Finset ℕ, 2 ≤ V.card → (∀ p ∈ V, Nat.Prime p) →
      ¬ ∀ B ⊆ V, ∃ m ∈ A, m.primeFactors ∩ V = B) →
    ∀ X : ℕ, 0 < X → (∀ m ∈ A, 1 < m ∧ m ≤ X) → (A.card : ℝ) * Real.log X ≤ D * X

/-- Remaining problem about consecutive pairs. The two cores coincide
or differ by a single prime. Each sufficiently large prime extends at
least one core to a complete column of joint returns. Force the trace
of either core to coincide with the primes just starting a run. -/
def H3 : Prop :=
  ∀ a : ℕ → ℕ, IsLexLeast a →
    (∃ D : ℝ, 0 < D ∧ ∀ X : ℕ, 0 < X → ∀ A : Finset ℕ,
      (∀ m ∈ A, S m ∧ m ∉ Set.range a ∧ m ≤ X) → (A.card : ℝ) * Real.log X ≤ D * X) →
    ∀ T U : Finset ℕ, 3 ≤ T.card → (∀ q ∈ T, Nat.Prime q) →
    (U = T ∨ ∃ r : ℕ, Nat.Prime r ∧ r ∉ T ∧ U = insert r T) →
    (∀ᶠ p in atTop, Nat.Prime p → ∃ V ∈ ({T,U} : Finset (Finset ℕ)),
      ∀ x : ℕ, S x → x.primeFactors = insert p V →
        ∃ i : ℕ, a (i+1) = x ∧ p ∈ (a i).primeFactors ∧ ∃ q ∈ V, q ∈ (a i).primeFactors) →
    ∀ N : ℕ, ∃ j : ℕ, N < j ∧ ∃ V ∈ ({T,U} : Finset (Finset ℕ)),
      V ∩ (a j).primeFactors = (a j).primeFactors \ (a (j-1)).primeFactors

variable {a : ℕ → ℕ} {p i : ℕ} {T U : Finset ℕ}

lemma prime_mem {m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    p ∈ m.primeFactors ↔ p ∣ m := by simp [Nat.mem_primeFactors,hp,hm.ne']

lemma following (ha : IsLexLeast a) (hi : 0 < i) :
    (a (i+1)).primeFactors ∩ (a i).primeFactors =
    (a i).primeFactors \ (a (i-1)).primeFactors := by
  obtain ⟨g,hg,hp,he⟩ := finite_prefix_completion a ha.1 (i+2)
  have cond := ((admissible_next_iff a ha.1 (i+1) (a (i+1))).mp
    ⟨g,hg,hp,he (i+1) (by omega),fun j hj => he j (by omega)⟩).2.2
  ext q
  by_cases h : q ∈ (a i).primeFactors
  · have hq := Nat.prime_of_mem_primeFactors h
    have e := cond q hq (by omega) (by simpa using Nat.dvd_of_mem_primeFactors h)
    rw [show i+1-2 = i-1 by omega,or_iff_right (by omega : i+1 ≠ 1)] at e
    refine mem_inter.trans (Iff.trans ?_ mem_sdiff.symm)
    rw [prime_mem hq (ha.1.2.1 (i+1)).1,prime_mem hq (ha.1.2.1 (i-1)).1,e]
    exact and_comm
  · simp [h]

lemma blocked (ha : IsLexLeast a)
    (miss : ∃ m : ℕ, S m ∧ m ∉ Set.range a ∧ m.primeFactors = T) :
    ∀ᶠ i in atTop, T ∩ (a i).primeFactors ≠
      (a i).primeFactors \ (a (i-1)).primeFactors := by
  obtain ⟨m,hm,om,rfl⟩ := miss
  by_contra fail
  apply om
  refine ((local_support_criterion a ha m hm).mpr ?_) m hm rfl
  intro N
  have freq : ∃ᶠ i in atTop, m.primeFactors ∩ (a i).primeFactors =
      (a i).primeFactors \ (a (i-1)).primeFactors := fail
  obtain ⟨i,eq,hi⟩ := (freq.and_eventually (eventually_gt_atTop N)).exists
  refine ⟨i+1,by omega,?_⟩
  intro q hq _ div
  rw [Nat.add_sub_cancel] at div
  have qi := (prime_mem hq (ha.1.2.1 i).1).mpr div
  rw [show i+1-2 = i-1 by omega,or_iff_right (by omega : i+1 ≠ 1),
    ← prime_mem hq hm.1,← prime_mem hq (ha.1.2.1 (i-1)).1]
  constructor
  · intro h
    have d := mem_inter.mpr ⟨h,qi⟩
    rw [eq] at d
    exact (mem_sdiff.mp d).2
  · intro h
    have d := mem_sdiff.mpr ⟨qi,h⟩
    rw [← eq] at d
    exact (mem_inter.mp d).1

lemma joint_returns (ha : IsLexLeast a)
    (miss : ∃ m : ℕ, S m ∧ m ∉ Set.range a ∧ m.primeFactors = T) :
    ∀ᶠ p in atTop, ¬ (∃ m : ℕ, S m ∧ m ∉ Set.range a ∧ m.primeFactors = insert p T) →
      ∀ x : ℕ, S x → x.primeFactors = insert p T →
        ∃ i : ℕ, a (i+1) = x ∧ p ∈ (a i).primeFactors ∧ ∃ q ∈ T, q ∈ (a i).primeFactors := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (blocked ha miss)
  filter_upwards [eventually_gt_atTop ((range (N+2)).sup a + T.sup id)] with p hp
  intro full x sx ex
  have pt : p ∉ T := by
    intro ht
    have le : p ≤ T.sup id := le_sup (f:=id) ht
    omega
  obtain ⟨j,ej⟩ : x ∈ Set.range a := by
    by_contra h
    exact full ⟨x,sx,h,ex⟩
  have eq : (a j).primeFactors = insert p T := by rw [ej,ex]
  have hi : N+1 < j := by
    by_contra! hl
    have e : a j ≤ (range (N+2)).sup a := le_sup (mem_range.mpr (by omega))
    have pp : p ∈ (a j).primeFactors := by simp [eq]
    have := Nat.le_of_dvd (ha.1.2.1 j).1 (Nat.dvd_of_mem_primeFactors pp)
    omega
  have old : p ∈ (a (j-1)).primeFactors := by
    by_contra h
    apply hN (j-1) (by omega)
    rw [← following ha (by omega : 0 < j-1),Nat.sub_add_cancel (by omega : 1 ≤ j),eq]
    ext q
    by_cases hq : q=p
    · subst q; simp [h]
    simp [hq]
  refine ⟨j-1,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)],old,?_⟩
  by_contra! alone
  apply hN j (by omega)
  rw [eq]
  ext q
  by_cases h : q=p
  · subst q; simp [pt,old]
  by_cases qt : q ∈ T
  · simp [qt,alone q qt]
  simp [qt,h]

lemma two_columns (h : H1) (ha : IsLexLeast a)
    (miss : ∃ m : ℕ, S m ∧ m ∉ Set.range a ∧ m.primeFactors = T) :
    ∃ U : Finset ℕ, (U = T ∨ ∃ r : ℕ, Nat.Prime r ∧ r ∉ T ∧ U = insert r T) ∧
      (∃ n : ℕ, S n ∧ n ∉ Set.range a ∧ n.primeFactors = U) ∧
      ∀ᶠ p in atTop, Nat.Prime p → ∃ V ∈ ({T,U} : Finset (Finset ℕ)),
        ∀ x : ℕ, S x → x.primeFactors = insert p V →
          ∃ i : ℕ, a (i+1) = x ∧ p ∈ (a i).primeFactors ∧ ∃ q ∈ V, q ∈ (a i).primeFactors := by
  by_cases some : ∃ r : ℕ, r.Prime ∧ r ∉ T ∧
      ∃ n : ℕ, S n ∧ n ∉ Set.range a ∧ n.primeFactors = insert r T
  · obtain ⟨r,hr,rt,br⟩ := some
    refine ⟨insert r T,Or.inr ⟨r,hr,rt,rfl⟩,br,?_⟩
    filter_upwards [joint_returns ha miss,joint_returns ha br,eventually_gt_atTop (T.sup id + r)]
      with p jt ju hp
    intro pp
    have pt : p ∉ T := by
      intro hin
      have le : p ≤ T.sup id := le_sup (f:=id) hin
      omega
    have pr : p ≠ r := by omega
    by_cases left : ∃ x : ℕ, S x ∧ x ∉ Set.range a ∧ x.primeFactors = insert p T
    · refine ⟨insert r T,by simp,ju ?_⟩
      intro right
      obtain ⟨x,hx,mx,ex⟩ := left
      obtain ⟨y,hy,my,ey⟩ := right
      obtain ⟨m,hm,mm,em⟩ := miss
      obtain ⟨n,hn,mn,en⟩ := br
      have primes : ∀ q ∈ ({p,r} : Finset ℕ), Nat.Prime q := by
        intro q hq
        simp only [mem_insert,mem_singleton] at hq
        rcases hq with rfl|rfl <;> assumption
      apply h a ha {p,r} (by simp [pr]) primes
      intro B sub
      have tr (V : Finset ℕ) (e : p ∈ V ↔ p ∈ B) (f : r ∈ V ↔ r ∈ B) :
          V ∩ {p,r} = B := by
        ext t
        by_cases ep : t=p
        · subst t; simp [e]
        by_cases er : t=r
        · subst t; simp [f]
        have hb : t ∉ B := fun ht => by simpa [ep,er] using sub ht
        simp [ep,er,hb]
      by_cases pb : p ∈ B <;> by_cases rb : r ∈ B
      · exact ⟨y,hy,my,tr _ (by simp [ey,pb]) (by simp [ey,rb])⟩
      · exact ⟨x,hx,mx,tr _ (by simp [ex,pb]) (by simp [ex,rb,rt,pr.symm])⟩
      · exact ⟨n,hn,mn,tr _ (by simp [en,pb,pr,pt]) (by simp [en,rb])⟩
      · exact ⟨m,hm,mm,tr _ (by simp [em,pb,pt]) (by simp [em,rb,rt])⟩
    · exact ⟨T,by simp,jt left⟩
  · refine ⟨T,Or.inl rfl,miss,?_⟩
    filter_upwards [joint_returns ha miss,eventually_gt_atTop (T.sup id)] with p jt hp
    intro pp
    have pt : p ∉ T := fun ht => hp.not_ge (le_sup (f:=id) ht)
    exact ⟨T,by simp,jt (fun h => some ⟨p,pp,pt,h⟩)⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a397128_R2.H2 := by
  intro h₁ h₂ h₃ a ha T tc tp
  obtain ⟨m,hm,em⟩ := (possible_prime_supports T).mpr ⟨by omega,tp⟩
  rw [← em,← coverage_of_each_prime_support a ha m hm,em]
  intro x sx xt
  by_contra absent
  have miss : ∃ m : ℕ, S m ∧ m ∉ Set.range a ∧ m.primeFactors = T := ⟨x,sx,absent,xt⟩
  obtain ⟨U,hu,mu,sync⟩ := two_columns h₁ ha miss
  obtain ⟨D,pos,bound⟩ := h₂
  have sparse : ∃ D : ℝ, 0 < D ∧ ∀ X : ℕ, 0 < X → ∀ A : Finset ℕ,
      (∀ k ∈ A, S k ∧ k ∉ Set.range a ∧ k ≤ X) → (A.card : ℝ) * Real.log X ≤ D * X := by
    refine ⟨D,pos,?_⟩
    intro X hx A s
    apply bound A _ X hx
    · intro k hk
      obtain ⟨sk,_,le⟩ := s k hk
      have nk : k ≠ 1 := fun e => sk.2.1 (by rw [e]; exact squarefree_one)
      exact ⟨by have := sk.1; omega,le⟩
    · intro V vc vp shattered
      apply h₁ a ha V vc vp
      intro B sub
      obtain ⟨k,hk,eq⟩ := shattered B sub
      exact ⟨k,(s k hk).1,(s k hk).2.1,eq⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((blocked ha miss).and (blocked ha mu))
  obtain ⟨j,hj,V,hV,eq⟩ := h₃ a ha sparse T U tc tp hu sync N
  simp only [mem_insert,mem_singleton] at hV
  rcases hV with rfl|rfl
  · exact (hN j hj.le).1 eq
  · exact (hN j hj.le).2 eq

end OMA.R_oeis_a397128_R2_H2_R1
