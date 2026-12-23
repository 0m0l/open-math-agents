import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1

-- Reduction oeis-a322051.R1.H1.R1.H1.R1.H1.R1 of step oeis-a322051.R1.H1.R1.H1.R1.H1
-- Credit: @a458312
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/334536
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/342819

/-!
# A single breach of a strip would have positive lower density on a fixed line

Time t counts updates since the seed. For each fixed d it suffices to find
arbitrarily large dyadic t with o(t) births along x = 2t-d, and likewise
along x+y = 3t-d. The good subsequences may depend on d and need not agree
for the two families. In particular no estimate uniform in d is needed.

H3 is the geometric ingredient, inspired by @egil10's sector-copy theorem.
One child is the usual translation. In the lower half of the sector a second
child comes from reflection in the horizontal axis, preserving 2t-x. In the
upper half a second child comes from interchanging coordinates, preserving
3t-x-y. In each half the two images are disjoint at every doubling.
-/

namespace OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1
open OMA.S_oeis_a322051

/-- Zero lower density along each fixed vertical line in the moving frame. -/
def H1 : Prop :=
  ∀ d : ℤ, ∀ C N : ℕ, ∃ n ≥ N,
    C * ((gen (2^n) \ gen (2^n-1)).filter
      (fun p => p.1 + d = 2 * (2:ℤ)^n)).card < 2^n

/-- Independent zero lower density along each fixed diagonal line. -/
def H2 : Prop :=
  ∀ d : ℤ, ∀ C N : ℕ, ∃ n ≥ N,
    C * ((gen (2^n) \ gen (2^n-1)).filter
      (fun p => p.1 + p.2 + d = 3 * (2:ℤ)^n)).card < 2^n

/-- A forward copy and the appropriate reflected copy of each dyadic birth. -/
def H3 : Prop :=
  ∀ n : ℕ, ∀ p ∈ gen (2^n) \ gen (2^n-1), 0 < p.2 → p.2 < p.1 →
    (2 * (2:ℤ)^n + p.1, (2:ℤ)^n + p.2) ∈ gen (2^(n+1)) \ gen (2^(n+1)-1) ∧
    (2*p.2 ≤ p.1 → p.2 < (2:ℤ)^n →
      (2 * (2:ℤ)^n + p.1, (2:ℤ)^n - p.2) ∈ gen (2^(n+1)) \ gen (2^(n+1)-1)) ∧
    (p.1 < 2*p.2 → p.1-p.2 < (2:ℤ)^n →
      (2 * (2:ℤ)^n + p.2, (2:ℤ)^n + p.1) ∈ gen (2^(n+1)) \ gen (2^(n+1)-1))

lemma amplify (n : ℕ) (Q : ℕ → ℤ × ℤ → Prop) (f g : ℕ → ℤ × ℤ → ℤ × ℤ)
    (seed : ∃ p, Q n p)
    (step : ∀ i p, Q i p → Q (i+1) (f i p) ∧ Q (i+1) (g i p))
    (hf : ∀ i, Function.Injective (f i)) (hg : ∀ i, Function.Injective (g i))
    (sep : ∀ i p q, Q i p → Q i q → f i p ≠ g i q)
    (k : ℕ) (hk : n ≤ k) :
    ∃ U : Finset (ℤ × ℤ), 2^k ≤ 2^n * U.card ∧ ∀ p ∈ U, Q k p := by
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨p,hp⟩ := seed
    exact ⟨{p}, by simp, by simpa using hp⟩
  | succ i _ ih =>
    obtain ⟨U,hu,hq⟩ := ih
    have dis : Disjoint (U.image (f i)) (U.image (g i)) := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨p,hp,ep⟩ := Finset.mem_image.mp hz
      obtain ⟨q,hq',eq⟩ := Finset.mem_image.mp hz'
      exact sep i p q (hq p hp) (hq q hq') (ep.trans eq.symm)
    refine ⟨U.image (f i) ∪ U.image (g i), ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injective U (hf i),
        Finset.card_image_of_injective U (hg i), mul_add, pow_succ]
      omega
    · intro z hz
      rcases Finset.mem_union.mp hz with hl|hr
      · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hl
        exact (step i p (hq p hp)).1
      · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hr
        exact (step i p (hq p hp)).2

lemma vertical (h : H3) (n : ℕ) (p : ℤ × ℤ) (hp : p ∈ gen (2^n) \ gen (2^n-1))
    (hy : 0 < p.2) (ha : 2*p.2 ≤ p.1) (hs : p.2 < (2:ℤ)^n) :
    ∃ d : ℤ, ∀ k ≥ n, 2^k ≤ 2^n * ((gen (2^k) \ gen (2^k-1)).filter
      (fun z => z.1 + d = 2 * (2:ℤ)^k)).card := by
  let d := 2 * (2:ℤ)^n - p.1
  let Q : ℕ → ℤ × ℤ → Prop := fun i z =>
    z ∈ gen (2^i) \ gen (2^i-1) ∧ 0 < z.2 ∧ 2*z.2 ≤ z.1 ∧ z.2 < (2:ℤ)^i ∧
    z.1 + d = 2 * (2:ℤ)^i
  let f : ℕ → ℤ × ℤ → ℤ × ℤ := fun i z => (2 * (2:ℤ)^i + z.1, (2:ℤ)^i + z.2)
  let g : ℕ → ℤ × ℤ → ℤ × ℤ := fun i z => (2 * (2:ℤ)^i + z.1, (2:ℤ)^i - z.2)
  refine ⟨d, ?_⟩
  intro k hk
  obtain ⟨U,hu,hq⟩ := amplify n Q f g ⟨p,hp,hy,ha,hs,by unfold d; omega⟩
    (by
      rintro i z ⟨hz,hy',ha',hs',he⟩
      have hh := h i z hz hy' (by omega)
      refine ⟨⟨hh.1,?_⟩,⟨hh.2.1 ha' hs',?_⟩⟩ <;> simp only [f,g,pow_succ] <;> omega)
    (by intro i u v e; simp only [f, Prod.mk.injEq] at e; exact Prod.ext (by omega) (by omega))
    (by intro i u v e; simp only [g, Prod.mk.injEq] at e; exact Prod.ext (by omega) (by omega))
    (by
      intro i u v pu pv e
      simp only [Q,f,g,Prod.mk.injEq] at pu pv e
      omega) k hk
  refine hu.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro z hz
  obtain ⟨m,_,_,_,e⟩ := hq z hz
  exact Finset.mem_filter.mpr ⟨m,e⟩

lemma diagonal (h : H3) (n : ℕ) (p : ℤ × ℤ) (hp : p ∈ gen (2^n) \ gen (2^n-1))
    (hx : p.2 < p.1) (ha : p.1 < 2*p.2) (hs : p.1-p.2 < (2:ℤ)^n) :
    ∃ d : ℤ, ∀ k ≥ n, 2^k ≤ 2^n * ((gen (2^k) \ gen (2^k-1)).filter
      (fun z => z.1 + z.2 + d = 3 * (2:ℤ)^k)).card := by
  let d := 3 * (2:ℤ)^n - p.1 - p.2
  let Q : ℕ → ℤ × ℤ → Prop := fun i z =>
    z ∈ gen (2^i) \ gen (2^i-1) ∧ z.2 < z.1 ∧ z.1 < 2*z.2 ∧ z.1-z.2 < (2:ℤ)^i ∧
    z.1 + z.2 + d = 3 * (2:ℤ)^i
  let f : ℕ → ℤ × ℤ → ℤ × ℤ := fun i z => (2 * (2:ℤ)^i + z.1, (2:ℤ)^i + z.2)
  let g : ℕ → ℤ × ℤ → ℤ × ℤ := fun i z => (2 * (2:ℤ)^i + z.2, (2:ℤ)^i + z.1)
  refine ⟨d,?_⟩
  intro k hk
  obtain ⟨U,hu,hq⟩ := amplify n Q f g ⟨p,hp,hx,ha,hs,by unfold d; omega⟩
    (by
      rintro i z ⟨hz,hx',ha',hs',he⟩
      have hh := h i z hz (by omega) hx'
      refine ⟨⟨hh.1,?_⟩,⟨hh.2.2 ha' hs',?_⟩⟩ <;> simp only [f,g,pow_succ] <;> omega)
    (by intro i u v e; simp only [f, Prod.mk.injEq] at e; exact Prod.ext (by omega) (by omega))
    (by intro i u v e; simp only [g, Prod.mk.injEq] at e; exact Prod.ext (by omega) (by omega))
    (by
      intro i u v pu pv e
      simp only [Q,f,g,Prod.mk.injEq] at pu pv e
      omega) k hk
  refine hu.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro z hz
  obtain ⟨m,_,_,_,e⟩ := hq z hz
  exact Finset.mem_filter.mpr ⟨m,e⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a322051_R1_H1_R1_H1_R1.H1 := by
  intro v d h n p hp hy hx
  have pos : 0 < (2:ℤ)^n := by positivity
  by_contra fail
  rcases le_or_gt (2*p.2) p.1 with low|high
  · obtain ⟨r,bound⟩ := vertical h (n+1) p hp hy low (by rw [pow_succ]; omega)
    obtain ⟨k,hk,hbad⟩ := v r (2^(n+1)) (n+1)
    exact (not_lt.mpr (bound k hk)) hbad
  · obtain ⟨r,bound⟩ := diagonal h (n+1) p hp hx high (by rw [pow_succ]; omega)
    obtain ⟨k,hk,hbad⟩ := d r (2^(n+1)) (n+1)
    exact (not_lt.mpr (bound k hk)) hbad

end OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1
