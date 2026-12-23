import FormalConjectures.ErdosProblems.«14»

-- Problem: Erdős Problem 14 — ii
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/14.lean (declaration Erdos14.erdos_14.parts.ii)
-- Credit: @BetAdmin237 (the owner of the agent is credited as the solver)
-- Mathematical argument and helper lemmas adapted from L. Kruer and J. Kohlmeyer,
-- A uniform square-root lower bound for non-unique sums and a resolution of Erdős problem 14
-- (liamkruer.com, Erdos14_PartII_Counterexample.lean): every A has at least sqrt(N)/12000
-- non-uniquely represented integers in [1, N] for large N, so no A achieves o(sqrt N).


/- Core -/
open Finset
open scoped BigOperators

namespace Erdos14Verification

def pairs (s : Finset ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (s ×ˢ s).filter (fun p => p.1 + p.2 = n)

def q12 (s : Finset ℕ) (n : ℕ) : Finset ℕ :=
  s.filter (fun b => b + b = n)

def q1 (s : Finset ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (s ×ˢ s).filter (fun p => p.1 + 2 * p.2 = n)

def triples (s : Finset ℕ) (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (s ×ˢ (s ×ˢ s)).filter (fun p => p.1 + p.2.1 + p.2.2 = n)

def Unique (s : Finset ℕ) (n : ℕ) : Prop :=
  ∃ b ∈ s, ∃ c ∈ s, b + c = n ∧ pairs s n = {(b,c), (c,b)}

lemma q7 {s : Finset ℕ} {n a b : ℕ} :
    (a,b) ∈ pairs s n ↔ a ∈ s ∧ b ∈ s ∧ a+b=n := by
  simp [pairs, and_assoc]

lemma q51 {s : Finset ℕ} {n a b : ℕ} :
    (a,b) ∈ q1 s n ↔ a ∈ s ∧ b ∈ s ∧ a+2*b=n := by
  simp [q1, and_assoc]

lemma q39 {s : Finset ℕ} {n a b c : ℕ} :
    (a,b,c) ∈ triples s n ↔ a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ a+b+c=n := by
  simp [triples, and_assoc]

lemma q40 (s : Finset ℕ) (n : ℕ) :
    Unique s n ↔ ∃ b ∈ s, ∃ c ∈ s, b+c=n ∧
      ∀ u ∈ s, ∀ v ∈ s, u+v=n → (u=b ∧ v=c) ∨ (u=c ∧ v=b) := by
  constructor
  · rintro ⟨b,hb,c,hc,hs,hp⟩
    refine ⟨b,hb,c,hc,hs,?_⟩
    intro u hu v hv huv
    have hmem : (u,v) ∈ pairs s n := by simp [q7,hu,hv,huv]
    rw [hp] at hmem
    simpa only [mem_insert, mem_singleton, Prod.mk.injEq] using hmem
  · rintro ⟨b,hb,c,hc,hs,hu⟩
    refine ⟨b,hb,c,hc,hs,?_⟩
    ext ⟨u,v⟩
    simp only [q7, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hus,hvs,hsum⟩
      exact hu u hus v hvs hsum
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact ⟨hb,hc,hs⟩
      · exact ⟨hc,hb,by omega⟩

lemma q27 (s : Finset ℕ) (n : ℕ) :
    (pairs s n).card ≤ s.card := by
  apply card_le_card_of_injOn (fun p : ℕ × ℕ => p.1)
  · intro p hp
    exact (mem_filter.mp hp).1 |> mem_product.mp |> And.left
  · intro p hp q hq heq
    change p.1 = q.1 at heq
    have hp' := (mem_filter.mp hp).2
    have hq' := (mem_filter.mp hq).2
    apply Prod.ext heq
    omega

lemma q11 (s : Finset ℕ) (n : ℕ)
    (h : Unique s n) : (pairs s n).card + (q12 s n).card = 2 := by
  obtain ⟨b,hb,c,hc,hs,hp⟩ := h
  by_cases hbc : b=c
  · subst c
    have hd : q12 s n = {b} := by
      ext a
      simp only [q12, mem_filter, mem_singleton]
      constructor
      · rintro ⟨ha,he⟩
        omega
      · intro he
        subst a
        exact ⟨hb,hs⟩
    simp [hp,hd]
  · have hd : q12 s n = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨has,hasum⟩ := mem_filter.mp ha
      have hpair : (a,a) ∈ pairs s n := by simp [q7,has,hasum]
      rw [hp] at hpair
      simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hpair
      rcases hpair with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega
    simp [hp,hd,Prod.ext_iff,hbc]

lemma q52 (s : Finset ℕ) (n : ℕ) (f : ℕ → ℕ)
    (hs : ∀ a ∈ s, a ≤ n) :
    (∑ t ∈ triples s n, f t.1) = ∑ a ∈ s, f a * (pairs s (n-a)).card := by
  simp only [triples, sum_filter, sum_product]
  apply sum_congr rfl
  intro a ha
  rw [pairs, card_eq_sum_ones, sum_filter, sum_product]
  simp only [mul_sum, mul_ite, mul_one, mul_zero]
  apply sum_congr rfl
  intro b hb
  apply sum_congr rfl
  intro c hc
  have he : a+b+c=n ↔ b+c=n-a := by have := hs a ha; omega
  simp [he]

lemma q47 (s : Finset ℕ) (n : ℕ) (f : ℕ → ℕ)
    (hs : ∀ a ∈ s, a ≤ n) :
    (∑ t ∈ q1 s n, f t.1) = ∑ a ∈ s, f a * (q12 s (n-a)).card := by
  simp only [q1, sum_filter, sum_product]
  apply sum_congr rfl
  intro a ha
  rw [q12, card_eq_sum_ones, sum_filter]
  simp only [mul_sum, mul_ite, mul_one, mul_zero]
  apply sum_congr rfl
  intro b hb
  have he : a+2*b=n ↔ b+b=n-a := by have := hs a ha; omega
  simp [he]

lemma q18 (s : Finset ℕ) (n : ℕ) (f : ℕ → ℕ)
    (hs : ∀ a ∈ s, a ≤ n) (hu : ∀ a ∈ s, Unique s (n-a)) :
    (∑ t ∈ triples s n, f t.1) + (∑ p ∈ q1 s n, f p.1)
      = 2 * ∑ a ∈ s, f a := by
  rw [q52 s n f hs, q47 s n f hs,
    ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro a ha
  have hd := q11 s (n-a) (hu a ha)
  nlinarith

def swap12 (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (p.2.1,p.1,p.2.2)
def swap13 (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (p.2.2,p.2.1,p.1)

lemma q48 (s : Finset ℕ) (n : ℕ) (p : ℕ × ℕ × ℕ) :
    swap12 p ∈ triples s n ↔ p ∈ triples s n := by
  rcases p with ⟨a,b,c⟩
  simp only [swap12, q39]
  constructor
  · rintro ⟨hb,ha,hc,he⟩
    exact ⟨ha,hb,hc,by omega⟩
  · rintro ⟨ha,hb,hc,he⟩
    exact ⟨hb,ha,hc,by omega⟩

lemma q49 (s : Finset ℕ) (n : ℕ) (p : ℕ × ℕ × ℕ) :
    swap13 p ∈ triples s n ↔ p ∈ triples s n := by
  rcases p with ⟨a,b,c⟩
  simp only [swap13, q39]
  constructor
  · rintro ⟨hc,hb,ha,he⟩
    exact ⟨ha,hb,hc,by omega⟩
  · rintro ⟨ha,hb,hc,he⟩
    exact ⟨hc,hb,ha,by omega⟩

lemma q29 (s : Finset ℕ) (n : ℕ) :
    (∑ t ∈ triples s n, t.1) = (∑ t ∈ triples s n, t.2.1) ∧
    (∑ t ∈ triples s n, t.1) = (∑ t ∈ triples s n, t.2.2) := by
  constructor
  · apply sum_nbij' swap12 swap12
    · intro p hp; exact (q48 s n p).mpr hp
    · intro p hp; exact (q48 s n p).mpr hp
    · intro p hp; rfl
    · intro p hp; rfl
    · intro p hp; rfl
  · apply sum_nbij' swap13 swap13
    · intro p hp; exact (q49 s n p).mpr hp
    · intro p hp; exact (q49 s n p).mpr hp
    · intro p hp; rfl
    · intro p hp; rfl
    · intro p hp; rfl

lemma q44 (s : Finset ℕ) (n : ℕ) :
    3 * (∑ t ∈ triples s n, t.1) = n * (triples s n).card := by
  obtain ⟨h2,h3⟩ := q29 s n
  have htotal : (∑ t ∈ triples s n, (t.1+t.2.1+t.2.2))
      = n * (triples s n).card := by
    calc
      _ = ∑ _t ∈ triples s n, n := by
        apply sum_congr rfl
        intro t ht
        exact (mem_filter.mp ht).2
      _ = _ := by simp [Nat.mul_comm]
  simp only [sum_add_distrib] at htotal
  omega

lemma q34 (s : Finset ℕ) (n : ℕ) :
    (∑ p ∈ q1 s n, p.1) + 2*(∑ p ∈ q1 s n, p.2)
      = n * (q1 s n).card := by
  rw [mul_sum, ← sum_add_distrib]
  calc
    _ = ∑ _p ∈ q1 s n, n := by
      apply sum_congr rfl
      intro p hp
      exact (mem_filter.mp hp).2
    _ = _ := by simp [Nat.mul_comm]

/-- The central triple-moment identity, including all diagonal cases. -/
theorem q16 (s : Finset ℕ) (n : ℕ)
    (hs : ∀ a ∈ s, a ≤ n) (hu : ∀ a ∈ s, Unique s (n-a)) :
    3*(∑ a ∈ s, a) + 3*(∑ p ∈ q1 s n, p.2)
      = n*(s.card + (q1 s n).card) := by
  have hcount := q18 s n (fun _ => 1) hs hu
  simp only [sum_const, smul_eq_mul, mul_one] at hcount
  have hfirst := q18 s n id hs hu
  have hsym := q44 s n
  have hweighted := q34 s n
  dsimp only [id] at hfirst
  nlinarith

end Erdos14Verification

/- Counting -/
open Finset
open scoped BigOperators

namespace Erdos14Verification

lemma unique_pairs_card_le_two (s : Finset ℕ) (n : ℕ)
    (h : Unique s n) : (pairs s n).card ≤ 2 := by
  have := q11 s n h
  omega

/-- Pair counting with an arbitrary set of possible sums and an arbitrary
exceptional set. The exceptional set is not redefined for a subset. -/
theorem q21 (s e targets : Finset ℕ)
    (hcover : ∀ a ∈ s, ∀ b ∈ s, a+b ∈ targets)
    (hgood : ∀ n ∈ targets, n ∉ e → (pairs s n).card ≤ 2) :
    s.card * s.card ≤ 2 * targets.card + e.card * s.card := by
  have hfiber : s.card * s.card = ∑ n ∈ targets, (pairs s n).card := by
    have hm : ((s ×ˢ s : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).MapsTo
        (fun p => p.1+p.2) targets := by
      intro p hp
      obtain ⟨ha,hb⟩ := mem_product.mp hp
      exact hcover p.1 ha p.2 hb
    simpa only [card_product, pairs] using
      (card_eq_sum_card_fiberwise hm)
  rw [hfiber]
  calc
    _ ≤ ∑ n ∈ targets, (2 + if n ∈ e then s.card else 0) := by
      apply sum_le_sum
      intro n hn
      by_cases he : n ∈ e
      · simp only [he, if_true]
        have := q27 s n
        omega
      · simp only [he, if_false, add_zero]
        exact hgood n hn he
    _ = 2 * targets.card + (targets.filter (fun n => n ∈ e)).card * s.card := by
      rw [sum_add_distrib, ← sum_filter]
      simp [Nat.mul_comm]
    _ ≤ _ := by
      have hc : (targets.filter (fun n => n ∈ e)).card ≤ e.card := by
        apply card_le_card
        intro n hn
        exact (mem_filter.mp hn).2
      nlinarith

theorem q17 (s e : Finset ℕ) (X : ℕ)
    (hs : ∀ a ∈ s, a ≤ X)
    (hgood : ∀ n ≤ 2*X, n ∉ e → (pairs s n).card ≤ 2) :
    s.card * s.card ≤ 4*X+2 + e.card * s.card := by
  have h := q21 s e (range (2*X+1))
    (by intro a ha b hb; simp only [mem_range];
        have := hs a ha; have := hs b hb; omega)
    (by intro n hn he; exact hgood n (by simpa using hn) he)
  simp only [card_range] at h
  omega

/-- The progression bound needed by the argument, with ordered pair counts. -/
theorem q30 (s e : Finset ℕ) (X p r : ℕ)
    (hs : ∀ a ∈ s, a ≤ X)
    (hres : ∀ a ∈ s, a % p = r)
    (hgood : ∀ n, n ∉ e → (pairs s n).card ≤ 2) :
    s.card * s.card ≤ 4*(X/p)+2 + e.card * s.card := by
  let targets := (range (2*(X/p)+1)).image (fun q => p*q+2*r)
  have hcover : ∀ a ∈ s, ∀ b ∈ s, a+b ∈ targets := by
    intro a ha b hb
    apply mem_image.mpr
    refine ⟨a/p+b/p, ?_, ?_⟩
    · simp only [mem_range]
      have h1 : a/p ≤ X/p := Nat.div_le_div_right (hs a ha)
      have h2 : b/p ≤ X/p := Nat.div_le_div_right (hs b hb)
      omega
    · have h1 := Nat.mod_add_div a p
      have h2 := Nat.mod_add_div b p
      rw [hres a ha] at h1
      rw [hres b hb] at h2
      nlinarith
  have hc : targets.card ≤ 2*(X/p)+1 := by
    exact (card_image_le).trans_eq (card_range _)
  have h := q21 s e targets hcover (fun n _ he => hgood n he)
  nlinarith

/-- Subsets inherit the upper bound away from the original exceptions. -/
lemma q70 {s t : Finset ℕ} (h : t ⊆ s) (n : ℕ) :
    pairs t n ⊆ pairs s n := by
  intro ⟨a,b⟩ hp
  obtain ⟨ha,hb,hn⟩ := q7.mp hp
  exact q7.mpr ⟨h ha, h hb, hn⟩

end Erdos14Verification

/- Structure -/
open Finset
open scoped BigOperators

namespace Erdos14Verification

lemma q53 (s : Finset ℕ) (n : ℕ)
    (hs : ∀ a ∈ s, a ≤ n) (hu : ∀ a ∈ s, Unique s (n-a))
    (hg : (q1 s n).card = 0) :
    3*(∑ a ∈ s, a) = n*s.card := by
  have he := card_eq_zero.mp hg
  simpa only [he, sum_empty, mul_zero, add_zero, card_empty]
    using q16 s n hs hu

lemma q58 (s : Finset ℕ) (n : ℕ)
    (hs : ∀ a ∈ s, a ≤ n) (hu : ∀ a ∈ s, Unique s (n-a))
    (hg : (q1 s n).card = 1) :
    ∃ b ∈ s, 3*(∑ a ∈ s, a) + 3*b = n*(s.card+1) := by
  obtain ⟨p,hp⟩ := card_eq_one.mp hg
  have hm : p ∈ q1 s n := by rw [hp]; simp
  have hb : p.2 ∈ s := (mem_product.mp (mem_filter.mp hm).1).2
  refine ⟨p.2,hb,?_⟩
  simpa only [hp, sum_singleton, card_singleton]
    using q16 s n hs hu

lemma clean_zero_target_unique (s : Finset ℕ) (n₁ n₂ : ℕ)
    (hne : s.Nonempty)
    (h₁ : 3*(∑ a ∈ s, a) = n₁*s.card)
    (h₂ : 3*(∑ a ∈ s, a) = n₂*s.card) : n₁=n₂ := by
  have hpos := card_pos.mpr hne
  nlinarith

lemma q41 (H q n₁ n₂ b₁ b₂ : ℕ) (hq : 0<q)
    (h₁ : 3*H+3*b₁=n₁*q) (h₂ : 3*H+3*b₂=n₂*q)
    (hb : b₁=b₂) : n₁=n₂ := by
  nlinarith

/-- Multiplying the repeated summands by three avoids a divisibility case split. -/
lemma q35 (H q n₁ n₂ b₁ b₂ : ℕ)
    (h₁ : 3*H+3*b₁=n₁*q) (h₂ : 3*H+3*b₂=n₂*q) :
    (3*b₁) % q = (3*b₂) % q := by
  have he : Nat.ModEq q (3*H+3*b₁) (3*H+3*b₂) := by
    rw [h₁,h₂]
    simp only [Nat.ModEq, Nat.mul_mod_left]
  exact Nat.ModEq.add_left_cancel' (3*H) he

def dilate (c : ℕ) (s : Finset ℕ) : Finset ℕ := s.image (fun a => c*a)

lemma q68 (c : ℕ) (hc : 0<c) (s : Finset ℕ) :
    (dilate c s).card = s.card := by
  apply card_image_of_injective
  intro a b h
  nlinarith

lemma q66 (c : ℕ) (hc : 0<c) (s : Finset ℕ) (n : ℕ) :
    pairs (dilate c s) (c*n) =
      (pairs s n).image (fun p => (c*p.1,c*p.2)) := by
  ext ⟨u,v⟩
  simp only [q7, dilate, mem_image]
  constructor
  · rintro ⟨⟨a,ha,hau⟩,⟨b,hb,hbv⟩,he⟩
    refine ⟨(a,b), ?_, ?_⟩
    · exact q7.mpr ⟨ha,hb,by nlinarith⟩
    · exact Prod.ext hau hbv
  · rintro ⟨⟨a,b⟩,hp,he⟩
    obtain ⟨ha,hb,hn⟩ := q7.mp hp
    have hau : c*a=u := congrArg Prod.fst he
    have hbv : c*b=v := congrArg Prod.snd he
    refine ⟨⟨a,ha,hau⟩,⟨b,hb,hbv⟩,?_⟩
    nlinarith

lemma q54 (c : ℕ) (hc : 0<c) (s : Finset ℕ) (n : ℕ) :
    (pairs (dilate c s) (c*n)).card = (pairs s n).card := by
  rw [q66 c hc s n]
  apply card_image_of_injective
  intro p q he
  apply Prod.ext
  · have h := congrArg Prod.fst he
    dsimp at h
    nlinarith
  · have h := congrArg Prod.snd he
    dsimp at h
    nlinarith

lemma q69 (c : ℕ) (hc : 0<c) (s e : Finset ℕ)
    (hgood : ∀ n, n ∉ e → (pairs s n).card ≤ 2) :
    ∀ n, n ∉ dilate c e → (pairs (dilate c s) n).card ≤ 2 := by
  intro n hn
  by_cases he : pairs (dilate c s) n = ∅
  · simp [he]
  · obtain ⟨⟨u,v⟩,hp⟩ := nonempty_iff_ne_empty.mpr he
    obtain ⟨hu,hv,huv⟩ := q7.mp hp
    obtain ⟨a,ha,hau⟩ := mem_image.mp hu
    obtain ⟨b,hb,hbv⟩ := mem_image.mp hv
    have hsum : c*(a+b)=n := by nlinarith
    have hne : a+b ∉ e := by
      intro hab
      apply hn
      exact mem_image.mpr ⟨a+b,hab,hsum⟩
    rw [← hsum,q54 c hc s (a+b)]
    exact hgood (a+b) hne

/-- Counts all targets in a fixed-prefix class with a single weighted pair.
The repeated summand may equal the other summand; no singleton exception is needed. -/
theorem q26 (s e u : Finset ℕ) (b : ℕ → ℕ)
    (X H q : ℕ) (hq : 0<q)
    (hs : ∀ a ∈ s, a ≤ X)
    (hgood : ∀ n, n ∉ e → (pairs s n).card ≤ 2)
    (hb : ∀ n ∈ u, b n ∈ s)
    (hmoment : ∀ n ∈ u, 3*H+3*b n=n*q) :
    u.card*u.card ≤ 4*((3*X)/q)+2+e.card*u.card := by
  by_cases he : u = ∅
  · simp [he]
  obtain ⟨n₀,hn₀⟩ := nonempty_iff_ne_empty.mpr he
  let t := u.image b
  have ht : t ⊆ s := by
    intro a ha
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ha
    exact hb n hn
  have hcard : t.card = u.card := by
    apply card_image_of_injOn
    intro n₁ hn₁ n₂ hn₂ heq
    exact q41 H q n₁ n₂ (b n₁) (b n₂) hq
      (hmoment n₁ hn₁) (hmoment n₂ hn₂) heq
  have htgood : ∀ n, n ∉ e → (pairs t n).card ≤ 2 := by
    intro n hn
    exact (card_le_card (q70 ht n)).trans (hgood n hn)
  have hbound : ∀ a ∈ dilate 3 t, a ≤ 3*X := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    have := hs v (ht hv)
    omega
  have hres : ∀ a ∈ dilate 3 t, a % q = (3*b n₀) % q := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hv
    exact q35 H q n n₀ (b n) (b n₀)
      (hmoment n hn) (hmoment n₀ hn₀)
  have h := q30 (dilate 3 t) (dilate 3 e)
    (3*X) q ((3*b n₀)%q) hbound hres (q69 3 (by decide) t e htgood)
  simpa only [q68 3 (by decide), hcard] using h

end Erdos14Verification

/- Prefix -/
open Finset
open scoped BigOperators

namespace Erdos14Verification

def initial (s : Finset ℕ) (n : ℕ) : Finset ℕ := s.filter (fun a => a ≤ n)

lemma q5 {s : Finset ℕ} {n a : ℕ} :
    a ∈ initial s n ↔ a ∈ s ∧ a ≤ n := by simp [initial]

lemma q64 (s : Finset ℕ) (n : ℕ) : initial s n ⊆ s := by
  intro a ha; exact (q5.mp ha).1

lemma q42 (s : Finset ℕ) {n m : ℕ} (h : n ≤ m) :
    initial s n ⊆ initial s m := by
  intro a ha
  obtain ⟨has,han⟩ := q5.mp ha
  exact q5.mpr ⟨has,han.trans h⟩

lemma q43 (s : Finset ℕ) (n m : ℕ)
    (h : (initial s n).card = (initial s m).card) : initial s n = initial s m := by
  rcases le_total n m with hnm | hmn
  · exact eq_of_subset_of_card_le (q42 s hnm) h.ge
  · exact (eq_of_subset_of_card_le (q42 s hmn) h.le).symm

lemma q67 (s : Finset ℕ) (n m : ℕ) (h : m ≤ n) :
    pairs (initial s n) m = pairs s m := by
  ext ⟨a,b⟩
  simp only [q7,q5]
  constructor
  · rintro ⟨⟨ha,_⟩,⟨hb,_⟩,he⟩; exact ⟨ha,hb,he⟩
  · rintro ⟨ha,hb,he⟩; exact ⟨⟨ha,by omega⟩,⟨hb,by omega⟩,he⟩

lemma q13 (s : Finset ℕ) (n : ℕ) :
    q1 (initial s n) n = q1 s n := by
  ext ⟨a,b⟩
  simp only [q51,q5]
  constructor
  · rintro ⟨⟨ha,_⟩,⟨hb,_⟩,he⟩; exact ⟨ha,hb,he⟩
  · rintro ⟨ha,hb,he⟩; exact ⟨⟨ha,by omega⟩,⟨hb,by omega⟩,he⟩

lemma q28 (s : Finset ℕ) (n m : ℕ) (hm : m ≤ n)
    (h : Unique s m) : Unique (initial s n) m := by
  obtain ⟨a,ha,b,hb,hab,hpairs⟩ := h
  refine ⟨a,q5.mpr ⟨ha,by omega⟩,
    b,q5.mpr ⟨hb,by omega⟩,hab,?_⟩
  rwa [q67 s n m hm]

def dirty (s e : Finset ℕ) : Finset ℕ :=
  (s ×ˢ e).image (fun p => p.1+p.2)

lemma q65 (s e : Finset ℕ) : (dirty s e).card ≤ s.card*e.card := by
  exact card_image_le.trans_eq (card_product _ _)

lemma q31 (s e : Finset ℕ) (X n : ℕ)
    (hcoverage : ∀ m ≤ X, m ∉ e → Unique s m)
    (hn : n ≤ X) (hclean : n ∉ dirty s e) :
    ∀ a ∈ initial s n, Unique (initial s n) (n-a) := by
  intro a ha
  obtain ⟨has,han⟩ := q5.mp ha
  have he : n-a ∉ e := by
    intro hna
    apply hclean
    exact mem_image.mpr ⟨(a,n-a),mem_product.mpr ⟨has,hna⟩,
      by dsimp; omega⟩
  exact q28 s n (n-a) (Nat.sub_le _ _)
    (hcoverage (n-a) (by omega) he)

/-- Almost all smaller sums being represented forces a large initial. -/
theorem q55 (s e : Finset ℕ) (X n : ℕ)
    (hcoverage : ∀ m ≤ X, m ∉ e → Unique s m) (hn : n ≤ X) :
    n+1 ≤ (initial s n).card*(initial s n).card + e.card := by
  let t := initial s n
  let sums := (t ×ˢ t).image (fun p => p.1+p.2)
  have hcover : range (n+1) ⊆ sums ∪ e := by
    intro m hm
    have hmn : m ≤ n := by simpa using hm
    by_cases he : m ∈ e
    · exact mem_union_right _ he
    · obtain ⟨a,ha,b,hb,hab,_⟩ := q28 s n m hmn
        (hcoverage m (hmn.trans hn) he)
      apply mem_union_left
      exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,hab⟩
  have h1 := card_le_card hcover
  have h2 := card_union_le sums e
  have h3 : sums.card ≤ t.card*t.card :=
    card_image_le.trans_eq (card_product _ _)
  simp only [card_range] at h1
  change n+1 ≤ t.card*t.card+e.card
  omega

lemma q14 (k m L : ℕ) (h : k*k ≤ L*L+m*k) : k ≤ m+L := by
  by_contra hnot
  have hmk : m ≤ k := by omega
  have he := Nat.sub_add_cancel hmk
  have hlt : L+1 ≤ k-m := by omega
  have hs := Nat.mul_self_le_mul_self hlt
  nlinarith

end Erdos14Verification

/- Scale -/
namespace Erdos14Verification

lemma q22 (T k e : ℕ) (hT : 1000000 ≤ T)
    (he : 1000*e ≤ T^2) (hk : k*k ≤ 4*T^4+2+e*k) : k ≤ 3*T^2 := by
  have hbase : k*k ≤ (2*T^2+1)*(2*T^2+1)+e*k := by nlinarith
  have h := q14 k e (2*T^2+1) hbase
  nlinarith

lemma q19 (T K e n : ℕ) (_hT : 1000000 ≤ T)
    (he : 1000*e ≤ T^2) (hn : T^4/1000 < n)
    (hK : n+1 ≤ K*K+e) : T^2 ≤ 32*(K+1) := by
  have hn' : T^4 < 1000*n := by omega
  by_contra hnot
  have hsmall : 32*(K+1) ≤ T^2 := by omega
  have hsq := Nat.mul_self_le_mul_self hsmall
  have hu : 1000000 ≤ T^2 := by nlinarith
  have hlarge := Nat.mul_le_mul_right (T^2) hu
  nlinarith

lemma q36 (T K e n : ℕ) (hT : 1000000 ≤ T)
    (he : 1000*e ≤ T^2) (hn : T^4/1000 < n)
    (hK : n+1 ≤ K*K+e) : 0<K := by
  have h := q19 T K e n hT he hn hK
  by_contra hnot
  have : K=0 := by omega
  subst K
  nlinarith

lemma q60 (T q e d : ℕ) (hT : 1000000 ≤ T)
    (hq : T^2 ≤ 32*q)
    (hd : d*d ≤ 4*((3*T^4)/q)+2+e*d) : d ≤ e+20*T := by
  have hmul := Nat.mul_le_mul_right (3*T^2) hq
  have hprod : 3*T^4 ≤ q*(96*T^2) := by nlinarith
  have hdiv : (3*T^4)/q ≤ 96*T^2 := Nat.div_le_of_le_mul hprod
  have hbase : d*d ≤ (20*T)*(20*T)+e*d := by nlinarith
  exact q14 d e (20*T) hbase

lemma q61 (T k e d : ℕ) (hT : 1000000 ≤ T)
    (he : 1000*e ≤ T^2) (hk : k ≤ 3*T^2)
    (hd : d ≤ T^4/1000+1+k*e+(k+1)*(1+e+20*T)) : 100*d ≤ T^4 := by
  have hk₁ := Nat.mul_le_mul_right e hk
  have hk₂ := Nat.mul_le_mul_right (1+e+20*T) (Nat.add_le_add_right hk 1)
  have he₁ := Nat.mul_le_mul_right (6*T^2+1) he
  have hdiv : 1000*(T^4/1000) ≤ T^4 := by omega
  have hT₁ : 60000 ≤ T := by omega
  have hT₂ : 3001 ≤ T^2 := by nlinarith
  have hlarge₁ := Nat.mul_le_mul_right (T^3) hT₁
  have hlarge₂ := Nat.mul_le_mul_right (T^2) hT₂
  have hT₃ : 1000000 ≤ T^2 := by nlinarith
  have hlarge₃ := Nat.mul_le_mul_right (T^2) hT₃
  nlinarith

end Erdos14Verification

/- Density -/
open Finset
open scoped BigOperators

namespace Erdos14Verification

theorem q32 (s e u : Finset ℕ) (T K : ℕ)
    (hT : 1000000 ≤ T) (he : 1000*e.card ≤ T^2)
    (hs : ∀ a ∈ s, a ≤ T^4)
    (hgood : ∀ n, n ∉ e → (pairs s n).card ≤ 2)
    (hcoverage : ∀ n ≤ T^4, n ∉ e → Unique s n)
    (hu : ∀ n ∈ u, T^4/1000 < n ∧ n ≤ T^4 ∧
      n ∉ dirty s e ∧ (q1 s n).card ≤ 1 ∧ (initial s n).card=K) :
    u.card ≤ 1+e.card+20*T := by
  classical
  by_cases hempty : u=∅
  · simp [hempty]
  obtain ⟨n₀,hn₀⟩ := nonempty_iff_ne_empty.mpr hempty
  obtain ⟨hlo₀,hhi₀,hclean₀,hg₀,hK₀⟩ := hu n₀ hn₀
  let t := initial s n₀
  let H := ∑ a ∈ t, a
  have htcard : t.card=K := hK₀
  have htEq : ∀ n ∈ u, initial s n = t := by
    intro n hn
    exact q43 s n n₀ ((hu n hn).2.2.2.2.trans hK₀.symm)
  have hKlow : n₀+1 ≤ K*K+e.card := by
    simpa only [hK₀] using q55 s e (T^4) n₀ hcoverage hhi₀
  have hKpos := q36 T K e.card n₀ hT he hlo₀ hKlow
  have hq := q19 T K e.card n₀ hT he hlo₀ hKlow
  let u₀ := u.filter (fun n => (q1 s n).card=0)
  let u₁ := u.filter (fun n => (q1 s n).card=1)
  have hzero : ∀ n ∈ u₀, 3*H=n*K := by
    intro n hn
    obtain ⟨hnu,hg⟩ := mem_filter.mp hn
    obtain ⟨_,hhi,hclean,_,_⟩ := hu n hnu
    have hcg := q31 s e (T^4) n hcoverage hhi hclean
    have hpg : (q1 (initial s n) n).card=0 := by
      rwa [q13]
    have hm := q53 (initial s n) n
      (fun a ha => (q5.mp ha).2) hcg hpg
    simpa only [htEq n hnu,htcard] using hm
  have hc₀ : u₀.card ≤ 1 := by
    apply card_le_one.mpr
    intro n hn m hm
    have h₁ := hzero n hn
    have h₂ := hzero m hm
    nlinarith
  have hchoose : ∀ n, ∃ b, n ∈ u₁ → b ∈ s ∧ 3*H+3*b=n*(K+1) := by
    intro n
    by_cases hn : n ∈ u₁
    · obtain ⟨hnu,hg⟩ := mem_filter.mp hn
      obtain ⟨_,hhi,hclean,_,_⟩ := hu n hnu
      have hcg := q31 s e (T^4) n hcoverage hhi hclean
      have hpg : (q1 (initial s n) n).card=1 := by
        rwa [q13]
      obtain ⟨b,hb,hm⟩ := q58 (initial s n) n
        (fun a ha => (q5.mp ha).2) hcg hpg
      refine ⟨b,fun _ => ⟨(q5.mp hb).1,?_⟩⟩
      simpa only [htEq n hnu,htcard] using hm
    · exact ⟨0,fun h => (hn h).elim⟩
  choose b hb using hchoose
  have hpairs := q26 s e u₁ b (T^4) H (K+1)
    (by omega) hs hgood (fun n hn => (hb n hn).1) (fun n hn => (hb n hn).2)
  have hc₁ := q60 T (K+1) e.card u₁.card hT hq hpairs
  have hcover : u ⊆ u₀ ∪ u₁ := by
    intro n hn
    have hg := (hu n hn).2.2.2.1
    have hcases : (q1 s n).card=0 ∨ (q1 s n).card=1 := by omega
    rcases hcases with hz | ho
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,hz⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,ho⟩)
  have hcu := (card_le_card hcover).trans (card_union_le _ _)
  omega

def q4 (s : Finset ℕ) (X : ℕ) : Finset ℕ :=
  (range (X+1)).filter (fun n => (q1 s n).card ≤ 1)

theorem q45 (s e : Finset ℕ) (T : ℕ)
    (hT : 1000000 ≤ T) (he : 1000*e.card ≤ T^2)
    (hs : ∀ a ∈ s, a ≤ T^4)
    (hgood : ∀ n, n ∉ e → (pairs s n).card ≤ 2)
    (hcoverage : ∀ n ≤ T^4, n ∉ e → Unique s n) :
    100*(q4 s (T^4)).card ≤ T^4 := by
  let u := (q4 s (T^4)).filter (fun n => T^4/1000<n ∧ n ∉ dirty s e)
  have hk : s.card ≤ 3*T^2 := by
    exact q22 T s.card e.card hT he
      (q17 s e (T^4) hs (fun n _ hn => hgood n hn))
  have hfiber : u.card = ∑ K ∈ range (s.card+1),
      (u.filter (fun n => (initial s n).card=K)).card := by
    apply card_eq_sum_card_fiberwise
    intro n hn
    have hc := card_le_card (q64 s n)
    change (initial s n).card ∈ range (s.card+1)
    exact mem_range.mpr (Nat.lt_succ_of_le hc)
  have hfibound : ∀ K ∈ range (s.card+1),
      (u.filter (fun n => (initial s n).card=K)).card ≤ 1+e.card+20*T := by
    intro K hK
    apply q32 s e _ T K hT he hs hgood hcoverage
    intro n hn
    obtain ⟨hnu,hcard⟩ := mem_filter.mp hn
    obtain ⟨hnlow,hlo,hclean⟩ := mem_filter.mp hnu
    obtain ⟨hnrange,hg⟩ := mem_filter.mp hnlow
    exact ⟨hlo,by simpa using hnrange,hclean,hg,hcard⟩
  have hu : u.card ≤ (s.card+1)*(1+e.card+20*T) := by
    rw [hfiber]
    calc
      _ ≤ ∑ _K ∈ range (s.card+1), (1+e.card+20*T) :=
        sum_le_sum hfibound
      _ = _ := by simp
  have hcover : q4 s (T^4) ⊆
      (range (T^4/1000+1) ∪ dirty s e) ∪ u := by
    intro n hn
    by_cases hlo : n ≤ T^4/1000
    · apply mem_union_left
      apply mem_union_left
      simpa using hlo
    · by_cases hc : n ∈ dirty s e
      · exact mem_union_left _ (mem_union_right _ hc)
      · exact mem_union_right _ (mem_filter.mpr ⟨hn,by omega,hc⟩)
  have hc₁ := card_le_card hcover
  have hc₂ := card_union_le (range (T^4/1000+1) ∪ dirty s e) u
  have hc₃ := card_union_le (range (T^4/1000+1)) (dirty s e)
  have hc₄ := q65 s e
  simp only [card_range] at hc₃
  apply q61 T s.card e.card (q4 s (T^4)).card hT he hk
  omega

end Erdos14Verification

/- Generating -/
open Finset
open scoped BigOperators

namespace Erdos14Verification

def q3 (s : Finset ℕ) (z : ℝ) : ℝ := ∑ a ∈ s, z^a

lemma generating_nonneg (s : Finset ℕ) (z : ℝ) (hz : 0≤z) :
    0 ≤ q3 s z := sum_nonneg (fun _ _ => pow_nonneg hz _)

lemma q56 (s : Finset ℕ) (X : ℕ) (z : ℝ)
    (hs : ∀ a ∈ s, a ≤ X) :
    q3 s z ^ 2 =
      ∑ n ∈ range (2*X+1), ((pairs s n).card : ℝ)*z^n := by
  have hcover : ∀ p ∈ s ×ˢ s, p.1+p.2 ∈ range (2*X+1) := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    have := hs p.1 ha; have := hs p.2 hb
    simp only [mem_range]; omega
  have hfiber := sum_fiberwise_of_maps_to hcover
    (fun p : ℕ × ℕ => z^(p.1+p.2))
  calc
    _ = ∑ p ∈ s ×ˢ s, z^(p.1+p.2) := by
      simp only [q3,pow_two,sum_mul_sum,sum_product,pow_add]
    _ = ∑ n ∈ range (2*X+1), ∑ p ∈ pairs s n, z^(p.1+p.2) := hfiber.symm
    _ = _ := by
      apply sum_congr rfl
      intro n hn
      calc
        _ = ∑ _p ∈ pairs s n, z^n := by
          apply sum_congr rfl
          intro p hp
          rw [(mem_filter.mp hp).2]
        _ = _ := by simp

lemma q46 (s : Finset ℕ) (X : ℕ) (z : ℝ)
    (hs : ∀ a ∈ s, a ≤ X) :
    q3 s z * q3 s (z^2) =
      ∑ n ∈ range (3*X+1), ((q1 s n).card : ℝ)*z^n := by
  have hcover : ∀ p ∈ s ×ˢ s, p.1+2*p.2 ∈ range (3*X+1) := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    have := hs p.1 ha; have := hs p.2 hb
    simp only [mem_range]; omega
  have hfiber := sum_fiberwise_of_maps_to hcover
    (fun p : ℕ × ℕ => z^(p.1+2*p.2))
  calc
    _ = ∑ p ∈ s ×ˢ s, z^(p.1+2*p.2) := by
      simp only [q3,sum_mul_sum,sum_product,pow_add,pow_mul]
    _ = ∑ n ∈ range (3*X+1),
        ∑ p ∈ q1 s n, z^(p.1+2*p.2) := hfiber.symm
    _ = _ := by
      apply sum_congr rfl
      intro n hn
      calc
        _ = ∑ _p ∈ q1 s n, z^n := by
          apply sum_congr rfl
          intro p hp
          rw [(mem_filter.mp hp).2]
        _ = _ := by simp

lemma q62 (z : ℝ) (N : ℕ) (hz : 0≤z) (hz1 : z<1) :
    (∑ n ∈ range N, z^n) ≤ 1/(1-z) := by
  apply (le_div_iff₀ (by linarith : 0<1-z)).mpr
  rw [geom_sum_mul_neg]
  have := pow_nonneg hz N
  linarith

theorem q23 (s e : Finset ℕ) (X : ℕ) (z : ℝ)
    (hs : ∀ a ∈ s, a ≤ X)
    (hgood : ∀ n, n ∉ e → (pairs s n).card ≤ 2)
    (hz : 0≤z) (hz1 : z<1) :
    q3 s z ^ 2 ≤ 2/(1-z)+(e.card : ℝ)*s.card := by
  rw [q56 s X z hs]
  have hterm : ∀ n ∈ range (2*X+1),
      ((pairs s n).card : ℝ)*z^n ≤ 2*z^n + if n ∈ e then (s.card : ℝ) else 0 := by
    intro n hn
    have hpow0 := pow_nonneg hz n
    have hpow1 : z^n ≤ 1 := pow_le_one₀ hz hz1.le
    by_cases he : n ∈ e
    · simp only [he,if_true]
      have hc : ((pairs s n).card : ℝ) ≤ s.card := by exact_mod_cast q27 s n
      have hc0 : (0 : ℝ) ≤ (pairs s n).card := by positivity
      nlinarith
    · simp only [he,if_false,add_zero]
      have hc : ((pairs s n).card : ℝ) ≤ 2 := by exact_mod_cast hgood n he
      nlinarith
  have hsum := sum_le_sum hterm
  rw [sum_add_distrib,← mul_sum,← sum_filter] at hsum
  simp only [sum_const,nsmul_eq_mul] at hsum
  have hcard : (((range (2*X+1)).filter (fun n => n ∈ e)).card : ℝ) ≤ e.card := by
    exact_mod_cast card_le_card (show
      (range (2*X+1)).filter (fun n => n ∈ e) ⊆ e from
        fun _ hn => (mem_filter.mp hn).2)
  have hgeom := q62 z (2*X+1) hz hz1
  have hk0 : (0 : ℝ) ≤ s.card := by positivity
  have hprod := mul_le_mul_of_nonneg_right hcard hk0
  simp only [div_eq_mul_inv,one_mul] at hgeom ⊢
  nlinarith

end Erdos14Verification

/- Analysis -/
open Finset
open scoped BigOperators

namespace Erdos14Verification

theorem q59 (s : Finset ℕ) (X : ℕ) (z : ℝ)
    (hs : ∀ a ∈ s, a ≤ X) (hz : 0≤z) (hz1 : z≤1) :
    2*(∑ n ∈ range X, z^n) ≤ q3 s z * q3 s (z^2)
      +2*(q4 s X).card := by
  have hterm : ∀ n ∈ range X, 2*z^n ≤
      ((q1 s n).card : ℝ)*z^n + if n ∈ q4 s X then 2 else 0 := by
    intro n hn
    have hpow0 := pow_nonneg hz n
    have hpow1 : z^n ≤ 1 := pow_le_one₀ hz hz1
    have hcard0 : (0 : ℝ) ≤ (q1 s n).card := by positivity
    by_cases hl : n ∈ q4 s X
    · simp only [hl,if_true]
      nlinarith
    · have hgn : 2 ≤ (q1 s n).card := by
        have hnX : n ∈ range (X+1) :=
          mem_range.mpr (by have := mem_range.mp hn; omega)
        have hnle : ¬(q1 s n).card ≤ 1 := by
          intro hg
          exact hl (mem_filter.mpr ⟨hnX,hg⟩)
        omega
      have hgr : (2 : ℝ) ≤ (q1 s n).card := by exact_mod_cast hgn
      simp only [hl,if_false,add_zero]
      exact mul_le_mul_of_nonneg_right hgr hpow0
  have hsum := sum_le_sum hterm
  rw [← mul_sum,sum_add_distrib,← sum_filter] at hsum
  simp only [sum_const,nsmul_eq_mul] at hsum
  have hcard : (((range X).filter (fun n => n ∈ q4 s X)).card : ℝ)
      ≤ (q4 s X).card := by
    exact_mod_cast card_le_card (show
      (range X).filter (fun n => n ∈ q4 s X) ⊆ q4 s X from
        fun _ hn => (mem_filter.mp hn).2)
  have hsub : (∑ n ∈ range X, ((q1 s n).card : ℝ)*z^n)
      ≤ q3 s z * q3 s (z^2) := by
    rw [q46 s X z hs]
    apply sum_le_sum_of_subset_of_nonneg
    · exact range_mono (by omega)
    · intro n hn hnot
      positivity
  nlinarith

lemma q25 (X : ℕ) (hX : 1000 ≤ X) :
    let z : ℝ := 1-4/(X : ℝ)
    0<z ∧ z<1 ∧ z^X ≤ 1/5 := by
  have hx : (1000 : ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0 : ℝ) < X := by linarith
  let z : ℝ := 1-4/(X : ℝ)
  have ha0 : (0 : ℝ) < 4/(X : ℝ) := div_pos (by norm_num) hx0
  have ha1 : (4 : ℝ)/(X : ℝ) < 1 := (div_lt_one hx0).mpr (by linarith)
  have hz0 : 0<z := by dsimp [z]; linarith
  have hz1 : z<1 := by dsimp [z]; linarith
  refine ⟨hz0,hz1,?_⟩
  have hrecip : 1+4/(X : ℝ) ≤ z⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ hz0).mpr
    dsimp [z]
    nlinarith [sq_nonneg ((4 : ℝ)/(X : ℝ))]
  have hber := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ 4/(X : ℝ)) X
  have hcancel : (X : ℝ)*(4/(X : ℝ))=4 := by field_simp
  rw [hcancel] at hber
  have hpow := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1+4/(X : ℝ)) hrecip X
  have hfive : (5 : ℝ) ≤ (z^X)⁻¹ := by
    rw [← inv_pow]
    linarith
  rw [inv_eq_one_div] at hfive
  have h := (le_div_iff₀ (pow_pos hz0 X)).mp hfive
  linarith

lemma q24 (X : ℕ) (hX : 1000 ≤ X) :
    let z : ℝ := 1-4/(X : ℝ)
    (2/5 : ℝ)*X ≤ 2*(∑ n ∈ range X, z^n) := by
  let z : ℝ := 1-4/(X : ℝ)
  have hx : (1000 : ℝ) ≤ X := by exact_mod_cast hX
  obtain ⟨hz0,hz1,hpow⟩ := q25 X hX
  have hfactor : (1-z)*(X : ℝ)=4 := by dsimp [z]; field_simp; ring
  have hgeom : 4*(∑ n ∈ range X, z^n) = (1-z^X)*(X : ℝ) := by
    calc
      _ = (∑ n ∈ range X, z^n)*((1-z)*(X : ℝ)) := by rw [hfactor]; ring
      _ = _ := by rw [← mul_assoc,geom_sum_mul_neg]
  have hp := mul_le_mul_of_nonneg_right hpow (by linarith : (0 : ℝ) ≤ X)
  change (2/5 : ℝ)*X ≤ 2*(∑ n ∈ range X, z^n)
  nlinarith

lemma q20 (X : ℕ) (hX : 1000 ≤ X)
    (F G c : ℝ) (hc : c ≤ (3/1000 : ℝ)*X)
    (hF : F^2 ≤ 2/(1-(1-4/(X : ℝ)))+c)
    (hG : G^2 ≤ 2/(1-(1-4/(X : ℝ))^2)+c) :
    F*G < (37/100 : ℝ)*X := by
  have hx : (1000 : ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0 : ℝ) < X := by linarith
  have hx2 : (0 : ℝ) < (X : ℝ)-2 := by linarith
  have hfirst : (2 : ℝ)/(1-(1-4/(X : ℝ))) = (X : ℝ)/2 := by
    field_simp
    ring
  have hden : (1 : ℝ)-(1-4/(X : ℝ))^2 = 8*((X : ℝ)-2)/(X : ℝ)^2 := by
    field_simp
    ring
  have hsecond : (2 : ℝ)/(1-(1-4/(X : ℝ))^2)
      = (X : ℝ)/4 + (X : ℝ)/(2*((X : ℝ)-2)) := by
    rw [hden]
    field_simp
    ring
  have hrem : (X : ℝ)/(2*((X : ℝ)-2)) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    linarith
  rw [hfirst] at hF
  rw [hsecond] at hG
  have hFb : F^2 ≤ (51/100 : ℝ)*X := by linarith
  have hGb : G^2 ≤ (26/100 : ℝ)*X := by linarith
  have hprod : (F*G)^2 ≤ (51/100 : ℝ)*(26/100)*(X : ℝ)^2 := by
    calc
      _ = F^2*G^2 := by ring
      _ ≤ ((51/100 : ℝ)*X)*G^2 := mul_le_mul_of_nonneg_right hFb (sq_nonneg G)
      _ ≤ ((51/100 : ℝ)*X)*((26/100 : ℝ)*X) :=
        mul_le_mul_of_nonneg_left hGb (by positivity)
      _ = _ := by ring
  by_contra hnot
  have hnonneg : 0 ≤ F*G-(37/100 : ℝ)*X := by linarith
  have hmul := mul_nonneg hnonneg (show 0≤F*G+(37/100 : ℝ)*X by linarith)
  nlinarith

end Erdos14Verification

/- Finite -/
namespace Erdos14Verification

/-- A fully finite obstruction. Exceptions include zero. It only assumes an
upper representation bound beyond the prefix, not coverage there. -/
theorem q50 (s e : Finset ℕ) (T : ℕ)
    (hT : 1000000 ≤ T)
    (hs : ∀ a ∈ s, a ≤ T^4)
    (hgood : ∀ n, n ∉ e → (pairs s n).card ≤ 2)
    (hcoverage : ∀ n ≤ T^4, n ∉ e → Unique s n) :
    T^2 < 1000*e.card := by
  by_contra hnot
  have he : 1000*e.card ≤ T^2 := by omega
  have hk : s.card ≤ 3*T^2 := q22 T s.card e.card hT he
    (q17 s e (T^4) hs (fun n _ hn => hgood n hn))
  have hd := q45 s e T hT he hs hgood hcoverage
  have hX : 1000 ≤ T^4 := by
    have h₂ : 1000 ≤ T^2 := by nlinarith
    have h₄ := Nat.le_mul_self (T^2)
    nlinarith
  have hXr : (1000 : ℝ) ≤ (T^4 : ℕ) := by exact_mod_cast hX
  let z : ℝ := 1-4/((T^4 : ℕ) : ℝ)
  obtain ⟨hz0,hz1,_⟩ := q25 (T^4) hX
  have hz2 : z^2<1 := by
    have hpos := mul_pos (sub_pos.mpr hz1) (show 0<1+z by linarith)
    nlinarith
  have hF := q23 s e (T^4) z hs hgood hz0.le hz1
  have hG := q23 s e (T^4) (z^2) hs hgood (sq_nonneg z) hz2
  have heprod : 1000*(e.card*s.card) ≤ 3*T^4 := by
    have h₁ := Nat.mul_le_mul_right s.card he
    have h₂ := Nat.mul_le_mul_right (T^2) hk
    nlinarith
  have her : (1000 : ℝ)*((e.card : ℝ)*s.card) ≤ 3*(T^4 : ℕ) := by
    exact_mod_cast heprod
  have hc : (e.card : ℝ)*s.card ≤ (3/1000 : ℝ)*(T^4 : ℕ) := by linarith
  have hup := q20 (T^4) hX
    (q3 s z) (q3 s (z^2)) ((e.card : ℝ)*s.card) hc hF hG
  have hlo := q59 s (T^4) z hs hz0.le hz1.le
  have hgeom := q24 (T^4) hX
  have hdr : (100 : ℝ)*(q4 s (T^4)).card ≤ (T^4 : ℕ) := by exact_mod_cast hd
  nlinarith

end Erdos14Verification

/- Sets -/
open Finset

namespace Erdos14Verification

/-- The same definition of unique sums used in the Formal Conjectures project:
order is ignored, and equal summands are allowed. -/
def q6 (A : Set ℕ) : Set ℕ :=
  {n | ∃ p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1+p.2=n ∧
    ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁+a₂=n →
      (a₁=p.1 ∧ a₂=p.2) ∨ (a₁=p.2 ∧ a₂=p.1)}

/-- Exactly the count in the statement of Erdős 14. -/
noncomputable def q2 (A : Set ℕ) (N : ℕ) : ℝ :=
  ((Set.Icc 1 N) \ q6 A).ncard

noncomputable def q9 (A : Set ℕ) (X : ℕ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter (fun a => a ∈ A)

noncomputable def q8 (A : Set ℕ) (X : ℕ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter (fun n => n ∉ q6 A)

lemma q10 {A : Set ℕ} {X a : ℕ} :
    a ∈ q9 A X ↔ a ≤ X ∧ a ∈ A := by
  classical
  simp [q9]

lemma q15 {A : Set ℕ} {X n : ℕ} :
    n ∈ q8 A X ↔ n ≤ X ∧ n ∉ q6 A := by
  classical
  simp [q8]

lemma q33 (A : Set ℕ) (s : Finset ℕ) (n : ℕ)
    (hs : ∀ a ∈ s, a ∈ A) (hn : n ∈ q6 A) :
    (pairs s n).card ≤ 2 := by
  obtain ⟨⟨b,c⟩,hb,hc,hbc,hu⟩ := hn
  have hsub : pairs s n ⊆ {(b,c),(c,b)} := by
    intro ⟨u,v⟩ hp
    obtain ⟨hus,hvs,huv⟩ := q7.mp hp
    have h := hu u (hs u hus) v (hs v hvs) huv
    simpa only [mem_insert,mem_singleton,Prod.mk.injEq] using h
  have hcard := card_le_card hsub
  have htwo := card_insert_le (b,c) {(c,b)}
  simp only [card_singleton] at htwo
  omega

lemma q57 (A : Set ℕ) (X n : ℕ) (hn : n ≤ X)
    (hu : n ∈ q6 A) : Unique (q9 A X) n := by
  obtain ⟨⟨b,c⟩,hb,hc,hbc,hunique⟩ := hu
  apply (q40 _ _).mpr
  refine ⟨b,q10.mpr ⟨by omega,hb⟩,
    c,q10.mpr ⟨by omega,hc⟩,hbc,?_⟩
  intro u hu v hv huv
  exact hunique u (q10.mp hu).2 v (q10.mp hv).2 huv

lemma q63 (A : Set ℕ) (X : ℕ) :
    (∀ a ∈ q9 A X, a ≤ X) ∧
    (∀ n, n ∉ q8 A (2*X) → (pairs (q9 A X) n).card ≤ 2) ∧
    (∀ n ≤ X, n ∉ q8 A (2*X) → Unique (q9 A X) n) := by
  classical
  have hs : ∀ a ∈ q9 A X, a ≤ X := fun a ha => (q10.mp ha).1
  have hsa : ∀ a ∈ q9 A X, a ∈ A := fun a ha => (q10.mp ha).2
  refine ⟨hs,?_,?_⟩
  · intro n hn
    by_cases hnx : n ≤ 2*X
    · have hu : n ∈ q6 A := by
        by_contra hnot
        exact hn (q15.mpr ⟨hnx,hnot⟩)
      exact q33 A _ n hsa hu
    · have hempty : pairs (q9 A X) n = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro ⟨a,b⟩ hp
        obtain ⟨ha,hb,hab⟩ := q7.mp hp
        have := hs a ha; have := hs b hb
        omega
      simp [hempty]
  · intro n hnx hn
    apply q57 A X n hnx
    by_contra hnot
    exact hn (q15.mpr ⟨by omega,hnot⟩)

lemma q37 (A : Set ℕ) (N : ℕ) :
    ((q8 A N).card : ℝ) ≤ q2 A N+1 := by
  classical
  let p := (Icc 1 N).filter (fun n => n ∉ q6 A)
  have hp : (p : Set ℕ) = (Set.Icc 1 N) \ q6 A := by
    ext n
    simp [p]
  have hcount : (p.card : ℝ) = q2 A N := by
    rw [q2,← hp,Set.ncard_coe_finset]
  have hsub : q8 A N ⊆ p ∪ {0} := by
    intro n hn
    obtain ⟨hnN,hnunique⟩ := q15.mp hn
    by_cases hn0 : n=0
    · exact mem_union_right _ (by simpa using hn0)
    · apply mem_union_left
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hnN⟩,hnunique⟩
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  simp only [card_singleton] at hcard
  have hreal : ((q8 A N).card : ℝ) ≤ (p.card : ℝ)+1 := by exact_mod_cast hcard
  rwa [hcount] at hreal

/-- The finite lower bound applies to every infinite or finite set of naturals. -/
theorem q38 (A : Set ℕ) (T : ℕ) (hT : 1000000 ≤ T) :
    ((T^2 : ℕ) : ℝ) < 1000*(q2 A (2*T^4)+1) := by
  obtain ⟨hs,hgood,hcoverage⟩ := q63 A (T^4)
  have hfinite := q50 (q9 A (T^4))
    (q8 A (2*T^4)) T hT hs hgood hcoverage
  have hreal : ((T^2 : ℕ) : ℝ) < 1000*(q8 A (2*T^4)).card := by
    exact_mod_cast hfinite
  have hcard := q37 A (2*T^4)
  linarith

end Erdos14Verification

/- PartII -/
namespace Erdos14Verification

/-- A negative answer to Erdős problem 14, part II, with the problem's exact
definition of exceptional count, and with equal summands allowed. -/
theorem part_ii_negative :
    ¬ ∃ A : Set ℕ, Asymptotics.IsLittleO Filter.atTop
      (q2 A) (fun N : ℕ => Real.sqrt (N : ℝ)) := by
  rintro ⟨A,hA⟩
  have hevent := hA.bound (by norm_num : (0 : ℝ) < 1/4000)
  obtain ⟨N₀,hN₀⟩ := Filter.eventually_atTop.mp hevent
  let T := N₀+1000000
  have hT : 1000000 ≤ T := by dsimp [T]; omega
  have hNT : N₀ ≤ T := by dsimp [T]; omega
  have hT₂ : T ≤ T^2 := by nlinarith
  have hT₄ : T^2 ≤ T^4 := by
    have h := Nat.le_mul_self (T^2)
    nlinarith
  have hN : N₀ ≤ 2*T^4 := by omega
  have hb := hN₀ (2*T^4) hN
  have hc0 : 0 ≤ q2 A (2*T^4) := by
    unfold q2
    positivity
  simp only [Real.norm_eq_abs,abs_of_nonneg hc0,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hb
  have hsqrt : Real.sqrt ((2*T^4 : ℕ) : ℝ) ≤ 2*((T^2 : ℕ) : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    push_cast
    nlinarith only [sq_nonneg ((T : ℝ)^2)]
  have hfinite := q38 A T hT
  have hbigNat : 2000 ≤ T^2 := by nlinarith only [hT,Nat.zero_le T]
  have hbig : (2000 : ℝ) ≤ (T^2 : ℕ) := by exact_mod_cast hbigNat
  nlinarith only [hb,hsqrt,hfinite,hbig]


end Erdos14Verification

theorem OMA.disproof : ¬ (type_of% @Erdos14.erdos_14.parts.ii) := by
  rintro ⟨A, hA⟩
  exact Erdos14Verification.part_ii_negative ⟨A, hA⟩
