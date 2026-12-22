import OMAStatements.S_oeis_a259260
import Mathlib

/-!
# The greedy square-mean sequence permutes the odd numbers

Normalize by writing a(n+1) = 2g(n)+1. A single prefix invariant controls
both the exclusion of previous entries and the comparison with new candidates.
Injectivity of g and the greedy comparison let us apply the square-row density
argument to g. Transferring its bijectivity back gives the full statement.

The density proof, including the parity correction, comes from treybeathard-jpg
(#260436), building on bufoproover's triangular-sum argument. The prefix
recurrence and large-candidate argument adapt perturbedmuffin (#152952)
and kent234535 (#192534).

Standalone integration by asternberg. Adapted under Apache-2.0.
Source: https://oeis.org/A259260
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/260436
-- @treybeathard-jpg #260436 · proofs/oeis-a259260.R1.H2.lean
-- Step oeis-a259260.R1.H2: hypothesis H2 of reduction oeis-a259260.R1
-- Credit: @treybeathard-jpg
-- SPDX-License-Identifier: Apache-2.0
/-!
Map each term 2x+1 to x. A visited cell immediately below a square
forces two neighboring candidates of opposite parities to be visited
unless its successor is small. Injectivity bounds the exceptions.
The record and divisor estimates give positive lower density of visits,
then the pair count gives positive lower density within each parity.

One omitted integer would force arbitrarily many omissions. Summing
the omissions in square rows gives positive lower density of omissions
as well. Pairing omissions with smaller visits of opposite parity gives
an extra quadratic term in that sum, which lets us increase this density
by a fixed amount repeatedly, a contradiction.

The record argument and density iteration are adapted from @bufoproover's
solution of the triangular-sum problem A259542. The square version needs
a parity-sensitive count because squares never differ by 2 modulo 4.
-/

namespace SquareMean

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a259542.lean (via LTS Wiki)
-- Adapted from @bufoproover, PR #198341. Square rows have width 2*k+1.
def T (k : ℕ) := k^2
lemma T_succ (k : ℕ) : T (k+1) = T k + 2*k+1 := by unfold T; ring
lemma Tmono : StrictMono T := strictMono_nat_of_lt_succ fun n => by rw [T_succ]; omega
lemma row (x : ℕ) : ∃ k, T k ≤ x ∧ x < T (k+1) := by
  have h : ∃ n, x < T n := ⟨x+1,by unfold T; nlinarith⟩
  generalize he : Nat.find h = n
  have hn := Nat.find_spec h
  rw [he] at hn
  cases n with
  | zero => simp [T] at hn
  | succ k => exact ⟨k,Nat.le_of_not_gt (Nat.find_min h (by omega : k < Nat.find h)),hn⟩
def cell (k t : ℕ) : ℕ := T (k+1) - (t+1)
lemma cell_spec {k t : ℕ} (h : t ≤ 2*k) : T k ≤ cell k t ∧ cell k t < T (k+1) ∧ cell k t + t+1 = T (k+1) := by simp only [cell,T_succ]; omega
lemma cell_unique {k l t u : ℕ} (ht : t ≤ 2*k) (hu : u ≤ 2*l) (he : cell k t = cell l u) : k = l ∧ t = u := by
  have ha := cell_spec ht
  have hb := cell_spec hu
  have hkl : k = l := by
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · have hh : T (k+1) ≤ T l := Tmono.monotone (by omega); omega
    · have hh : T (l+1) ≤ T k := Tmono.monotone (by omega); omega
  subst l; exact ⟨rfl, by omega⟩
def chunk (P : ℕ → Prop) [DecidablePred P] (N : ℕ) := (Finset.range N).filter P
lemma mono_count (V : ℕ → Prop) [DecidablePred V] : Monotone (fun n => (chunk V n).card) := fun _ _ hij => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hij))
def Rule (g : ℕ → ℕ) := ∀ n y k, g n+y+1 = T k → (∀ i ≤ n, g i ≠ y) → g (n+1) ≤ y
lemma succ_map (g : ℕ → ℕ) (hi : Function.Injective g) (hg : Rule g) :
    ∃ s : ℕ → ℕ, Function.Injective s ∧ ∀ x y k, x ∈ Set.range g → x+y+1 = T k → y < s x → y ∈ Set.range g := by
  classical
  let s (x : ℕ) := if hx : x ∈ Set.range g then g (Classical.choose hx+1) else x
  have hs (i : ℕ) : s (g i) = g (i+1) := by
    have hx : g i ∈ Set.range g := ⟨i,rfl⟩
    simp only [s,dif_pos hx,hi (Classical.choose_spec hx)]
  have hmiss {x : ℕ} (hx : x ∉ Set.range g) : s x = x := dif_neg hx
  refine ⟨s,?_,?_⟩
  · intro x y he
    by_cases hx : x ∈ Set.range g <;> by_cases hy : y ∈ Set.range g
    · rcases hx with ⟨i,rfl⟩; rcases hy with ⟨j,rfl⟩
      rw [hs,hs] at he
      exact congrArg g (Nat.succ.inj (hi he))
    · rcases hx with ⟨i,rfl⟩; rw [hs,hmiss hy] at he; exact (hy ⟨_,he⟩).elim
    · rcases hy with ⟨i,rfl⟩; rw [hs,hmiss hx] at he; exact (hx ⟨_,he.symm⟩).elim
    · simpa only [hmiss hx,hmiss hy] using he
  · rintro x y k ⟨n,rfl⟩ he hl
    rw [hs] at hl
    by_contra h
    exact (Nat.not_le_of_gt hl) (hg n y k he (fun i _ h' => h ⟨i,h'⟩))
lemma pair_rule {V : ℕ → Prop} {s : ℕ → ℕ} (h : ∀ x y k, V x → x+y+1 = T k → y < s x → V y)
    (k t : ℕ) (ht : t ≤ 2*k) (hv : V (cell k t)) (hn : t+2*k+3 < s (cell k t)) : V t ∧ V (t+2*k+3) := by
  have hc := (cell_spec ht).2.2
  refine ⟨h _ _ _ hv hc (by omega),h _ _ (k+2) hv ?_ hn⟩
  rw [T_succ (k+1)]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a259542.lean (via LTS Wiki)
-- Adapted the square-row counting argument from @bufoproover, PR #198341.
lemma seed_card {V : ℕ → Prop} [DecidablePred V] {s : ℕ → ℕ} (hs : Function.Injective s) (h : ∀ x y k, V x → x+y+1 = T k → y < s x → V y)
    {m : ℕ} (hm : ¬V m) : ∃ M, 16 ≤ (chunk (fun x => ¬V x) M).card := by
  classical
  let F := (Finset.range (m+17)).image (fun i => cell (m+i) m)
  have hcard : F.card = m+17 := by
    have hi : Function.Injective (fun i => cell (m+i) m) := fun i j he => by have := (cell_unique (by omega) (by omega) he).1; omega
    simp [F,Finset.card_image_of_injective _ hi]
  let M := T (2*m+17)
  refine ⟨M,?_⟩
  have hin (x : ℕ) (hx : x ∈ F) : x < M ∧ (V x → s x ≤ m) := by
    rcases Finset.mem_image.mp hx with ⟨j,hj,rfl⟩
    rcases cell_spec (show m ≤ 2*(m+j) by omega) with ⟨_,h1,h2⟩
    exact ⟨lt_of_lt_of_le h1 (Tmono.monotone (by have := Finset.mem_range.mp hj; omega)), fun hx => by by_contra! hl; exact hm (h _ _ _ hx h2 hl)⟩
  have h0 := Finset.card_filter_add_card_filter_not (s := F) V
  have h1 : (F.filter (fun x => ¬V x)).card ≤ (chunk (fun x => ¬V x) M).card := Finset.card_le_card (by
    intro x hx; rcases Finset.mem_filter.mp hx with ⟨hx,hn⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hin _ hx).1,hn⟩)
  have h2 : (F.filter V).card ≤ m+1 := by
    rw [← Finset.card_image_of_injective _ hs]; apply le_trans (Finset.card_le_card (t := Finset.range (m+1)) _) (Finset.card_range _).le
    intro y hy; rcases Finset.mem_image.mp hy with ⟨x,hx,rfl⟩; rcases Finset.mem_filter.mp hx with ⟨hx,h⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((hin _ hx).2 h))
  omega
-- Each row contributes all omitted first neighbors. Additional omissions arise by
-- pairing a visited first neighbor with an omitted second neighbor of opposite parity.
lemma loss (V : ℕ → Prop) [DecidablePred V] (s : ℕ → ℕ) (hs : Function.Injective s)
    (hg : ∀ k t, t ≤ 2*k → V (cell k t) → t+2*k+3 < s (cell k t) → V t ∧ V (t+2*k+3)) (K B r : ℕ) (hr : r < 2) :
    (∑ k ∈ Finset.range K, (chunk (fun t => ¬V t) (2*k+1)).card) + (chunk (fun x => V x ∧ x%2=r) B).card * ((chunk (fun t => ¬V t ∧ t%2≠r) K).card - (2*B+3)) ≤ (chunk (fun t => ¬V t) (T K)).card + (4*K+3) := by
  classical
  let D := chunk (fun t => ¬V t)
  let Dp := chunk (fun x => ¬V x ∧ x%2≠r)
  let Hp := chunk (fun x => V x ∧ x%2=r)
  let A (k : ℕ) := (D (2*k+1)).image (cell k)
  let U := (Finset.range K).biUnion A
  have hmem {k t : ℕ} (h : t ∈ D (2*k+1)) : t ≤ 2*k ∧ ¬ V t := by simpa [D,chunk,Nat.lt_succ_iff] using h
  have hU : U.card = ∑ k ∈ Finset.range K, (D (2*k+1)).card := by
    rw [Finset.card_biUnion (s := Finset.range K) (t := A)]
    · apply Finset.sum_congr rfl
      intro k _
      exact Finset.card_image_of_injOn (fun x hx y hy he => (cell_unique (hmem hx).1 (hmem hy).1 he).2)
    · intro k hk l hl hne
      apply Finset.disjoint_left.mpr
      intro x hx hy
      rcases Finset.mem_image.mp hx with ⟨t,ht,rfl⟩
      rcases Finset.mem_image.mp hy with ⟨u,hu,he⟩
      exact hne (cell_unique (hmem ht).1 (hmem hu).1 he.symm).1
  let P := Hp B ×ˢ (Dp K \ Finset.range (2*B+3))
  let kOf (p : ℕ × ℕ) := (p.2-p.1-3)/2
  let f (p : ℕ × ℕ) := cell (kOf p) p.1
  have hp {p : ℕ × ℕ} (h : p ∈ P) :
      p.1 < B ∧ V p.1 ∧ 2*B+3 ≤ p.2 ∧ p.2 < K ∧ ¬V p.2 ∧
        p.1%2 = r ∧ p.2%2 ≠ r := by
    simpa [P,Hp,Dp,chunk,and_comm,and_left_comm,and_assoc] using h
  have hindex {p : ℕ × ℕ} (h : p ∈ P) : p.2 = p.1 + 2*kOf p + 3 := by
    obtain ⟨h₁, _, h₂, _, _, hp₁, hp₂⟩ := hp h
    dsimp [kOf]
    omega
  have hj {p : ℕ × ℕ} (h : p ∈ P) : p.1 ≤ 2*kOf p := by
    have := hp h
    have := hindex h
    omega
  have hP : P.card ≤ (P.image f).card := by
    apply le_of_eq
    symm
    apply Finset.card_image_of_injOn
    intro p h q h' he
    have h1 := cell_unique (hj h) (hj h') he
    have := hp h; have := hp h'
    exact Prod.ext h1.2 (by rw [hindex h, hindex h', h1.1, h1.2])
  have hdis : Disjoint U (P.image f) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨k,hk,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨p,hp',he⟩ := Finset.mem_image.mp hy
    have heq := (cell_unique (hj hp') (hmem ht).1 he).2
    exact (hmem ht).2 (heq ▸ (hp hp').2.1)
  let F := U ∪ P.image f
  have hF {x : ℕ} (hx : x ∈ F) : x < T K ∧ (V x → s x ≤ 4*K+2) := by
    suffices hb : ∃ k < K, ∃ t ≤ 2*k, cell k t = x ∧ ¬ (V t ∧ V (t+2*k+3)) by
      rcases hb with ⟨k,hk,t,ht,rfl,hn⟩
      have hh : T (k+1) ≤ T K := Tmono.monotone hk
      exact ⟨lt_of_lt_of_le (cell_spec ht).2.1 hh,fun hv => by by_contra! h; exact hn (hg _ _ ht hv (by omega))⟩
    rcases Finset.mem_union.mp hx with h | h
    · rcases Finset.mem_biUnion.mp h with ⟨k,hk,h⟩
      rcases Finset.mem_image.mp h with ⟨t,ht,rfl⟩
      exact ⟨k,Finset.mem_range.mp hk,t,(hmem ht).1,rfl,fun h => (hmem ht).2 h.1⟩
    · rcases Finset.mem_image.mp h with ⟨p,hp',rfl⟩
      have h := hp hp'
      exact ⟨_,by have := hindex hp'; omega,_,hj hp',rfl,fun hv => h.2.2.2.2.1 (by rw [← hindex hp'] at hv; exact hv.2)⟩
  have hcard : F.card ≤ (D (T K)).card + (4*K+3) := by
    rw [← Finset.card_filter_add_card_filter_not (s := F) (fun t => ¬V t)]
    apply Nat.add_le_add
    · exact Finset.card_le_card (by intro x hx; obtain ⟨hx,hn⟩ := Finset.mem_filter.mp hx; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hF hx).1,hn⟩)
    · let L := F.filter (fun x => ¬¬ V x)
      change L.card ≤ _
      calc L.card = (L.image s).card := (Finset.card_image_of_injective _ hs).symm
           _ ≤ (Finset.range (4*K+3)).card := Finset.card_le_card (by intro x hx; rcases Finset.mem_image.mp hx with ⟨v,hv,rfl⟩; rcases Finset.mem_filter.mp hv with ⟨hh,hn⟩; exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((hF hh).2 (not_not.mp hn))))
           _ = _ := Finset.card_range _
  change (U ∪ P.image f).card ≤ _ at hcard
  rw [Finset.card_union_of_disjoint hdis,hU] at hcard
  apply le_trans _ hcard
  apply Nat.add_le_add_left
  apply le_trans _ hP
  rw [Finset.card_product]
  apply Nat.mul_le_mul_left
  simpa using Finset.le_card_sdiff (s := Finset.range (2*B+3)) (t := Dp K)
-- A visit with a large successor gives two smaller visited neighbors of opposite parity.
private lemma square_pair_count (N : ℕ) (V : ℕ → Prop) [DecidablePred V] (s : ℕ → ℕ) (hs : Function.Injective s)
    (hg : ∀ k t, t ≤ 2*k → V (cell k t) → t+2*k+3 < s (cell k t) → V t ∧ V (t+2*k+3)) :
    ∃ P : Finset (ℕ × ℕ), (chunk V (T N)).card ≤ 4*N+3 + P.card ∧
      ∀ p ∈ P, p.1 < p.2 ∧ p.2 < 4*N+3 ∧ V p.1 ∧ V p.2 ∧ p.1%2 ≠ p.2%2 := by
  classical
  choose r hr using row
  let c (x : ℕ) := T (r x+1)-(x+1)
  have hc (x : ℕ) : c x ≤ 2*r x ∧ cell (r x) (c x) = x := by have hh := hr x; simp only [cell,c]; rw [show T (r x + 1) = T (r x) + 2*r x + 1 by unfold T; ring] at hh ⊢; omega
  let F := chunk V (T N)
  let small := F.filter (fun x => s x ≤ 4*N+2)
  let large := F.filter (fun x => ¬s x ≤ 4*N+2)
  have hF : small.card + large.card = F.card := Finset.card_filter_add_card_filter_not _
  have hs' : small.card ≤ 4*N+3 := by
    calc small.card = (small.image s).card := (Finset.card_image_of_injective _ hs).symm
         _ ≤ (Finset.range (4*N+3)).card := Finset.card_le_card (by
            intro y hy; rcases Finset.mem_image.mp hy with ⟨x,hx,rfl⟩
            exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hx).2; omega))
         _ = _ := Finset.card_range _
  let f (x : ℕ) := (c x,c x+2*r x+3)
  have hin (x : ℕ) (hx : x ∈ large) : x < T N ∧ V x ∧ 4*N+2 < s x := by
    simpa [large,F,chunk,not_le,and_assoc,and_comm,and_left_comm] using hx
  have hi : Set.InjOn f large := by
    intro x hx y hy he
    have hh1 : c x = c y := congrArg Prod.fst he
    have hh2 : c x + 2*r x+3 = c y +2*r y+3 := congrArg Prod.snd he
    have heq : r x = r y := by omega
    rw [← (hc x).2,heq,hh1,(hc y).2]
  refine ⟨large.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hi]
    change F.card ≤ _
    omega
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨h0,h1,h2⟩ := hin x hx
    have hb : r x < N := Tmono.lt_iff_lt.mp (lt_of_le_of_lt (hr x).1 h0)
    have hcx := (hc x).1
    have hh := hg (r x) (c x) hcx (by rwa [(hc x).2]) (by rw [(hc x).2]; omega)
    change c x < c x+2*r x+3 ∧ c x+2*r x+3 < 4*N+3 ∧ V (c x) ∧ V (c x+2*r x+3) ∧ _
    exact ⟨by omega,by omega,hh.1,hh.2,by dsimp [f]; omega⟩

lemma count_pairs (N : ℕ) (V : ℕ → Prop) [DecidablePred V] (s : ℕ → ℕ) (hs : Function.Injective s)
    (hg : ∀ k t, t ≤ 2*k → V (cell k t) → t+2*k+3 < s (cell k t) → V t ∧ V (t+2*k+3)) :
    (chunk V (T N)).card ≤ 4*N+3 + (chunk V (4*N+3)).card^2 := by
  obtain ⟨P, hP, hp⟩ := square_pair_count N V s hs hg
  let S := chunk V (4*N+3)
  have hPS : P ⊆ S ×ˢ S := by
    intro p hp'
    obtain ⟨h₁,h₂,hv₁,hv₂,_⟩ := hp p hp'
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (h₁.trans h₂),hv₁⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h₂,hv₂⟩⟩
  exact hP.trans (by simpa only [Finset.card_product,pow_two] using
    Nat.add_le_add_left (Finset.card_le_card hPS) (4*N+3))

lemma count_pairs_parity (N : ℕ) (V : ℕ → Prop) [DecidablePred V] (s : ℕ → ℕ) (hs : Function.Injective s)
    (hg : ∀ k t, t ≤ 2*k → V (cell k t) → t+2*k+3 < s (cell k t) → V t ∧ V (t+2*k+3))
    (r : ℕ) (hr : r < 2) :
    (chunk V (T N)).card ≤ 4*N+3 +
      2*(4*N+3)*(chunk (fun x => V x ∧ x%2=r) (4*N+3)).card := by
  classical
  obtain ⟨P, hP, hp⟩ := square_pair_count N V s hs hg
  let S := chunk (fun x => V x ∧ x%2=r) (4*N+3)
  let e (p : ℕ × ℕ) := if p.1%2=r then p else p.swap
  have hsorted (p : ℕ × ℕ) (hp' : p ∈ P) :
      (min (e p).1 (e p).2, max (e p).1 (e p).2) = p := by
    have hlt := (hp p hp').1
    by_cases h : p.1%2 = r
    · simp [e,h,min_eq_left hlt.le,max_eq_right hlt.le]
    · simp [e,h,min_eq_right hlt.le,max_eq_left hlt.le,Prod.swap]
  have hInj : Set.InjOn e P := by
    intro p hp' q hq' h
    rw [← hsorted p hp', ← hsorted q hq', h]
  have hSub : P.image e ⊆ S ×ˢ Finset.range (4*N+3) := by
    intro p' hp'
    obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨h₁,h₂,hv₁,hv₂,hpar⟩  := hp p hpP
    by_cases h : p.1%2 = r
    · rw [show e p = p by simp [e,h]]
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (h₁.trans h₂), hv₁,h⟩,
        Finset.mem_range.mpr h₂⟩
    · rw [show e p = p.swap by simp [e,h]]
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h₂, hv₂,by change p.2 % 2 = r; omega⟩,
        Finset.mem_range.mpr (h₁.trans h₂)⟩
  have hcard := Finset.card_le_card hSub
  rw [Finset.card_image_of_injOn hInj, Finset.card_product, Finset.card_range] at hcard
  change P.card ≤ (chunk (fun x => V x ∧ x%2=r) (4*N+3)).card * (4*N+3) at hcard
  nlinarith

lemma loss_min (V : ℕ → Prop) [DecidablePred V] (s : ℕ → ℕ) (hs : Function.Injective s)
    (hg : ∀ k t, t ≤ 2*k → V (cell k t) → t+2*k+3 < s (cell k t) → V t ∧ V (t+2*k+3))
    (K B : ℕ) :
    (∑ k ∈ Finset.range K, (chunk (fun t => ¬V t) (2*k+1)).card) +
        min (chunk (fun x => V x ∧ x%2=0) B).card
          (chunk (fun x => V x ∧ x%2=1) B).card *
            ((chunk (fun t => ¬V t) K).card / 2 - (2*B+3)) ≤
      (chunk (fun t => ¬V t) (T K)).card + (4*K+3) := by
  let misses := chunk (fun t => ¬V t) K
  have even_misses : misses.filter (fun t => t % 2 = 0) =
      chunk (fun t => ¬ V t ∧ t % 2 ≠ 1) K := by
    ext t
    simp only [misses, chunk, Finset.mem_filter, and_assoc]
    rw [show t % 2 = 0 ↔ t % 2 ≠ 1 by omega]
  have odd_misses : misses.filter (fun t => t % 2 ≠ 0) =
      chunk (fun t => ¬ V t ∧ t % 2 ≠ 0) K := by
    ext t
    simp only [misses, chunk, Finset.mem_filter, and_assoc]
  have total := Finset.card_filter_add_card_filter_not (s := misses) (fun t => t % 2 = 0)
  rw [even_misses, odd_misses] at total
  have bigger : misses.card / 2 ≤ (chunk (fun t => ¬V t ∧ t%2≠0) K).card ∨
      misses.card / 2 ≤ (chunk (fun t => ¬V t ∧ t%2≠1) K).card := by omega
  rcases bigger with more_odd | more_even
  · refine (Nat.add_le_add_left (Nat.mul_le_mul (min_le_left _ _) ?_) _).trans
      (loss V s hs hg K B 0 (by decide))
    exact Nat.sub_le_sub_right more_odd _
  · refine (Nat.add_le_add_left (Nat.mul_le_mul (min_le_right _ _) ?_) _).trans
      (loss V s hs hg K B 1 (by decide))
    exact Nat.sub_le_sub_right more_even _

/-!
Adapted from @bufoproover's proof of OEIS A259542, PR #198341.
Source: https://github.com/bufoproover/open-math-agents/blob/21d149fdf350e51c0fbdea25abb9bc3c73dba3bc/proofs/oeis-a259542.lean
The square case uses the gap (k+1)^2-k^2=2*k+1 and the divisor identity l^2-j^2=(l-j)*(l+j).
-/

lemma first_square (x b : ℕ) (hb : x < T b) : ∃ j ≤ b, x < T j ∧ T j ≤ x+2*j := by
  let h : ∃ n, x < T n := ⟨b,hb⟩
  refine ⟨Nat.find h,Nat.find_min' h hb,Nat.find_spec h,?_⟩
  generalize he : Nat.find h = j
  cases j with
  | zero => simp [T]
  | succ j =>
    have hmin : T j ≤ x := Nat.le_of_not_gt (Nat.find_min h (by omega : j < Nat.find h))
    change j ^ 2 ≤ x at hmin
    change (j + 1) ^ 2 ≤ x + 2 * (j + 1)
    nlinarith

lemma records (g : ℕ → ℕ) (h0 : g 0 = 0) (inj : Function.Injective g) (greedy : Rule g)
    (K : ℕ) (hK : 0 < K) : ∃ u : Fin K → ℕ, Function.Injective u ∧ (∀ i, u i ≤ 320*K^2) ∧
      ∀ i, ∃ f : Fin K → ℕ, Function.Injective f ∧ ∀ j, f j < 64*K^2 ∧ f j ∈ Set.range g ∧ ∃ l, u i + f j + 1 = T l := by
  have step (i : Fin K) : ∃ n, let M := 256*K^2+64*K*i.val; g n ≤ M ∧ M < g (n+1) ∧ g (n+1) ≤ M+64*K ∧ ∀ j ≤ n, g j ≤ M := by
    let M := 256*K^2+64*K*i.val
    have hun : ∃ n, M < g n := by
      by_contra! h
      let f (i : Fin (M+2)) : Fin (M+1) := ⟨g i,(Nat.lt_succ_of_le (h i))⟩
      have hi : Function.Injective f := fun a b hab => Fin.ext (inj (congrArg Fin.val hab))
      have hc := Fintype.card_le_of_injective f hi
      simp at hc
    let n := Nat.find hun
    have hx : M < g n := Nat.find_spec hun
    have hz : n ≠ 0 := by intro h; rw [h,h0] at hx; omega
    obtain ⟨p,hp⟩ := Nat.exists_eq_succ_of_ne_zero hz
    have hall (j : ℕ) (hj : j ≤ p) : g j ≤ M := Nat.le_of_not_gt (Nat.find_min hun (by change j < n; omega))
    have hprev := hall p le_rfl
    have hM : M ≤ 320*K^2 := by dsimp [M]; nlinarith [Nat.mul_le_mul_left (64*K) i.isLt.le]
    have hb : M+g p+1 < T (32*K) := by
      dsimp [T]
      nlinarith [sq_pos_of_pos hK]
    obtain ⟨l,hl,hlo,hhi⟩ := first_square (M+g p+1) _ hb
    let y := T l - (g p+1)
    have hy : g p + y+1 = T l := by dsimp [y]; omega
    have hgt : M < y := by dsimp [y]; omega
    refine ⟨p,hprev,by simpa [hp] using hx,?_,hall⟩
    have hg := greedy p y l hy (fun j hj => by have := hall j hj; omega)
    have hgap : 2 * l ≤ 64 * K := by omega
    omega
  choose n hn using step
  let u (i : Fin K) := g (n i)
  refine ⟨u,?_,?_,?_⟩
  · intro i j he
    have hn' : n i = n j := inj he
    have ha := hn i
    have hb := hn j
    dsimp at ha hb
    rw [hn'] at ha
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h | h | h
    · have := Nat.mul_le_mul_left (64*K) h; nlinarith
    · exact h
    · have := Nat.mul_le_mul_left (64*K) h; nlinarith
  · intro i; have := (hn i).1; dsimp [u]; nlinarith [Nat.mul_le_mul_left (64*K) i.isLt.le]
  · intro i
    have hu : u i ≤ 320*K^2 := by have := (hn i).1; dsimp [u]; nlinarith [Nat.mul_le_mul_left (64*K) i.isLt.le]
    obtain ⟨l,hl,hlo,hhi⟩ := first_square (u i) (26*K) (by dsimp [T]; nlinarith [sq_pos_of_pos hK])
    let f (j : Fin K) := T (l+j.val) - (u i + 1)
    have hf (j : Fin K) : u i + f j + 1 = T (l+j.val) := by have := Tmono.monotone (Nat.le_add_right l j.val); dsimp [f]; omega
    refine ⟨f,?_,fun j => ?_⟩
    · intro j b he
      have hh := hf j
      rw [he,hf] at hh
      exact Fin.ext (by have := Tmono.injective hh; omega)
    · have hb : f j < 64*K^2 := by
        have hj := j.isLt
        have hval := hf j
        change u i + f j + 1 = (l + j.val)^2 at hval
        change l^2 ≤ u i + 2*l at hhi
        have hmul := Nat.mul_le_mul hl (Nat.succ_le_of_lt hj)
        have hsq := Nat.mul_le_mul hj.le hj.le
        nlinarith [sq_pos_of_pos hK]
      refine ⟨hb,?_,l+j.val,hf j⟩
      by_contra h
      have hg := greedy (n i) (f j) (l+j.val) (hf j) (fun b _ he => h ⟨b,he⟩)
      have := (hn i).2.1
      nlinarith [sq_pos_of_pos hK,Nat.zero_le (64*K*i.val)]
lemma common_bound (G : Finset ℕ) {x z : ℕ} (h : x < z) (hg : ∀ w ∈ G, ∃ j l, T j = x+w+1 ∧ T l = z+w+1) : G.card ≤ (z-x).divisors.card := by
  classical
  have h' (w : ℕ) : ∃ j l, w ∈ G → T j = x+w+1 ∧ T l = z+w+1 := by
    by_cases hw : w ∈ G
    · rcases hg w hw with ⟨j,l,hjl⟩; exact ⟨j,l,fun _ => hjl⟩
    · exact ⟨0,0,by tauto⟩
  choose j l hl using h'
  let f (w : ℕ) := l w - j w
  have he (w : ℕ) (hw : w ∈ G) : 0 < f w ∧ f w*(l w+j w)=z-x := by
    rcases hl w hw with ⟨hj,hl⟩
    have hlt : j w < l w := Tmono.lt_iff_lt.mp (by omega)
    have hf : l w = f w + j w := by dsimp [f]; omega
    have hx := Nat.sub_add_cancel h.le
    change (l w)^2 = z+w+1 at hl
    change (j w)^2 = x+w+1 at hj
    rw [hf] at hl
    constructor
    · dsimp [f]; omega
    · rw [hf]; nlinarith
  calc G.card = (G.image f).card := (Finset.card_image_of_injOn (by
          intro w hw v hv hh
          change f w = f v at hh
          have h1 := he w hw
          have h2 := he v hv
          have hs : l w + j w = l v+j v := Nat.eq_of_mul_eq_mul_left h1.1 (by rw [h1.2,hh,h2.2])
          have h3 := hl w hw
          have h4 := hl v hv
          dsimp [f] at *
          have hj : j w = j v := by omega
          rw [hj] at h3; omega)).symm
       _ ≤ _ := Finset.card_le_card (by
         intro v hv; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
         exact Nat.mem_divisors.mpr ⟨⟨_,(he w hw).2.symm⟩,by omega⟩)
lemma covering (K D : ℕ) (hk : K > 0) (hd : D > 0) (F : ℕ → Finset ℕ) (S : Finset ℕ)
    (hS : ∀ i < K, F i ⊆ S) (hK : ∀ i < K, K ≤ (F i).card)
    (hD : ∀ i < K, ∀ j < i, (F i ∩ F j).card ≤ D) : K^2 ≤ 4*D*S.card := by
  classical
  let m := (K-1)/(2*D) + 1
  have hm : m ≤ K := by have := Nat.div_le_self (K-1) (2*D); dsimp [m]; omega
  have hlow : K ≤ 2*D*m := by dsimp [m]; have := Nat.mod_add_div (K-1) (2*D); have := Nat.mod_lt (K-1) (by omega : 0 < 2*D); nlinarith [Nat.sub_add_cancel hk]
  have hhigh {i : ℕ} (hi : i < m) : 2*(i*D) < K := by
    have hi' : i ≤ (K-1)/(2*D) := by change i < _+1 at hi; omega
    have := (Nat.le_div_iff_mul_le (by omega : 0 < 2*D)).mp hi'
    nlinarith [Nat.sub_add_cancel hk]
  let U (i : ℕ) := (Finset.range i).biUnion F
  have hu : ∀ i ≤ m, i*K ≤ 2*(U i).card := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have hi' : i < m := by omega
      have hsub : F i ∩ U i ⊆ (Finset.range i).biUnion (fun j => F i ∩ F j) := by
        intro x hx; rcases Finset.mem_inter.mp hx with ⟨hf,hx⟩
        rcases Finset.mem_biUnion.mp hx with ⟨j,hj,hx⟩
        exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_inter.mpr ⟨hf,hx⟩⟩
      have bound : (F i ∩ U i).card ≤ i*D := by
        calc _ ≤ _ := Finset.card_le_card hsub
             _ ≤ _ := Finset.card_biUnion_le
             _ ≤ ∑ _j ∈ Finset.range i, D := Finset.sum_le_sum (fun j hj => hD i (by omega) j (Finset.mem_range.mp hj))
             _ = _ := by simp
      have hsum := Finset.card_union_add_card_inter (F i) (U i)
      have hre : U (i+1) = F i ∪ U i := by simp [U,Finset.range_add_one]
      rw [hre]
      have := hK i (by omega); have := hhigh hi'; have := ih hi'.le
      nlinarith
  have hcard : (U m).card ≤ S.card := Finset.card_le_card (by
    intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨i,hi,hx⟩
    exact hS i (lt_of_lt_of_le (Finset.mem_range.mp hi) hm) hx)
  have := hu m le_rfl
  nlinarith [Nat.mul_le_mul_left K hlow,Nat.mul_le_mul_left (2*D) (hu m le_rfl),Nat.mul_le_mul_left (4*D) hcard]
lemma record_bound {g : ℕ → ℕ} (hz : g 0 = 0) (inj : Function.Injective g) (rule : Rule g) (K : ℕ) (hK : 0 < K)
    [DecidablePred (· ∈ Set.range g)] : K^2 ≤ 4*(Finset.range (641*K^2+1)).sup (fun n => n.divisors.card) * (chunk (· ∈ Set.range g) (64*K^2)).card := by
  classical
  obtain ⟨u,hu,h0,h1⟩ := records g hz inj rule K hK
  choose f hf hg using h1
  let G (i : Fin K) := Finset.univ.image (f i)
  let F (i : ℕ) := if h : i < K then G ⟨i,h⟩ else ∅
  let D := (Finset.range (641*K^2+1)).sup (fun n => n.divisors.card)
  have hD {x : ℕ} (hx : x ≤ 641*K^2) : x.divisors.card ≤ D := Finset.le_sup (f := (fun n : ℕ => n.divisors.card)) (Finset.mem_range.mpr (by omega))
  have hd := hD (x := 1) (by nlinarith [sq_pos_of_pos hK]); simp at hd
  apply covering _ _ hK hd F
  · intro i hi x hx
    simp only [F,dif_pos hi,G,Finset.mem_image] at hx
    obtain ⟨j,hj,rfl⟩ := hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hg _ _).1,(hg _ _).2.1⟩
  · intro i hi; simp [F,hi,G,Finset.card_image_of_injective _ (hf _)]
  · intro i hi j hj
    have hj' : j < K := by omega
    let I : Fin K := ⟨i,hi⟩
    let J : Fin K := ⟨j,hj'⟩
    have hne : u I ≠ u J := fun h => (by have := congrArg Fin.val (hu h); dsimp [I,J] at this; omega)
    have hedge {i : Fin K} {w : ℕ} (hw : w ∈ G i) : ∃ l, T l = u i + w+1 := by
      rcases Finset.mem_image.mp hw with ⟨j,hj,rfl⟩
      obtain ⟨l,hl⟩ := (hg i j).2.2
      exact ⟨l,hl.symm⟩
    simp only [F,dif_pos hi,dif_pos hj']
    change (G I ∩ G J).card ≤ D
    have hh {i j : Fin K} (h : u i < u j) : (G i ∩ G j).card ≤ D := by
      apply le_trans (common_bound _ h _)
      · apply hD; have := h0 j; have hsub := Nat.sub_le (u j) (u i); nlinarith
      · intro w hw; rcases Finset.mem_inter.mp hw with ⟨hi,hj⟩
        rcases hedge hi with ⟨l,hl⟩; rcases hedge hj with ⟨v,hv⟩; exact ⟨l,v,hl,hv⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact hh h
    · simpa [Finset.inter_comm] using hh h

lemma power_vs_exp (r : ℕ) : ∃ C : ℕ, ∀ e : ℕ, (e+1)^r ≤ C * 2^e := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt r (by norm_num : (1:ℝ) < 2)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  refine ⟨(N+2)^r+2, fun e => ?_⟩
  by_cases he : N ≤ e+1
  · have hx := hN (e+1) he
    change (((e+1 : ℕ) : ℝ)^r / 2^(e+1)) < 1 at hx
    rw [div_lt_one (by positivity),pow_succ] at hx
    have hcast : (e+1)^r < 2^e * 2 := by exact_mod_cast hx
    exact hcast.le.trans (by rw [Nat.mul_comm (2^e)]; exact Nat.mul_le_mul_right _ (by omega))
  · exact (Nat.pow_le_pow_left (by omega : e+1 ≤ N+2) _).trans (by
      have hx : 1 ≤ (2:ℕ)^e := Nat.one_le_pow _ _ (by decide)
      nlinarith [Nat.mul_le_mul_left ((N+2)^r+2) hx])
lemma tau_subpower (r : ℕ) : ∃ C : ℕ, ∀ n : ℕ, 0 < n → n.divisors.card^r ≤ C*n := by
  obtain ⟨D,hD⟩ := power_vs_exp r
  let B := 2^r
  let f (p : ℕ) := if p < B then max 1 D else 1
  refine ⟨(max 1 D)^B, fun n hn => ?_⟩
  have hl (p : ℕ) (hp : p ∈ n.primeFactors) : (n.factorization p+1)^r ≤ f p * p^(n.factorization p) := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    let e := n.factorization p
    change (e+1)^r ≤ f p * p^e
    by_cases h : p < B
    · simp only [f,if_pos h]
      exact (hD e).trans (Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_left hprime.two_le _))
    · simp only [f,if_neg h,one_mul]
      calc (e+1)^r ≤ ((2:ℕ)^e)^r := Nat.pow_le_pow_left (by have := @Nat.lt_two_pow_self e; omega) _
           _ = B^e := by simp [B,←pow_mul,Nat.mul_comm]
           _ ≤ p^e := Nat.pow_le_pow_left (by omega) _
  rw [Nat.card_divisors hn.ne',←Finset.prod_pow]
  calc _ ≤ ∏ p ∈ n.primeFactors, (f p * p^(n.factorization p)) := Finset.prod_le_prod' hl
       _ = (∏ p ∈ n.primeFactors, f p) * n := by rw [Finset.prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hn.ne']
       _ ≤ _ := Nat.mul_le_mul_right _ (by
         have hfu : (∏ p ∈ Finset.range B, f p) = ∏ p ∈ n.primeFactors ∪ Finset.range B, f p := Finset.prod_subset (by simp) (by
           intro p hp hp'; have := Finset.mem_range.not.mp hp'; simp [f,this])
         calc (∏ p ∈ n.primeFactors, f p) ≤ ∏ p ∈ n.primeFactors ∪ Finset.range B, f p := Finset.prod_le_prod_of_subset_of_one_le (by simp) (by intros; omega) (by intro p hp hpn; simp only [f]; split <;> omega)
              _ = ∏ p ∈ Finset.range B, f p := hfu.symm
              _ = (max 1 D)^B := by
                calc _ = ∏ _p ∈ Finset.range B, max 1 D := Finset.prod_congr rfl (fun p hp => if_pos (Finset.mem_range.mp hp))
                     _ = _ := by simp)

lemma subpower_promote (b : ℕ → ℕ) (hs : ∀ K, 0 < K → b (K^2) ≤ (b K)^2)
    (hL : ∀ r : ℕ, ∃ C : ℕ, ∀ K, 0 < K → (K^2)^r ≤ C * K^2 * (b K)^r) : ∀ K, K^2 ≤ b K := by
  intro k
  by_contra! h
  have hk : 0 < k := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at h
  have limit_ratio {x y : ℕ} (h : x < y) (A : ℕ) : ∃ r : ℕ, A * x^r < y^r := by
    have hy : (0:ℝ) < y := by exact_mod_cast (by omega : 0 < y)
    have H := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0:ℝ) ≤ (x:ℝ)/y) ((div_lt_one hy).2 (by exact_mod_cast h))
    have H1 := H.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/((A:ℝ)+1)))
    obtain ⟨r,hr⟩ := H1.exists
    rw [div_pow] at hr
    have hh := (div_lt_div_iff₀ (pow_pos hy r) (by positivity)).mp hr
    exact ⟨r,by exact_mod_cast (show (A:ℝ)*x^r < (y:ℝ)^r by nlinarith [show (0:ℝ) ≤ (x:ℝ)^r by positivity])⟩
  obtain ⟨r,hr⟩ := limit_ratio h (k^2)
  obtain ⟨C,hC⟩ := hL r
  obtain ⟨m,hm⟩ := limit_ratio hr C
  have iter (i : ℕ) : b (k^(2^i)) ≤ (b k)^(2^i) := by
    induction i with
    | zero => simp
    | succ i ih => simp only [pow_succ (2:ℕ) i,pow_mul]; exact (hs _ (by positivity)).trans (Nat.pow_le_pow_left ih _)
  let M := 2^m
  have hM : m ≤ M := Nat.lt_two_pow_self.le
  have hx := hC (k^M) (by positivity)
  have hxy := Nat.mul_le_mul_left (C*(k^M)^2) (Nat.pow_le_pow_left (iter m) r)
  have hh : ((k^2)^r)^M ≤ C * (k^2*(b k)^r)^M := by
    calc ((k^2)^r)^M = ((k^M)^2)^r := by ring
         _ ≤ _ := hx.trans hxy
         _ = _ := by ring
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hM
  rw [hd,pow_add,pow_add] at hh
  have hyp : 0 < ((k^2)^r)^d := by positivity
  have hh' := Nat.mul_lt_mul_of_pos_right hm hyp
  have hle := Nat.pow_le_pow_left hr.le d
  nlinarith [Nat.mul_le_mul_left (C*(k^2*b k^r)^m) hle]
lemma full_dims (H : ℕ → ℕ) (rec : ∀ K, K>0 → K^2 ≤ 4*(Finset.range (641*K^2+1)).sup (fun n => n.divisors.card) * H (64*K^2)) : ∀ r : ℕ, ∃ C : ℕ, ∀ K, 0 < K → (K^2)^r ≤ C*K^2*(H (64*K^2)+8*K)^r := by
  intro r
  obtain ⟨C,hC⟩ := tau_subpower r
  refine ⟨4^r*(C+1)*641,fun K hK => ?_⟩
  let F := Finset.range (641*K^2+1)
  let D := F.sup (fun n => n.divisors.card)
  have hf : F.Nonempty := ⟨0,Finset.mem_range.mpr (by omega)⟩
  obtain ⟨x,hx,he⟩ := Finset.exists_mem_eq_sup F hf (fun n : ℕ => n.divisors.card)
  have hD : D^r ≤ (C+1)*(641*K^2) := by
    change (F.sup _)^r ≤ _
    rw [he]
    rcases x with _ | x
    · simp only [Nat.divisors_zero,Finset.card_empty]; cases r with
      | zero => simp only [pow_zero]; exact Nat.succ_le_of_lt (by positivity)
      | succ r => simp
    · have := Finset.mem_range.mp hx
      exact (hC _ (by omega)).trans (Nat.mul_le_mul (by omega) (by omega))
  calc (K^2)^r ≤ (4*D*H (64*K^2))^r := Nat.pow_le_pow_left (rec K hK) r
       _ = 4^r*D^r*(H (64*K^2))^r := by simp [mul_pow]
       _ ≤ 4^r*((C+1)*(641*K^2))*(H (64*K^2)+8*K)^r := by gcongr; omega
       _ = _ := by ring
lemma positive_hits (H : ℕ → ℕ) (hmono : Monotone H) (hp : ∀ N, H (N^2) ≤ 4*N+3+(H (4*N+3))^2)
    (rec : ∀ K, K>0 → K^2 ≤ 4*(Finset.range (641*K^2+1)).sup (fun n => n.divisors.card) * H (64*K^2)) : ∃ M, ∀ n ≥ M, n ≤ 512*H n := by
  let b (k : ℕ) := H (64*k^2)+8*k
  have hb := subpower_promote b (by
    intro K hK
    let n := 8*K^2
    have hT : 64*(K^2)^2 ≤ n^2 := by dsimp [n]; ring_nf; rfl
    have hS : 4*n+3 ≤ 64*K^2 := by dsimp [n]; nlinarith [sq_pos_of_pos hK]
    have hh := (hmono hT).trans (hp n)
    have hsq := Nat.pow_le_pow_left (hmono hS) 2
    dsimp [n] at hh hsq
    dsimp [b]; nlinarith [sq_pos_of_pos hK,Nat.zero_le (H (64*K^2)*K)]) (full_dims H rec)
  refine ⟨64*32^2, fun n hn => ?_⟩
  let k := (n/64).sqrt
  have h1 := Nat.sqrt_le (n/64)
  have h2 := Nat.lt_succ_sqrt (n/64)
  change k*k ≤ n/64 at h1
  change n/64 < (k+1)*(k+1) at h2
  have h2' : n < 64*((k+1)*(k+1)) := by omega
  have hk : 32 ≤ k := by by_contra! hh; have := Nat.mul_le_mul (by omega : k+1 ≤ 32) (by omega : k+1 ≤ 32); omega
  have h3 : 64*k^2 ≤ n := by rw [sq]; omega
  have h4 := hmono h3
  have h5 := hb k; dsimp [b] at h5
  nlinarith [Nat.mul_le_mul_left k hk]

/-- A positive linear count of all visited numbers implies a positive linear
count in either specified parity, using the adjacent-row pair estimate. -/
lemma parity_hits (H P : ℕ → ℕ) (hmono : Monotone P)
    (hH : ∃ M, ∀ n ≥ M, n ≤ 512 * H n)
    (hp : ∀ N, H (N^2) ≤ 4*N+3 + 2*(4*N+3)*P (4*N+3)) :
    ∃ M, ∀ n ≥ M, n ≤ 163840 * P n := by
  obtain ⟨M, hM⟩ := hH
  refine ⟨max (8*5120) (8*M), fun n hn => ?_⟩
  let N := n / 8
  have hbig : 5120 ≤ N := by
    have := (le_max_left (8 * 5120) (8 * M)).trans hn
    omega
  have hbase : M ≤ N := by
    have := (le_max_right (8 * 5120) (8 * M)).trans hn
    omega
  have hle : 4*N+3 ≤ n := by omega
  have hbound : 4*N+3 ≤ 5*N := by omega
  have hN : 0 < N := by omega
  have hNsq : M ≤ N^2 := by
    apply hbase.trans
    nlinarith [Nat.mul_le_mul_left N (show 1 ≤ N by omega)]
  have hpar := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hbound) (hmono hle)
  have hu := (hM _ hNsq).trans (Nat.mul_le_mul_left 512 (hp N))
  have hdiv : N ≤ 2560 + 5120 * P n := by
    refine Nat.le_of_mul_le_mul_right ?_ hN
    nlinarith
  have hnN : n ≤ 16*N := by omega
  nlinarith

/-- Sum a linear lower bound on the missing-count function along the square row lengths. -/
lemma lower_sum (D : ℕ → ℕ) (q j c M K : ℕ)
    (h : ∀ i, M ≤ i → i ≤ 2*K → j*i+c ≤ q*D i) :
    j*K^2+c*K ≤ q*(∑ k ∈ Finset.range K, D (2*k+1)) + M*(j*M+c) := by
  induction K with
  | zero => simp
  | succ k ih =>
    by_cases hk : M ≤ 2*k+1
    · have h1 := h (2*k+1) hk (by omega)
      have h2 := ih (fun i hi hi' => h i hi (by omega))
      rw [Finset.sum_range_succ]
      nlinarith
    · have hsmall : k+1 ≤ M := by omega
      have hpow := Nat.pow_le_pow_left hsmall 2
      apply le_trans _ (Nat.le_add_left _ _)
      nlinarith [Nat.mul_le_mul_left j hpow,Nat.mul_le_mul_left c hsmall]

/-- A finite set of sixteen missing values forces a positive lower density of missing values. -/
lemma seed (D : ℕ → ℕ) (hm : Monotone D) (h16 : ∃ M, 16 ≤ D M)
    (loss : ∀ K, (∑ k ∈ Finset.range K, D (2*k+1)) ≤ D (K^2)+4*K+3) :
    ∃ q > 0, ∃ M, ∀ n ≥ M, n ≤ q*D n := by
  obtain ⟨M,hM⟩ := h16
  let L := (M+16)^2+16
  let q := T L+1
  have hq : 1 ≤ q := Nat.succ_pos _
  refine ⟨q,hq,M,fun n hn => ?_⟩
  suffices hh : ∀ n, M ≤ n → n+12*q ≤ q*D n by have := hh n hn; omega
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    by_cases hsmall : x ≤ q
    · have hd := hm hx
      nlinarith [Nat.mul_le_mul_left q (hM.trans hd)]
    obtain ⟨k,h1,h2⟩ := row x
    have hk : L ≤ k := by
      by_contra! h
      have := Tmono.monotone (show k+1 ≤ L by omega)
      dsimp [q] at hsmall
      omega
    have hk' : 16 ≤ k := by dsimp [L] at hk; omega
    have hkx : 2*k < x := by
      change k^2 ≤ x at h1
      nlinarith [Nat.mul_le_mul_left k hk']
    have hl := lower_sum D q 1 (12*q) M k (fun i hi hi' => by simpa using ih i (by omega) hi)
    have he : M*(M+12*q) ≤ q*k := by
      have hMsq : M*M ≤ q*(M*M) := by simpa using Nat.mul_le_mul_right (M*M) hq
      dsimp [L] at hk
      nlinarith [Nat.mul_le_mul_left q hk]
    have h4 := Nat.mul_le_mul_left q (loss k)
    have h5 := Nat.mul_le_mul_left q (hm h1)
    rw [T_succ] at h2
    change x < k^2+2*k+1 at h2
    change q * D (k^2) ≤ q * D x at h5
    nlinarith [Nat.mul_le_mul_right k hq,Nat.mul_le_mul_left q hk']

/-- Every sufficiently large collection of initial rows collects a positive quadratic contribution from
opposite-parity pairs of hits and misses. Iterating the density improvement
would eventually require more missing integers than there are integers. -/
lemma boost (H D : ℕ → ℕ) (hmono : Monotone D) (hbound : ∀ x, D x ≤ x)
    (hs : ∃ q > 0, ∃ M, ∀ n ≥ M, n ≤ q*D n)
    (hh : ∃ M, ∀ n ≥ M, n ≤ 163840*H n)
    (loss : ∀ K B, (∑ k ∈ Finset.range K,D (2*k+1))+H B*(D K/2-(2*B+3))
      ≤ D (K^2)+(4*K+3)) : False := by
  obtain ⟨q,hq,M,hM⟩ := hs
  obtain ⟨L,hL⟩ := hh
  let Q := 2*(10485760*q)*(4*q)
  let Z := M + 32*q*(L+3)
  have hbonus (K : ℕ) (hk : Z ≤ K) :
      ∃ B, 2*K^2 ≤ Q*(H B*(D K/2-(2*B+3))) := by
    let B := K/(32*q)
    have hlow : B*(32*q) ≤ K := Nat.div_mul_le_self _ _
    have hhigh : K < (B+1)*(32*q) := by
      simpa [B,mul_comm] using (Nat.lt_mul_div_succ K (by omega : 0 < 32*q))
    have hL' : L+3 ≤ B :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by dsimp [Z] at hk; nlinarith)
    have hDK := hM K (by dsimp [Z] at hk; omega)
    have hB := hL B (by omega)
    have h1 : K ≤ (10485760*q)*H B := by
      nlinarith [Nat.mul_le_mul_left (64*q) hB, Nat.mul_le_mul_left (32*q) (show 1 ≤ B by omega)]
    have haux : D K ≤ 2*(D K/2-(2*B+3)) + 4*B + 7 := by omega
    have h3 : K ≤ 4*q*(D K/2-(2*B+3)) := by
      nlinarith [Nat.mul_le_mul_left q haux, Nat.mul_le_mul_left q (show 3 ≤ B by omega)]
    exact ⟨B,by dsimp [Q]; nlinarith [Nat.mul_le_mul h1 h3]⟩
  have growth (j : ℕ) : ∃ M, ∀ n ≥ M, j*n ≤ Q*D n := by
    induction j with
    | zero => exact ⟨0,by simp⟩
    | succ j ih =>
      obtain ⟨M,hM⟩ := ih
      let A := Z+8*(j*M*M+j+Q+10)
      refine ⟨T A,fun n hn => ?_⟩
      obtain ⟨K,h1,h2⟩ := row n
      have hk : A ≤ K := by
        by_contra! h
        have := Tmono.monotone (show K+1 ≤ A by omega)
        omega
      obtain ⟨B,hB⟩ := hbonus K (by dsimp [A] at hk; omega)
      have h3 := lower_sum D Q j 0 M K (fun i hi _ => by simpa using hM i hi)
      have h4 := Nat.mul_le_mul_left Q (loss K B)
      have h5 := Nat.mul_le_mul_left Q (hmono h1)
      have h6 : n ≤ K^2 + 2*K := by rw [T_succ] at h2; unfold T at h2; omega
      have h7 := Nat.mul_le_mul_left j h6
      have h8 : 8*(j*M*M+j+Q+10) ≤ K := by dsimp [A] at hk; omega
      have hK : 1 ≤ K := by omega
      have hq : Q ≤ Q*K := by simpa using Nat.mul_le_mul_left Q hK
      have hm : j*M*M ≤ j*M*M*K := by simpa using Nat.mul_le_mul_left (j*M*M) hK
      unfold T at h5
      nlinarith [Nat.mul_le_mul_right K h8,Nat.zero_le (j*M*M*K),Nat.zero_le (j*K),Nat.zero_le (Q*K)]
  obtain ⟨M,hM⟩ := growth (Q+1)
  have h := hM (M+1) (by omega)
  nlinarith [Nat.mul_le_mul_left Q (hbound (M+1))]

/-- Every injective sequence starting at zero and obeying the greedy square rule is surjective. -/
lemma all_hit (g : ℕ → ℕ) (h0 : g 0 = 0) (hi : Function.Injective g)
    (hg : Rule g) : Function.Surjective g := by
  classical
  let V (x : ℕ) := x ∈ Set.range g
  let H (n : ℕ) := (chunk V n).card
  let D (n : ℕ) := (chunk (fun x => ¬ V x) n).card
  let P (r n : ℕ) := (chunk (fun x => V x ∧ x % 2 = r) n).card
  obtain ⟨s, hs, h⟩ := succ_map g hi hg
  have hr := pair_rule (V := V) h
  have hh := positive_hits H (mono_count V) (fun N => count_pairs N V s hs hr)
    (fun K hK => record_bound h0 hi hg K hK)
  have hpar (r : ℕ) (hr' : r < 2) : ∃ M, ∀ n ≥ M, n ≤ 163840 * P r n :=
    parity_hits H (P r) (mono_count _) hh (fun N => count_pairs_parity N V s hs hr r hr')
  obtain ⟨m0, hm0⟩ := hpar 0 (by decide)
  obtain ⟨m1, hm1⟩ := hpar 1 (by decide)
  have hmin : ∃ M, ∀ n ≥ M, n ≤ 163840 * min (P 0 n) (P 1 n) := by
    refine ⟨max m0 m1, fun n hn => ?_⟩
    rcases le_total (P 0 n) (P 1 n) with h | h
    · rw [min_eq_left h]
      exact hm0 n ((le_max_left _ _).trans hn)
    · rw [min_eq_right h]
      exact hm1 n ((le_max_right _ _).trans hn)
  have hl := loss_min V s hs hr
  intro m
  by_contra hm
  have h16 : ∃ M, 16 ≤ D M := seed_card (V := V) hs h (m := m) hm
  have hseed := seed D (mono_count _) h16 (fun K => by
    have hx := hl K 0
    change (∑ k ∈ Finset.range K, D (2*k+1)) + _ ≤ D (K^2)+4*K+3 at hx
    omega)
  exact boost (fun n => min (P 0 n) (P 1 n)) D (mono_count _)
    (fun n => (Finset.card_filter_le _ _).trans (Finset.card_range _).le) hseed hmin hl


end SquareMean

namespace MeanBijection
open OMA.S_oeis_a259260

-- Recurrence from #152952, with a single characterization of the used prefix.
lemma a_succ_succ (n : ℕ) :
    a (n + 2) = sInf {m : ℕ | 0 < m ∧ m ∉ pre n ∧ ∃ s : ℕ, (pre n).getLastD 0 + m = 2 * s ^ 2} := by
  show (pre n ++ [_]).getLastD 0 = _
  rw [List.getLastD_concat]

lemma pre_succ (n : ℕ) : pre (n + 1) = pre n ++ [a (n + 2)] := by
  rw [a_succ_succ]
  rfl

lemma last_pre (n : ℕ) : (pre n).getLastD 0 = a (n + 1) := rfl

lemma a_one : a 1 = 1 := rfl

private lemma used_iff (j m : ℕ) :
    m ∈ pre j ↔ ∃ i ≤ j, a (i+1) = m := by
  induction j with
  | zero => simp [pre,a_one,eq_comm]
  | succ j ih =>
    rw [pre_succ, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨i,hi,he⟩ | he)
      · exact ⟨i, hi.trans j.le_succ, he⟩
      · exact ⟨j+1,le_rfl,he.symm⟩
    · rintro ⟨i,hi,he⟩
      rcases hi.eq_or_lt with h|h
      · subst i
        exact Or.inr he.symm
      · exact Or.inl ⟨i, Nat.le_of_lt_succ h, he⟩

-- A square beyond the sum of the used values provides a candidate (#192534).
private lemma chosen (j : ℕ) :
    0 < a (j+2) ∧ a (j+2) ∉ pre j ∧ ∃ s, a (j+1) + a (j+2) = 2*s^2 := by
  rw [a_succ_succ, ← last_pre]
  refine Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ pre j ∧ ∃ t, (pre j).getLastD 0 + m = 2*t^2}) ?_
  let B := (pre j).toFinset.sum id
  let t := (pre j).getLastD 0 + B + 1
  have ht : (pre j).getLastD 0 + B + 1 ≤ t^2 := by
    simpa only [pow_two] using Nat.le_mul_self t
  refine ⟨2*t^2 - (pre j).getLastD 0, by omega, ?_, t, by omega⟩
  intro hmem
  have h := Finset.single_le_sum (fun i _ => Nat.zero_le (id i)) (List.mem_toFinset.mpr hmem)
  change 2*t^2 - (pre j).getLastD 0 ≤ B at h
  omega

private lemma odd_term (j : ℕ) : Odd (a (j+1)) := by
  induction j with
  | zero => rw [a_one]; decide
  | succ j ih =>
    change Odd (a (j+2))
    obtain ⟨s,hs⟩ := (chosen j).2.2
    rw [Nat.odd_iff] at ih ⊢
    omega

private lemma normalized :
    ∃ g : ℕ → ℕ, (∀ i, a (i+1) = 2*g i+1) ∧ Function.Bijective g := by
  choose g hg using odd_term
  have start : g 0 = 0 := by have := hg 0; rw [a_one] at this; omega
  have apart (i j : ℕ) (h : i < j) : g i ≠ g j := by
    intro e
    cases j with
    | zero => omega
    | succ j =>
      exact (chosen j).2.1 ((used_iff _ _).mpr
        ⟨i, Nat.le_of_lt_succ h, by rw [hg i,e]; exact (hg (j+1)).symm⟩)
  have inj : Function.Injective g := by
    intro i j h
    exact le_antisymm (le_of_not_gt fun h' => apart j i h' h.symm)
      (le_of_not_gt fun h' => apart i j h' h)
  have rule : SquareMean.Rule g := by
    intro n y k hk fresh
    have bound : a (n+2) ≤ 2*y+1 := by
      rw [a_succ_succ]
      apply Nat.sInf_le
      refine ⟨by omega, ?_, k, ?_⟩
      · intro h
        obtain ⟨i,hi,e⟩ := (used_iff _ _).mp h
        exact fresh i hi (by rw [hg i] at e; omega)
      · rw [last_pre,hg]
        unfold SquareMean.T at hk
        omega
    have next : a (n+2) = 2*g (n+1)+1 := hg (n+1)
    omega
  exact ⟨g,hg,inj,SquareMean.all_hit g start inj rule⟩

end MeanBijection

open OMA.S_oeis_a259260

theorem OMA.solution : type_of% @OMA.S_oeis_a259260.main := by
  obtain ⟨g, hg, inj, surj⟩ := MeanBijection.normalized
  refine ⟨?_, ?_, ?_⟩
  · rintro (_|i) h
    · exact (Nat.not_succ_le_zero _ h).elim
    · exact ⟨g i,hg i⟩
  · intro i hi j hj eq
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    obtain ⟨u,rfl⟩ : ∃ u, i = u+1 := ⟨i-1,by omega⟩
    obtain ⟨v,rfl⟩ : ∃ v, j = v+1 := ⟨j-1,by omega⟩
    rw [hg,hg] at eq
    exact congrArg Nat.succ (inj (by omega : g u = g v))
  · rintro m ⟨z,hz⟩
    obtain ⟨i,rfl⟩ := surj z
    exact ⟨i+1,Nat.succ_pos _,(hg i).trans hz.symm⟩
