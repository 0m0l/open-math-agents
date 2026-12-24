import OMAStatements.S_mo_146359

/-!
# A group algebra sieve for the signed partition product

David S. Newman posed the problem at https://mathoverflow.net/questions/146359.
QYshen-0521 contributed this reduction with OpenAI Codex.

Let G be the binary vector space on pairs (part size, positive multiplicity).
A partition contributes the basis element of ℤ[G] indexed by its set of
pairs. Write X for the sum over all a partitions of a given degree. Every
integer character takes X to an integer of the form 2r−a with 0 ≤ r ≤ a.
The polynomial P multiplies the factors (a−2j)²−X² for 0 ≤ j < ⌊a/2⌋.
It kills exactly the character values outside {−1,0,1}.

Thus the two subproblems require only arithmetic in a group algebra. For any
fixed cutoff the supports are finite, and basis multiplication is symmetric
difference. H1 is nonvanishing for the degrees requiring exact cancellation.
H2 asks whether multiplying by one further odd-count sieve preserves
nonvanishing. This matters since the group algebra has zero divisors.

The key fact is detection of a nonzero product by a single character.
Apply Dedekind independence to evaluation maps on the monoid of characters,
using the coordinate characters to separate elements of G. Compactness
then supplies a common signing for all degrees. The converse is proved
as well, so the sieve introduces no additional conjectural restrictions.
-/

namespace OMA.R_mo_146359_R1

open Finset OMA.S_mo_146359
open scoped BigOperators

private lemma detect (G : Type) [AddCommMonoid G]
    (sep : ∀ g h : G, g ≠ h → ∃ c : Multiplicative G →* ℤ,
      c (Multiplicative.ofAdd g) ≠ c (Multiplicative.ofAdd h))
    (x : AddMonoidAlgebra ℤ G) (hx : x ≠ 0) :
    ∃ c : Multiplicative G →* ℤ, AddMonoidAlgebra.lift ℤ ℤ G c x ≠ 0 := by
  classical
  by_contra! h
  let C := Multiplicative G →* ℤ
  let f (g : G) : C →* ℤ :=
    { toFun := fun c => c (Multiplicative.ofAdd g)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have inj : Function.Injective f := by
    intro g g' he
    by_contra hn
    obtain ⟨c, hc⟩ := sep g g' hn
    exact hc (congrArg (fun a : C →* ℤ => a c) he)
  have li : LinearIndependent ℤ (fun g : G => (f g : C → ℤ)) :=
    (linearIndependent_monoidHom C ℤ).comp f inj
  have hc : x.coeff = 0 := linearIndependent_iff.mp li _ (by
    funext c
    have he := h c
    rw [AddMonoidAlgebra.lift_apply] at he
    rw [Finsupp.linearCombination_apply]
    simpa [Finsupp.sum, f] using he)
  apply hx
  ext g
  simp [hc]

private lemma separates (g h : ℕ × ℕ →₀ ZMod 2) (hne : g ≠ h) :
    ∃ c : Multiplicative (ℕ × ℕ →₀ ZMod 2) →* ℤ,
      c (Multiplicative.ofAdd g) ≠ c (Multiplicative.ofAdd h) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, g i ≠ h i := by
    by_contra! e
    exact hne (Finsupp.ext e)
  let s (x : ZMod 2) : ℤ := if x = 0 then 1 else -1
  have hm : ∀ x y : ZMod 2, s (x+y) = s x * s y := by decide
  have hj : ∀ x y : ZMod 2, x ≠ y → s x ≠ s y := by decide
  refine ⟨{ toFun := fun a => s (a.toAdd i)
            map_one' := ?_
            map_mul' := ?_ }, hj _ _ hi⟩
  · simp [s]
  · intro a b
    change s ((a.toAdd + b.toAdd) i) = _
    exact hm _ _

private lemma is_sign (c : Multiplicative (ℕ × ℕ →₀ ZMod 2) →* ℤ)
    (g : ℕ × ℕ →₀ ZMod 2) :
    c (Multiplicative.ofAdd g) = 1 ∨ c (Multiplicative.ofAdd g) = -1 := by
  have he : g+g = 0 := by
    ext i
    exact (show ∀ t : ZMod 2, t+t=0 by decide) _
  have hs : c (Multiplicative.ofAdd g) ^ 2 = 1 := by
    rw [pow_two, ← map_mul]
    change c (Multiplicative.ofAdd (g+g)) = 1
    rw [he]
    exact map_one c
  exact sq_eq_one_iff.mp hs

private lemma globalize
    (h : ∀ N : ℕ, ∃ s : ℕ → ℕ → Bool, ∀ n < N,
      signedCoefficient s n ∈ ({-1, 0, 1} : Finset ℤ)) :
    ∃ s : ℕ → ℕ → Bool, ∀ n, signedCoefficient s n ∈ ({-1, 0, 1} : Finset ℤ) := by
  let T (n : ℕ) : Set (ℕ → ℕ → Bool) :=
    {s | signedCoefficient s n ∈ ({-1, 0, 1} : Finset ℤ)}
  have tc (n : ℕ) : IsClosed (T n) := by
    have hf : Continuous (fun s => signedCoefficient s n) := by
      unfold signedCoefficient
      apply continuous_finsetSum
      intro p _
      apply continuous_finsetProd
      intro k _
      exact (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℤ) else -1)).comp
        ((continuous_apply _).comp (continuous_apply k))
    exact (isClosed_discrete (↑({-1,0,1} : Finset ℤ) : Set ℤ)).preimage hf
  let t (N : ℕ) := ⋂ n < N, T n
  have htd (N : ℕ) : t (N+1) ⊆ t N := by
    intro s hs
    simp only [t, Set.mem_iInter] at *
    exact fun n hn => hs n (by omega)
  have htn (N : ℕ) : (t N).Nonempty := by
    simpa [t, Set.nonempty_def, T] using h N
  have htc (N : ℕ) : IsClosed (t N) :=
    isClosed_iInter fun n => isClosed_iInter fun _ => tc n
  obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    t htd htn (htc 0).isCompact htc
  simp only [t, T, Set.mem_iInter, Set.mem_ofPred_eq] at hs
  exact ⟨s, fun n => hs (n+1) n (by omega)⟩

private lemma counts (α : Type) [Fintype α] (f : α → ℤ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) :
    ∃ r : ℕ, r ≤ Fintype.card α ∧ ∑ i, f i = 2 * (r : ℤ) - Fintype.card α := by
  classical
  refine ⟨(univ.filter (fun i => f i = 1)).card, card_le_card (filter_subset _ _), ?_⟩
  have he (i : α) : f i = 2 * (if f i = 1 then 1 else 0) - 1 := by
    rcases hf i with h | h <;> simp [h]
  calc
    _ = ∑ i, (2 * (if f i = 1 then (1 : ℤ) else 0) - 1) :=
      sum_congr rfl (fun i _ => he i)
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, sum_boole]; simp

private lemma balanced (a r : ℕ) (hr : r ≤ a) (s : ℤ) (hs : s = 2 * (r : ℤ) - a)
    (he : ∀ j < a / 2, ((a : ℤ) - 2 * (j : ℤ)) ^ 2 - s ^ 2 ≠ 0) :
    s ∈ ({-1, 0, 1} : Finset ℤ) := by
  have lo : -1 ≤ s := by
    by_contra! hn
    apply he r (by omega)
    rw [hs]
    ring
  have hi : s ≤ 1 := by
    by_contra! hn
    apply he (a - r) (by omega)
    rw [hs, Nat.cast_sub hr]
    ring
  simp only [mem_insert, mem_singleton]
  omega

/-- Simultaneous nonvanishing on the even partition counts. -/
def H1 : Prop :=
  let G := ℕ × ℕ →₀ ZMod 2
  let R := AddMonoidAlgebra ℤ G
  let a := fun n : ℕ => Fintype.card (Nat.Partition n)
  let X := fun n : ℕ => ∑ p : Nat.Partition n, ∏ k ∈ p.parts.toFinset,
    (AddMonoidAlgebra.single (Finsupp.single (k, p.parts.count k) 1 : G) 1 : R)
  let P := fun n : ℕ => ∏ j ∈ range (a n / 2),
    (((a n : R) - 2 * (j : R)) ^ 2 - X n ^ 2)
  ∀ N, (∏ n ∈ (range N).filter (fun i => a i % 2 = 0), P n) ≠ 0

/-- Preserve nonvanishing while adjoining one odd partition count. -/
def H2 : Prop :=
  let G := ℕ × ℕ →₀ ZMod 2
  let R := AddMonoidAlgebra ℤ G
  let a := fun n : ℕ => Fintype.card (Nat.Partition n)
  let X := fun n : ℕ => ∑ p : Nat.Partition n, ∏ k ∈ p.parts.toFinset,
    (AddMonoidAlgebra.single (Finsupp.single (k, p.parts.count k) 1 : G) 1 : R)
  let P := fun n : ℕ => ∏ j ∈ range (a n / 2),
    (((a n : R) - 2 * (j : R)) ^ 2 - X n ^ 2)
  ∀ N m, m < N → a m % 2 = 1 →
    let Y := ∏ n ∈ (range N).filter (fun i => a i % 2 = 0 ∨ i < m), P n
    Y ≠ 0 → P m * Y ≠ 0

/-- Every balanced signing also forces both arithmetic conditions. -/
theorem necessary (s : ℕ → ℕ → Bool)
    (good : ∀ n, signedCoefficient s n ∈ ({-1, 0, 1} : Finset ℤ)) : H1 ∧ H2 := by
  classical
  let G := ℕ × ℕ →₀ ZMod 2
  let R := AddMonoidAlgebra ℤ G
  let a := fun n : ℕ => Fintype.card (Nat.Partition n)
  let X := fun n : ℕ => ∑ p : Nat.Partition n, ∏ k ∈ p.parts.toFinset,
    (AddMonoidAlgebra.single (Finsupp.single (k, p.parts.count k) 1 : G) 1 : R)
  let P := fun n : ℕ => ∏ j ∈ range (a n / 2),
    (((a n : R) - 2 * (j : R)) ^ 2 - X n ^ 2)
  let w (i : ℕ × ℕ) : ZMod 2 := if s i.1 i.2 then 0 else 1
  let L := Finsupp.linearCombination (ZMod 2) w
  let v (x : ZMod 2) : ℤ := if x = 0 then 1 else -1
  have hm : ∀ x y : ZMod 2, v (x+y) = v x * v y := by decide
  let c : Multiplicative G →* ℤ :=
    { toFun := fun g => v (L g.toAdd)
      map_one' := by simp [v]
      map_mul' := by
        intro g h
        change v (L (g.toAdd + h.toAdd)) = _
        rw [map_add, hm] }
  let ψ := AddMonoidAlgebra.lift ℤ ℤ G c
  have hv (k j : ℕ) : c (Multiplicative.ofAdd (Finsupp.single (k,j) 1 : G)) =
      if s k j then (1 : ℤ) else -1 := by
    change v (L (Finsupp.single (k,j) 1)) = _
    dsimp only [L]
    rw [Finsupp.linearCombination_single, one_smul]
    cases h : s k j <;> simp [w, v, h]
  have hx (n : ℕ) : ψ (X n) = signedCoefficient s n := by
    simp only [X, signedCoefficient, map_sum, map_prod, hv,
      ψ, AddMonoidAlgebra.lift_single, one_smul]
  have hp (n : ℕ) : ψ (P n) ≠ 0 := by
    simp only [P, map_prod, map_sub, map_pow, map_natCast, map_mul, map_ofNat, hx]
    apply prod_ne_zero_iff.mpr
    intro j hj
    rw [mem_range] at hj
    have h : (2 : ℤ) ≤ (a n : ℤ) - 2 * (j : ℤ) := by omega
    have hb := good n
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with hh | hh | hh <;> rw [hh] <;> nlinarith only [h]
  have ht (t : Finset ℕ) : ψ (∏ n ∈ t, P n) ≠ 0 := by
    rw [map_prod]
    exact prod_ne_zero_iff.mpr (fun n _ => hp n)
  have hf (y : R) (hy : ψ y ≠ 0) : y ≠ 0 := by
    intro he
    exact hy (by rw [he, map_zero])
  constructor
  · exact fun N => hf _ (ht _)
  · intro N m _ _ Y _
    apply hf
    change ψ (P m * Y) ≠ 0
    rw [map_mul]
    exact mul_ne_zero (hp m) (ht _)

theorem main : H1 → H2 → type_of% @OMA.S_mo_146359.main := by
  intro h₁ h₂
  classical
  let G := ℕ × ℕ →₀ ZMod 2
  let R := AddMonoidAlgebra ℤ G
  let a := fun n : ℕ => Fintype.card (Nat.Partition n)
  let X := fun n : ℕ => ∑ p : Nat.Partition n, ∏ k ∈ p.parts.toFinset,
    (AddMonoidAlgebra.single (Finsupp.single (k, p.parts.count k) 1 : G) 1 : R)
  let P := fun n : ℕ => ∏ j ∈ range (a n / 2),
    (((a n : R) - 2 * (j : R)) ^ 2 - X n ^ 2)
  apply globalize
  intro N
  let u (m : ℕ) := (range N).filter (fun i => a i % 2 = 0 ∨ i < m)
  have nz (m : ℕ) (hm : m ≤ N) : (∏ i ∈ u m, P i) ≠ 0 := by
    induction m with
    | zero =>
      have he : u 0 = (range N).filter (fun i => a i % 2 = 0) := by
        simp [u]
      rw [he]
      exact h₁ N
    | succ m ih =>
      have hi := ih (by omega)
      by_cases hp : a m % 2 = 0
      · have he : u (m+1) = u m := by
          ext i
          simp only [u, mem_filter, mem_range]
          by_cases e : i = m <;> grind
        rw [he]
        exact hi
      · have ho : a m % 2 = 1 := by omega
        have he : u (m+1) = insert m (u m) := by
          ext i
          simp only [u, mem_filter, mem_range, mem_insert]
          omega
        rw [he, prod_insert (by simp [u, hp])]
        exact h₂ N m (by omega) ho hi
  have hu : u N = range N := by
    ext i
    simp only [u, mem_filter, mem_range]
    tauto
  have hnz := nz N le_rfl
  rw [hu] at hnz
  obtain ⟨c, hc⟩ := detect G separates _ hnz
  let ψ := AddMonoidAlgebra.lift ℤ ℤ G c
  let v (k j : ℕ) := c (Multiplicative.ofAdd (Finsupp.single (k,j) 1 : G))
  let s (k j : ℕ) := decide (v k j = 1)
  have hv (k j : ℕ) : (if s k j then (1 : ℤ) else -1) = v k j := by
    have h : v k j = 1 ∨ v k j = -1 := is_sign c _
    rcases h with he | he <;> simp [s, he]
  have hx (n : ℕ) : ψ (X n) = signedCoefficient s n := by
    simp only [X, signedCoefficient, map_sum, map_prod, hv,
      ψ, AddMonoidAlgebra.lift_single, one_smul, v]
  refine ⟨s, ?_⟩
  intro n hn
  have hp : ψ (P n) ≠ 0 := by
    rw [map_prod] at hc
    exact prod_ne_zero_iff.mp hc n (mem_range.mpr hn)
  have he : ∀ j < a n / 2, ((a n : ℤ) - 2 * (j : ℤ)) ^ 2 - (signedCoefficient s n) ^ 2 ≠ 0 := by
    simp only [P, map_prod, map_sub, map_pow, map_natCast, map_mul, map_ofNat, hx] at hp
    exact fun j hj => prod_ne_zero_iff.mp hp j (mem_range.mpr hj)
  obtain ⟨r, hr, hs⟩ := counts (Nat.Partition n)
    (fun p => ∏ k ∈ p.parts.toFinset, if s k (p.parts.count k) then (1 : ℤ) else -1) (by
      intro p
      apply sq_eq_one_iff.mp
      rw [← prod_pow]
      apply prod_eq_one
      intro k _
      split_ifs <;> norm_num)
  exact balanced (a n) r hr _ hs he

end OMA.R_mo_146359_R1
