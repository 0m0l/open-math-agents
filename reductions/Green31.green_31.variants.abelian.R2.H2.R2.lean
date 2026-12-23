import OMAReductions.R_Green31_green_31_variants_abelian_R2
import Mathlib

-- Credit: @Qwert-ly
/-!
# Green 31, high rank

Let H ≤ G map onto ∏ i : Fin s, ZMod (e i) by π, with e i ≥ 2, and let j embed
the additive group of a finite field K into ker π. Lift each coordinate unit once
and form A(t) from the mixed-radix digits of t. For a generator g of Kˣ,
P(t) = A(t) + j(g^t) gives an ordinary Sidon set, hence a Babai–Sós set, of size
T = min (|K| − 1) (∏ i, (e i + 1) / 2). Equal quotient sums recover both the
exponent sum and the lifted sum, even when the extension does not split.

For C₂^20 × C₃^14 use |K| = 2^16 and quotient C₆^4 × C₃^10, giving 65,535
points against 22,395 required. For q = 2^a with a ≥ 15 both C₂^a × C_(q−1)
and the nonsplit C₂^(a−1) × C_(2q) give q/2 points using |K| = q.

An additive embedding K × K → G transfers the graph of x³ in characteristic two
and x² otherwise, giving |K| ≥ 0.01 √|G| points when |G| ≤ 10000 |K|².
The uncovered high-rank cases split into prime-power order (H1) and order
with at least two distinct prime divisors (H2).

Digit induction follows the parent reduction by @MBimrose. The field graph
argument follows the proof of R3.H2.R1.H2 by @MatEE404.
-/

namespace OMA.R_Green31_green_31_variants_abelian_R2_H2_R2

def H1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (r : ℕ) (d : Fin r → ℕ),
    (∀ i, 2 ≤ d i) → Nonempty (G ≃+ ((i : Fin r) → ZMod (d i))) →
    2500 * (∏ i, (d i + 1) / 2) < Fintype.card G →
    (Fintype.card G).primeFactors.card ≤ 1 →
    (¬ ∃ (H : AddSubgroup G) (K : Type) (_ : Field K) (_ : Fintype K)
      (s : ℕ) (e : Fin s → ℕ) (π : H →+ ((i : Fin s) → ZMod (e i))) (j : K →+ H),
      (∀ i, 2 ≤ e i) ∧ Function.Surjective π ∧ Function.Injective j ∧
      (∀ x, π (j x) = 0) ∧
      Fintype.card G ≤ 10000 * (min (Fintype.card K - 1) (∏ i, (e i + 1) / 2)) ^ 2) →
    (¬ ∃ (K : Type) (_ : Field K) (_ : Fintype K) (f : (K × K) →+ G),
      Function.Injective f ∧ Fintype.card G ≤ 10000 * (Fintype.card K) ^ 2) →
    ∃ S : Finset G, Green31.IsGroupSidon (S : Set G) ∧
      0.01 * Real.sqrt (Fintype.card G) ≤ (S.card : ℝ)

def H2 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (r : ℕ) (d : Fin r → ℕ),
    (∀ i, 2 ≤ d i) → Nonempty (G ≃+ ((i : Fin r) → ZMod (d i))) →
    2500 * (∏ i, (d i + 1) / 2) < Fintype.card G →
    2 ≤ (Fintype.card G).primeFactors.card →
    (¬ ∃ (H : AddSubgroup G) (K : Type) (_ : Field K) (_ : Fintype K)
      (s : ℕ) (e : Fin s → ℕ) (π : H →+ ((i : Fin s) → ZMod (e i))) (j : K →+ H),
      (∀ i, 2 ≤ e i) ∧ Function.Surjective π ∧ Function.Injective j ∧
      (∀ x, π (j x) = 0) ∧
      Fintype.card G ≤ 10000 * (min (Fintype.card K - 1) (∏ i, (e i + 1) / 2)) ^ 2) →
    (¬ ∃ (K : Type) (_ : Field K) (_ : Fintype K) (f : (K × K) →+ G),
      Function.Injective f ∧ Fintype.card G ≤ 10000 * (Fintype.card K) ^ 2) →
    ∃ S : Finset G, Green31.IsGroupSidon (S : Set G) ∧
      0.01 * Real.sqrt (Fintype.card G) ≤ (S.card : ℝ)

section Helpers

private theorem digits (s : ℕ) (e : Fin s → ℕ) (he : ∀ i, 2 ≤ e i) :
    ∃ u : Fin (∏ i, (e i + 1) / 2) → Fin s → ℕ,
      (∀ t i, u t i < (e i + 1) / 2) ∧
      ∀ a b c d, (∀ i, u a i + u b i = u c i + u d i) →
        a.val + b.val = c.val + d.val := by
  induction s with
  | zero =>
    simp only [Fin.prod_univ_zero]
    refine ⟨fun _ i => Fin.elim0 i, fun _ i => Fin.elim0 i, ?_⟩
    intro a b c d _
    omega
  | succ s ih =>
    obtain ⟨v, hv, href⟩ := ih (fun i => e i.succ) (fun i => he i.succ)
    rw [Fin.prod_univ_succ]
    let B := (e 0 + 1) / 2
    let V := ∏ i : Fin s, (e i.succ + 1) / 2
    let de : Fin (B * V) → Fin B × Fin V := finProdFinEquiv.symm
    let u (t : Fin (B * V)) : Fin (s + 1) → ℕ :=
      Fin.cons (de t).1.val (v (de t).2)
    refine ⟨u, ?_, ?_⟩
    · intro t i
      refine Fin.cases ?_ (fun k => ?_) i
      · exact (de t).1.isLt
      · exact hv (de t).2 k
    · intro a b c d h
      have hh : (de a).1.val + (de b).1.val = (de c).1.val + (de d).1.val := h 0
      have ht := href (de a).2 (de b).2 (de c).2 (de d).2 (fun i => h i.succ)
      have rep (t : Fin (B * V)) : (de t).2.val + V * (de t).1.val = t.val :=
        congrArg Fin.val (finProdFinEquiv.apply_symm_apply t)
      rw [← rep a, ← rep b, ← rep c, ← rep d]
      linear_combination ht + V * hh

private theorem lifts {H : Type} [AddCommGroup H] {s : ℕ} (e : Fin s → ℕ)
    (π : H →+ ((i : Fin s) → ZMod (e i))) (he : ∀ i, 2 ≤ e i)
    (hπ : Function.Surjective π) :
    ∃ A : Fin (∏ i, (e i + 1) / 2) → H, ∀ a b c d,
      π (A a + A b) = π (A c + A d) →
      a.val + b.val = c.val + d.val ∧ A a + A b = A c + A d := by
  classical
  obtain ⟨u, hu, href⟩ := digits s e he
  let L := ∏ i, (e i + 1) / 2
  choose h hh using fun i : Fin s => hπ (Pi.single i (1 : ZMod (e i)))
  let A (t : Fin L) := ∑ i, u t i • h i
  have coord (t : Fin L) (i : Fin s) : π (A t) i = (u t i : ZMod (e i)) := by
    simp only [A, map_sum, map_nsmul, hh, Finset.sum_apply, Pi.smul_apply]
    rw [Fintype.sum_eq_single i]
    · rw [Pi.single_eq_same, nsmul_eq_mul, mul_one]
    · intro k hk
      rw [Pi.single_eq_of_ne (Ne.symm hk), smul_zero]
  refine ⟨A, ?_⟩
  intro a b c d hab
  have eq (i : Fin s) : u a i + u b i = u c i + u d i := by
    have bound (x y : Fin L) : u x i + u y i < e i := by
      have hx := hu x i
      have hy := hu y i
      omega
    have hi := congrFun hab i
    simp only [map_add, Pi.add_apply, coord, ← Nat.cast_add] at hi
    have hv := congrArg ZMod.val hi
    rwa [ZMod.val_natCast_of_lt (bound a b), ZMod.val_natCast_of_lt (bound c d)] at hv
  refine ⟨href a b c d eq, ?_⟩
  unfold A
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_smul, ← add_smul, eq i]

private theorem coupled {G : Type} [AddCommGroup G] (H : AddSubgroup G)
    (K : Type) [Field K] [Fintype K] {s : ℕ} (e : Fin s → ℕ)
    (π : H →+ ((i : Fin s) → ZMod (e i))) (j : K →+ H)
    (he : ∀ i, 2 ≤ e i) (hπ : Function.Surjective π) (hj : Function.Injective j)
    (hk : ∀ x, π (j x) = 0) :
    ∃ S : Finset G, IsSidon (S : Set G) ∧
      S.card = min (Fintype.card K - 1) (∏ i, (e i + 1) / 2) := by
  classical
  obtain ⟨A, href⟩ := lifts e π he hπ
  let L := ∏ i, (e i + 1) / 2
  let T := min (Fintype.card K - 1) L
  let idx (t : Fin T) : Fin L := ⟨t.val, lt_of_lt_of_le t.isLt (min_le_right _ _)⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have ho : orderOf g = Fintype.card K - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card]
  have bound (t : Fin T) : t.val < orderOf g := by
    rw [ho]
    exact lt_of_lt_of_le t.isLt (min_le_left _ _)
  let X (t : Fin T) : K := ↑(g ^ t.val : Kˣ)
  have inj : Function.Injective X := by
    intro a b h
    have hp : g ^ a.val = g ^ b.val := Units.ext h
    rw [RightCancelMonoid.pow_eq_pow_iff_modEq] at hp
    exact Fin.ext (hp.eq_of_lt_of_lt (bound a) (bound b))
  let P (t : Fin T) := A (idx t) + j (X t)
  have pairs (a b c d : Fin T) (h : P a + P b = P c + P d) :
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    have proj : π (A (idx a) + A (idx b)) = π (A (idx c) + A (idx d)) := by
      simpa only [P, map_add, hk, add_zero] using congrArg π h
    obtain ⟨hn, hA⟩ := href _ _ _ _ proj
    change a.val + b.val = c.val + d.val at hn
    have hs : X a + X b = X c + X d := by
      apply hj
      rw [map_add, map_add]
      unfold P at h
      rw [add_add_add_comm (A (idx a)), add_add_add_comm (A (idx c)), hA] at h
      exact add_left_cancel h
    have hm : X a * X b = X c * X d := by
      simp only [X, Units.val_pow_eq_pow_val, ← pow_add, hn]
    have key : (X a - X c) * (X a - X d) = 0 := by
      linear_combination X a * hs - hm
    rcases mul_eq_zero.mp key with h₁ | h₂
    · have hac := inj (sub_eq_zero.mp h₁)
      subst c
      exact .inl ⟨rfl, Fin.ext (Nat.add_left_cancel hn)⟩
    · have had := inj (sub_eq_zero.mp h₂)
      subst d
      rw [Nat.add_comm c.val] at hn
      exact .inr ⟨rfl, Fin.ext (Nat.add_left_cancel hn)⟩
  let F (t : Fin T) := H.subtype (P t)
  have hF : Function.Injective F := by
    intro a b h
    have hab : P a = P b := Subtype.ext h
    rcases pairs a a b a (by rw [hab]) with h' | h'
    · exact h'.1
    · exact h'.2
  refine ⟨Finset.univ.image F, ?_, ?_⟩
  · intro a ha c hc b hb d hd h
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hd
    have hp : P a + P b = P c + P d := Subtype.ext h
    rcases pairs a b c d hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
  · rw [Finset.card_image_of_injective _ hF, Finset.card_univ, Fintype.card_fin]

private theorem parabola {G : Type} [AddCommGroup G] (K : Type) [Field K] [Fintype K]
    (f : (K × K) →+ G) (hf : Function.Injective f) :
    ∃ S : Finset G, Green31.IsGroupSidon (S : Set G) ∧ S.card = Fintype.card K := by
  classical
  let n : ℕ := if (2 : K) = 0 then 3 else 2
  let F (x : K) := f (x, x ^ n)
  have hinj : Function.Injective F := fun _ _ h => (Prod.mk.inj (hf h)).1
  refine ⟨Finset.univ.image F, ?_, (Finset.card_image_of_injective _ hinj).trans
    Finset.card_univ⟩
  intro a b c d ha hb hc hd h
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hd
  unfold F at h
  rw [← map_add, ← map_add] at h
  have hp := hf h
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at hp
  obtain ⟨hs, hn⟩ := hp
  have hy : y = z + w - x := by linear_combination hs
  subst y
  have key : (x - z) * (x - w) = 0 ∨ (x = z + w - x ∧ z = w) := by
    by_cases h2 : (2 : K) = 0
    · simp only [n, if_pos h2] at hn
      have hcub : (z + w) * ((x - z) * (x - w)) = 0 := by
        linear_combination hn - (z + w) * ((x - z) * (x - w)) * h2
      rcases mul_eq_zero.mp hcub with hz | hz
      · right
        constructor
        · linear_combination x * h2 - hz
        · linear_combination z * h2 - hz
      · exact .inl hz
    · simp only [n, if_neg h2] at hn
      have hsq : (2 : K) * ((x - z) * (x - w)) = 0 := by linear_combination hn
      exact .inl ((mul_eq_zero.mp hsq).resolve_left h2)
  rcases key with hzero | ⟨hxy, hzw⟩
  · rcases mul_eq_zero.mp hzero with hx | hx
    · have hxz := sub_eq_zero.mp hx
      subst x
      exact .inl ⟨rfl, by rw [add_sub_cancel_left]⟩
    · have hxw := sub_eq_zero.mp hx
      subst x
      exact .inr (.inl ⟨rfl, by rw [add_sub_cancel_right]⟩)
  · exact .inr (.inr ⟨congrArg F hxy, congrArg F hzw⟩)

end Helpers

theorem main : H1 → H2 → OMA.R_Green31_green_31_variants_abelian_R2.H2 := by
  intro h1 h2 G _ _ r d hd iso high
  by_cases hc1 : ∃ (H : AddSubgroup G) (K : Type) (_ : Field K) (_ : Fintype K)
      (s : ℕ) (e : Fin s → ℕ) (π : H →+ ((i : Fin s) → ZMod (e i))) (j : K →+ H),
      (∀ i, 2 ≤ e i) ∧ Function.Surjective π ∧ Function.Injective j ∧
      (∀ x, π (j x) = 0) ∧
      Fintype.card G ≤ 10000 * (min (Fintype.card K - 1) (∏ i, (e i + 1) / 2)) ^ 2
  · obtain ⟨H, K, fieldK, fintypeK, s, e, π, j, he, hπ, hj, hk, hsize⟩ := hc1
    obtain ⟨S, hS, hcard⟩ := coupled H K e π j he hπ hj hk
    refine ⟨S, Green31.isGroupSidon_of_isSidon hS, ?_⟩
    rw [hcard]
    exact size_of_square hsize
  by_cases hc2 : ∃ (K : Type) (_ : Field K) (_ : Fintype K) (f : (K × K) →+ G),
      Function.Injective f ∧ Fintype.card G ≤ 10000 * (Fintype.card K) ^ 2
  · obtain ⟨K, fieldK, fintypeK, f, hf, hsize⟩ := hc2
    obtain ⟨S, hS, hcard⟩ := parabola K f hf
    refine ⟨S, hS, ?_⟩
    rw [hcard]
    exact size_of_square hsize
  by_cases hp : (Fintype.card G).primeFactors.card ≤ 1
  · exact h1 G r d hd iso high hp hc1 hc2
  · exact h2 G r d hd iso high (by omega) hc1 hc2

end OMA.R_Green31_green_31_variants_abelian_R2_H2_R2
