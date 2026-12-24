import OMAReductions.R_mo_501537_R1
import Mathlib

/-!
# A finite order window for collisions of subgroup counts
Credit: @qixingyiguan

For every cyclic subgroup C of a finite nonabelian simple group G there
is a translate yC whose elements generate pairwise distinct cyclic
subgroups. In fact y can be chosen so that C intersects its centralizer
trivially. Consequently if G has s subgroups then every element has order
at most s, and counting fibres of x ↦ ⟨x⟩ gives |G| ≤ s².

This leaves the equal-order problem and a bounded search in the strictly
larger order case for each fixed smaller group. No classification is used.
-/

namespace OMA.R_mo_501537_R1_H2_R1
open Subgroup

/-- The equal-order case. -/
def H1 : Prop :=
  ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H]
    [IsSimpleGroup G] [IsSimpleGroup H],
    (¬ ∀ a b : G, a * b = b * a) → (¬ ∀ a b : H, a * b = b * a) →
    (¬ ∃ f : G →* H, Function.Injective f) →
    (¬ ∃ f : H →* G, Function.Injective f) →
    Nat.card G = Nat.card H →
    Nat.card (Subgroup G) ≠ Nat.card (Subgroup H)

/-- For fixed G the order and every element order of H are now bounded
using G alone. The reverse embedding is impossible by cardinality. -/
def H2 : Prop :=
  ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H]
    [IsSimpleGroup G] [IsSimpleGroup H],
    (¬ ∀ a b : G, a * b = b * a) → (¬ ∀ a b : H, a * b = b * a) →
    (¬ ∃ f : G →* H, Function.Injective f) →
    Nat.card G < Nat.card H → Nat.card H ≤ Nat.card (Subgroup G) ^ 2 →
    (∀ x : H, orderOf x ≤ Nat.card (Subgroup G)) →
    Nat.card (Subgroup G) ≠ Nat.card (Subgroup H)

variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

/-- Every prime dividing an element order is at most the degree of
any nontrivial coset action, since that action is faithful. -/
theorem few_primes (x : G) (K : Subgroup G) (hk : K ≠ ⊤) :
    (orderOf x).primeFactors.card < K.index := by
  have core : K.normalCore = ⊥ := by
    rcases (inferInstance : K.normalCore.Normal).eq_bot_or_eq_top with h | h
    · exact h
    · exact (hk (top_unique (show (⊤ : Subgroup G) ≤ K by rw [← h]; exact K.normalCore_le))).elim
  have div : K.normalCore.index ∣ K.index.factorial := by
    rw [normalCore_eq_ker, index_ker, index_eq_card, ← Nat.card_perm]
    exact card_subgroup_dvd_card (MulAction.toPermHom G (G ⧸ K)).range
  rw [core, index_bot] at div
  have sub : (orderOf x).primeFactors ⊆ Finset.Icc 2 K.index := by
    intro p hp
    obtain ⟨pr, pd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Finset.mem_Icc.mpr ⟨pr.two_le, pr.dvd_factorial.mp
      (pd.trans ((orderOf_dvd_natCard x).trans div))⟩
  have bound := Finset.card_le_card sub
  rw [Nat.card_Icc] at bound
  have pos : K.index ≠ 0 := index_ne_zero_of_finite
  omega

/-- Avoid the centralizers of the distinguished prime-order powers. -/
theorem avoid (hn : ¬ ∀ a b : G, a * b = b * a) (x : G) :
    ∃ y : G, ∀ p ∈ (orderOf x).primeFactors,
      y ∉ centralizer ({x ^ (orderOf x / p)} : Set G) := by
  classical
  let P := (orderOf x).primeFactors
  let C (p : ℕ) := centralizer ({x ^ (orderOf x / p)} : Set G)
  have z : center G = ⊥ := by
    rcases (inferInstance : (center G).Normal).eq_bot_or_eq_top with h | h
    · exact h
    · exact (hn fun a b => mem_center_iff.mp (show b ∈ center G by rw [h]; trivial) a).elim
  have proper (p : ℕ) (hp : p ∈ P) : C p ≠ ⊤ := by
    intro he
    have hc : x ^ (orderOf x / p) ∈ center G :=
      (centralizer_eq_top_iff_subset.mp he) (Set.mem_singleton _)
    rw [z, mem_bot] at hc
    obtain ⟨pr, pd, nz⟩ := Nat.mem_primeFactors.mp hp
    exact pr.ne_one ((orderOf_pow_orderOf_div nz pd).symm.trans (orderOf_eq_one_iff.mpr hc))
  let U (p : ℕ) : Set G := C p
  have small (p : ℕ) (hp : p ∈ P) : (P.card + 1) * (U p).ncard ≤ Nat.card G := by
    have h : P.card + 1 ≤ (C p).index := few_primes x _ (proper p hp)
    exact (Nat.mul_le_mul_right (Nat.card (C p)) h).trans_eq (C p).index_mul_card
  by_contra! hall
  have cover : (Set.univ : Set G) ⊆ ⋃ p ∈ P, U p := by
    intro y _
    obtain ⟨p, hp, hy⟩ := hall y
    exact Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp, hy⟩⟩
  have bound := (Set.ncard_le_ncard cover).trans (P.set_ncard_biUnion_le U)
  rw [Set.ncard_univ] at bound
  have bad : (P.card + 1) * Nat.card G ≤ P.card * Nat.card G := calc
    _ ≤ (P.card + 1) * ∑ p ∈ P, (U p).ncard := Nat.mul_le_mul_left _ bound
    _ = ∑ p ∈ P, (P.card + 1) * (U p).ncard := Finset.mul_sum _ _ _
    _ ≤ ∑ _p ∈ P, Nat.card G := Finset.sum_le_sum small
    _ = _ := by simp
  rw [Nat.add_mul, one_mul] at bad
  have : 0 < Nat.card G := Nat.card_pos
  omega

/-- A nontrivial subgroup of the cyclic group would contain one of the
excluded powers, by raising a generator to the subgroup index. -/
theorem free_translate (hn : ¬ ∀ a b : G, a * b = b * a) (x : G) :
    ∃ y : G, ∀ u : zpowers x, (u : G) * y = y * u → u = 1 := by
  obtain ⟨y, hy⟩ := avoid hn x
  refine ⟨y, ?_⟩
  let K := (centralizer ({y} : Set G)).comap (zpowers x).subtype
  suffices hk : K = ⊥ by
    intro u hu
    have mem : u ∈ K := mem_centralizer_singleton_iff.mpr hu
    rwa [hk, mem_bot] at mem
  by_contra h
  obtain ⟨p, pr, hd⟩ := Nat.exists_prime_and_dvd (fun he => h ((eq_bot_iff_card K).mpr he))
  obtain ⟨d, hd⟩ := hd
  have eq : orderOf x = p * (d * K.index) := by
    rw [← Nat.card_zpowers, ← K.card_mul_index, hd, Nat.mul_assoc]
  have hp : p ∈ (orderOf x).primeFactors :=
    pr.mem_primeFactors (show p ∣ orderOf x from ⟨_, eq⟩) (orderOf_pos x).ne'
  apply hy p hp
  have he : orderOf x / p = K.index * d := by
    rw [eq, Nat.mul_div_cancel_left _ pr.pos, Nat.mul_comm]
  let g : zpowers x := ⟨x, mem_zpowers x⟩
  have m : g ^ (orderOf x / p) ∈ K := by
    rw [he, pow_mul]
    exact K.pow_mem (K.pow_index_mem g) _
  have mc : x ^ (orderOf x / p) ∈ centralizer ({y} : Set G) := m
  exact mem_centralizer_singleton_iff.mpr (mem_centralizer_singleton_iff.mp mc).symm

theorem order_bound (hn : ¬ ∀ a b : G, a * b = b * a) (x : G) :
    orderOf x ≤ Nat.card (Subgroup G) := by
  obtain ⟨y, hy⟩ := free_translate hn x
  let f (u : zpowers x) := zpowers (y * (u : G))
  have same {a b t : G} (ha : a ∈ zpowers t) (hb : b ∈ zpowers t) : Commute a b := by
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp ha
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hb
    exact ((Commute.refl t).zpow_left i).zpow_right j
  have inj : Function.Injective f := by
    intro u v e
    apply eq_of_inv_mul_eq_one
    apply hy
    let w := u⁻¹ * v
    have mv : y * (v : G) ∈ f u := e.symm ▸ (show y * (v : G) ∈ f v from mem_zpowers _)
    have mw : (w : G) ∈ f u := by
      have hm := (f u).mul_mem ((f u).inv_mem (show y * (u : G) ∈ f u from mem_zpowers _)) mv
      simpa [w, mul_assoc] using hm
    have h₁ : Commute (w : G) (y * (u : G)) := same mw (mem_zpowers _)
    have h₂ : Commute (w : G) (u : G) := same w.property u.property
    have hc := h₁.mul_right h₂.inv_right
    rw [mul_inv_cancel_right] at hc
    exact hc
  rw [← Nat.card_zpowers]
  exact Nat.card_le_card_of_injective f inj

theorem square_bound (hn : ¬ ∀ a b : G, a * b = b * a) :
    Nat.card G ≤ Nat.card (Subgroup G) ^ 2 := by
  classical
  let _ := Fintype.ofFinite (Subgroup G)
  let F (K : Subgroup G) := {x : G | zpowers x = K}
  have bound (K : Subgroup G) : (F K).ncard ≤ Nat.card (Subgroup G) := by
    by_cases h : (F K).Nonempty
    · obtain ⟨x, hx⟩ := h
      have sub : F K ⊆ (zpowers x : Set G) := by
        intro y hy
        have he : zpowers y = zpowers x := (show zpowers y = K from hy).trans
          (show zpowers x = K from hx).symm
        change y ∈ zpowers x
        rw [← he]
        exact mem_zpowers y
      exact (Set.ncard_le_ncard sub).trans ((Nat.card_zpowers x).le.trans (order_bound hn x))
    · simp [Set.not_nonempty_iff_eq_empty.mp h]
  have cov : (Set.univ : Set G) ⊆ ⋃ K, F K :=
    fun y _ => Set.mem_iUnion.mpr ⟨zpowers y, rfl⟩
  calc
    Nat.card G = (Set.univ : Set G).ncard := (Set.ncard_univ G).symm
    _ ≤ ∑ K, (F K).ncard := (Set.ncard_le_ncard cov).trans (Set.ncard_iUnion_le_of_fintype F)
    _ ≤ ∑ _K : Subgroup G, Nat.card (Subgroup G) := Finset.sum_le_sum fun K _ => bound K
    _ = _ := by simp [pow_two, Nat.card_eq_fintype_card]

theorem main : H1 → H2 → OMA.R_mo_501537_R1.H2 := by
  intro h₁ h₂ G H _ _ _ _ _ _ ng nh gh hg e
  rcases lt_trichotomy (Nat.card G) (Nat.card H) with h | h | h
  · exact h₂ G H ng nh gh h (by rw [e]; exact square_bound nh)
      (fun x => (order_bound nh x).trans_eq e.symm) e
  · exact h₁ G H ng nh gh hg h e
  · exact h₂ H G nh ng hg h (by rw [← e]; exact square_bound ng)
      (fun x => (order_bound ng x).trans_eq e) e.symm

end OMA.R_mo_501537_R1_H2_R1
