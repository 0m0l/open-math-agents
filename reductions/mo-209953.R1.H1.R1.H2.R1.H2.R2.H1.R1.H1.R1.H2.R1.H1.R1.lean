import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# Odd order, each prime of rank three: transitivity, uniqueness, field configuration, Theorem C

The case of the odd order theorem in which each prime divisor `p` of the order has an elementary
abelian subgroup of order `p ^ 3` is cut at the classical steps (Bender and Glauberman, *Local
Analysis for the Odd Order Theorem*; Peterfalvi, *Character Theory for the Odd Order Theorem*).

* `H1`: the Thompson transitivity theorem (Theorem 7.6).
* `H2`: the uniqueness theorem (Theorem 9.6), from the transitivity theorem.
* `H3`: the field configuration of Theorem C with primes `q < p`. It is deep.
* `H4`: Theorem C (Appendix C). The field configuration gives `p ≤ q`.

Proved here and given to `H3`, from the uniqueness theorem and the rank condition:
* each Sylow subgroup is in exactly one maximal subgroup, which contains its normalizer;
* a maximal subgroup `M` contains the normalizer of a Sylow `p`-subgroup of the group, or `M` has
  no elementary abelian subgroup of order `p ^ 3`.

All four hypotheses are theorems of the Lean library https://github.com/yawara/odd-order (Yawara
Ishida, Apache License 2.0). The library is larger than the size limit of this repository.

-/

-- Credit: @bigdegenenergy

open Subgroup

namespace OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1

/-- **Thompson transitivity theorem** in a minimal simple group of odd order. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) → (∃ a b : S, a * b ≠ b * a) →
  ∀ (p q : ℕ) (P : Sylow p S) (A E Q R : Subgroup S), p.Prime → q.Prime → q ≠ p →
    A ≤ P → P ≤ normalizer (A : Set S) → (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) →
    (P : Subgroup S) ⊓ centralizer (A : Set S) ≤ A →
    E ≤ A → (∀ e ∈ E, e ^ p = 1) → p ^ 3 ≤ Nat.card E →
    (IsPGroup q Q ∧ A ≤ normalizer (Q : Set S) ∧
      ∀ T : Subgroup S, IsPGroup q T → A ≤ normalizer (T : Set S) → Q ≤ T → T = Q) →
    (IsPGroup q R ∧ A ≤ normalizer (R : Set S) ∧
      ∀ T : Subgroup S, IsPGroup q T → A ≤ normalizer (T : Set S) → R ≤ T → T = R) →
    ∃ K : Subgroup S, K ≤ centralizer (A : Set S) ∧
      centralizer (A : Set S) ≤ normalizer (K : Set S) ∧ ¬ p ∣ Nat.card K ∧
      ∃ k ∈ K, ∀ x, x ∈ R ↔ k⁻¹ * x * k ∈ Q

/-- **Uniqueness theorem** in a minimal simple group of odd order that satisfies the conclusion of
the transitivity theorem. -/
def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) → (∃ a b : S, a * b ≠ b * a) →
  (∀ (p q : ℕ) (P : Sylow p S) (A E Q R : Subgroup S), p.Prime → q.Prime → q ≠ p →
    A ≤ P → P ≤ normalizer (A : Set S) → (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) →
    (P : Subgroup S) ⊓ centralizer (A : Set S) ≤ A →
    E ≤ A → (∀ e ∈ E, e ^ p = 1) → p ^ 3 ≤ Nat.card E →
    (IsPGroup q Q ∧ A ≤ normalizer (Q : Set S) ∧
      ∀ T : Subgroup S, IsPGroup q T → A ≤ normalizer (T : Set S) → Q ≤ T → T = Q) →
    (IsPGroup q R ∧ A ≤ normalizer (R : Set S) ∧
      ∀ T : Subgroup S, IsPGroup q T → A ≤ normalizer (T : Set S) → R ≤ T → T = R) →
    ∃ K : Subgroup S, K ≤ centralizer (A : Set S) ∧
      centralizer (A : Set S) ≤ normalizer (K : Set S) ∧ ¬ p ∣ Nat.card K ∧
      ∃ k ∈ K, ∀ x, x ∈ R ↔ k⁻¹ * x * k ∈ Q) →
  ∀ (p q : ℕ) (A B : Subgroup S), p.Prime → q.Prime →
    (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) → p ^ 3 ≤ Nat.card A →
    (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2 ≤ Nat.card B →
    A ≤ centralizer (B : Set S) → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M

/-- **The field configuration exists**, in a minimal simple group of odd order in which each prime
has rank at least three and some centralizer of an element of prime order is not nilpotent. The
conclusion of the uniqueness theorem and its two consequences for maximal subgroups are given. -/
def H3 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
  (∀ p, p.Prime → p ∣ Nat.card S → ∃ E : Subgroup S, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) ∧
    (∀ a ∈ E, a ^ p = 1) ∧ Nat.card E = p ^ 3) →
  (∃ x : S, (orderOf x).Prime ∧ ¬ Group.IsNilpotent (centralizer {x})) →
  (∀ (p q : ℕ) (A B : Subgroup S), p.Prime → q.Prime →
    (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) → p ^ 3 ≤ Nat.card A →
    (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2 ≤ Nat.card B →
    A ≤ centralizer (B : Set S) → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M) →
  (∀ p, p.Prime → p ∣ Nat.card S → ∀ P : Sylow p S, ∃ M : Subgroup S, IsCoatom M ∧
    normalizer (P : Set S) ≤ M ∧ ∀ K : Subgroup S, IsCoatom K → P ≤ K → K = M) →
  (∀ p, p.Prime → ∀ M : Subgroup S, IsCoatom M →
    (∃ P : Sylow p S, normalizer (P : Set S) ≤ M) ∨
    ∀ E ≤ M, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) → Nat.card E ≠ p ^ 3) →
  ∃ (p q : ℕ) (_ : Fact p.Prime), q.Prime ∧ q < p ∧
    ((p ^ q - 1) / (p - 1)).Coprime (p - 1) ∧
    ∃ (α : Multiplicative (GaloisField p q) →* S)
      (β : (Units.map (Algebra.norm (ZMod p) (S := GaloisField p q))).ker →* S)
      (Q : Subgroup S) (y : S), Function.Injective α ∧ Function.Injective β ∧
      (∀ u x, β u * α (Multiplicative.ofAdd x) * (β u)⁻¹ =
        α (Multiplicative.ofAdd ((u : (GaloisField p q)ˣ) * x))) ∧
      (∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a) ∧ ¬ p ∣ Nat.card Q ∧ y ∈ Q ∧
      (∀ c : ZMod p, α (Multiplicative.ofAdd (algebraMap _ _ c)) ∈ normalizer (Q : Set S)) ∧
      ∀ c : ZMod p, y * α (Multiplicative.ofAdd (algebraMap _ _ c)) * y⁻¹ ∈
        normalizer (β.range : Set S)

/-- **Theorem C** (Bender and Glauberman, Appendix C). In a finite group, the field configuration
for primes `p` and `q` with `(p ^ q - 1) / (p - 1)` prime to `p - 1` gives `p ≤ q`. -/
def H4 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] (p q : ℕ) [Fact p.Prime], q.Prime →
    ((p ^ q - 1) / (p - 1)).Coprime (p - 1) →
    ∀ (α : Multiplicative (GaloisField p q) →* S)
      (β : (Units.map (Algebra.norm (ZMod p) (S := GaloisField p q))).ker →* S)
      (Q : Subgroup S) (y : S), Function.Injective α → Function.Injective β →
      (∀ u x, β u * α (Multiplicative.ofAdd x) * (β u)⁻¹ =
        α (Multiplicative.ofAdd ((u : (GaloisField p q)ˣ) * x))) →
      (∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a) → ¬ p ∣ Nat.card Q → y ∈ Q →
      (∀ c : ZMod p, α (Multiplicative.ofAdd (algebraMap _ _ c)) ∈ normalizer (Q : Set S)) →
      (∀ c : ZMod p, y * α (Multiplicative.ofAdd (algebraMap _ _ c)) * y⁻¹ ∈
        normalizer (β.range : Set S)) →
      p ≤ q

/-- A maximal subgroup of a nonabelian simple group is its own normalizer. -/
theorem norm_max {S : Type} [Group S] [IsSimpleGroup S] {M : Subgroup S} (hM : IsCoatom M)
    (hb : M ≠ ⊥) : normalizer (M : Set S) = M := by
  rcases hM.le_iff.mp (le_normalizer (H := M)) with h | h
  · have hn : M.Normal := normalizer_eq_top_iff.mp h
    rcases hn.eq_bot_or_eq_top with h | h
    · exact absurd h hb
    · exact absurd h hM.1
  · exact h

/-- Conjugation by `g` keeps maximal subgroups. -/
theorem conj_max {S : Type} [Group S] {M : Subgroup S} (hM : IsCoatom M) (g : S) :
    IsCoatom (M.map (MulAut.conj g).toMonoidHom) := by
  have h := (OrderIso.isCoatom_iff ((MulAut.conj g).mapSubgroup) M).mpr hM
  exact h

/-- If the uniqueness theorem holds, a Sylow `p`-subgroup that contains an elementary abelian
subgroup of order `p ^ 3` is in exactly one maximal subgroup, which contains its normalizer. -/
theorem local_max {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ∃ a b : S, a * b ≠ b * a)
    (hU : ∀ (p q : ℕ) (A B : Subgroup S), p.Prime → q.Prime →
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) → p ^ 3 ≤ Nat.card A →
      (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2 ≤ Nat.card B →
      A ≤ centralizer (B : Set S) → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M)
    {p : ℕ} (hp : p.Prime) (E : Subgroup S) (hEc : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a)
    (hEp : ∀ a ∈ E, a ^ p = 1) (hE : Nat.card E = p ^ 3) (P : Sylow p S)
    (hEP : E ≤ P) :
    ∃ M : Subgroup S, IsCoatom M ∧ normalizer ((P : Subgroup S) : Set S) ≤ M ∧
      ∀ K : Subgroup S, IsCoatom K → E ≤ K → K = M := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨M, ⟨hM, hEM⟩, huniq⟩ := hU p p E E hp hp hEc hEp hE.ge hEc hEp
    (hE ▸ Nat.pow_le_pow_right hp.pos (by norm_num)) (fun a ha b hb => hEc b hb a ha)
  have hEb : E ≠ ⊥ := by
    rintro rfl
    rw [Subgroup.card_bot] at hE
    exact (Nat.one_lt_pow (by norm_num) hp.one_lt).ne hE
  have hPt : (P : Subgroup S) ≠ ⊤ := by
    intro h
    have hS : IsPGroup p S := fun g => by
      obtain ⟨k, hk⟩ := P.isPGroup' ⟨g, h ▸ mem_top g⟩
      exact ⟨k, congrArg Subtype.val hk⟩
    have : Nontrivial S := IsSimpleGroup.toNontrivial
    have hc := hS.center_nontrivial
    rcases (inferInstance : (center S).Normal).eq_bot_or_eq_top with h | h
    · rw [h] at hc
      exact not_nontrivial _ hc
    · obtain ⟨a, b, hab⟩ := hnc
      exact hab (mem_center_iff.mp (h ▸ mem_top b) a)
  obtain ⟨K, hK, hPK⟩ := (eq_top_or_exists_le_coatom (P : Subgroup S)).resolve_left hPt
  obtain rfl : K = M := huniq K ⟨hK, hEP.trans hPK⟩
  refine ⟨K, hK, fun g hg => ?_, fun L hL hEL => huniq L ⟨hL, hEL⟩⟩
  have hPg : (P : Subgroup S) ≤ K.map (MulAut.conj g).toMonoidHom := by
    intro x hx
    refine ⟨g⁻¹ * x * g, hPK ?_, by simp [mul_assoc]⟩
    have := (mem_normalizer_iff''.mp hg x).mp hx
    simpa using this
  have hKg := huniq _ ⟨conj_max hK g, hEP.trans hPg⟩
  have hKb : K ≠ ⊥ := fun h => hEb (le_bot_iff.mp (h ▸ hEM))
  rw [← norm_max hK hKb]
  refine mem_normalizer_iff.mpr fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [← hKg]
    exact ⟨x, hx, by simp⟩
  · rw [← hKg] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have : y = x := by simpa using hyx
    exact this ▸ hy

/-- The Sylow subgroups and the maximal subgroups when each prime has rank three. -/
theorem facts {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ∃ a b : S, a * b ≠ b * a)
    (hU : ∀ (p q : ℕ) (A B : Subgroup S), p.Prime → q.Prime →
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) → p ^ 3 ≤ Nat.card A →
      (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2 ≤ Nat.card B →
      A ≤ centralizer (B : Set S) → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M)
    (hall : ∀ p, p.Prime → p ∣ Nat.card S → ∃ E : Subgroup S,
      (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) ∧ (∀ a ∈ E, a ^ p = 1) ∧ Nat.card E = p ^ 3) :
    (∀ p, p.Prime → p ∣ Nat.card S → ∀ P : Sylow p S, ∃ M : Subgroup S, IsCoatom M ∧
      normalizer ((P : Subgroup S) : Set S) ≤ M ∧
      ∀ K : Subgroup S, IsCoatom K → (P : Subgroup S) ≤ K → K = M) ∧
    (∀ p, p.Prime → ∀ M : Subgroup S, IsCoatom M →
      (∃ P : Sylow p S, normalizer ((P : Subgroup S) : Set S) ≤ M) ∨
      ∀ E ≤ M, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) →
        Nat.card E ≠ p ^ 3) := by
  refine ⟨fun p hp hd P => ?_, fun p hp M hM => ?_⟩
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨E, h1, h2, h3⟩ := hall p hp hd
    obtain ⟨P₀, hP₀⟩ := (IsPGroup.of_card h3).exists_le_sylow
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq S P₀ P
    have hle : E.map (MulAut.conj g).toMonoidHom ≤ ((g • P₀ : Sylow p S) : Subgroup S) := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hP₀ hx, rfl⟩
    obtain ⟨M, hM, hN, hun⟩ := local_max hnc hU hp (E.map (MulAut.conj g).toMonoidHom)
      (by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        rw [← map_mul, h1 a ha b hb, map_mul])
      (by
        rintro _ ⟨a, ha, rfl⟩
        rw [← map_pow, h2 a ha, map_one])
      (by rw [card_map_of_injective (MulAut.conj g).injective, h3]) _ hle
    exact ⟨M, hM, hN, fun K hK hPK => hun K hK (hle.trans hPK)⟩
  · by_cases h : ∀ E ≤ M, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) →
        Nat.card E ≠ p ^ 3
    · exact Or.inr h
    · left
      push Not at h
      obtain ⟨E, hEM, h1, h2, h3⟩ := h
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨P, hP⟩ := (IsPGroup.of_card h3).exists_le_sylow
      obtain ⟨L, hL, hN, hun⟩ := local_max hnc hU hp E h1 h2 h3 P hP
      exact ⟨P, (hun M hM hEM) ▸ hN⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 S _ _ _ hodd hsol _ hall hx
  have hnc : ∃ a b : S, a * b ≠ b * a := by
    by_contra h
    push Not at h
    obtain ⟨x, -, hx⟩ := hx
    let _ : CommGroup (centralizer {x}) :=
      { (inferInstance : Group (centralizer {x})) with mul_comm := fun a b => Subtype.ext (h a b) }
    exact hx CommGroup.isNilpotent
  have hU := h2 S hodd hsol hnc (h1 S hodd hsol hnc)
  obtain ⟨hF, hG⟩ := facts hnc hU hall
  obtain ⟨p, q, hp, hq, hqp, hA, α, β, Q, y, hα, hβ, hact, hQ, hpQ, hy, hn1, hn2⟩ :=
    h3 S hodd hsol hall hx hU hF hG
  exact absurd (h4 S p q hq hA α β Q y hα hβ hact hQ hpQ hy hn1 hn2) (not_le.mpr hqp)

end OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1
