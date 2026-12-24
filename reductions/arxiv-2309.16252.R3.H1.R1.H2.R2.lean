import OMAReductions.R_arxiv_2309_16252_R3_H1_R1

-- Reduction arxiv-2309.16252.R3.H1.R1.H2.R2 of step arxiv-2309.16252.R3.H1.R1.H2
-- Credit: @Cameron-Lyons

namespace OMA.R_arxiv_2309_16252_R3_H1_R1_H2_R2

open scoped Pointwise commutatorElement
open OMA.R_arxiv_2309_16252_R3_H1_R1

/-!
Let R be the solvable radical, L = [R,G] and D = [R,R]. We count products of
commutators in the four successive factors of G ≥ R ≥ L ≥ D ≥ 1, always
using commutators in the ambient group. The third factor costs at most d
commutators and has density one. The bounds for the other factors need
only give positive density, with no compatibility between representatives.
-/

/-- The quotient by the solvable radical. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ k c : ℕ, ∀ (G : Type) [Group G] [Finite G],
    commutator G = ⊤ →
    (∃ s : Finset G, s.card ≤ d ∧ Subgroup.closure (s : Set G) = ⊤) →
    (∀ A : Subgroup G, A.Normal → Group.IsSolvable A → A = ⊥) →
    Nat.card G ≤ c * (commutatorSet G ^ k).ncard

/-- Only central elements, in groups with central solvable radical. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ k c : ℕ, ∀ (G : Type) [Group G] [Finite G],
    commutator G = ⊤ →
    (∃ s : Finset G, s.card ≤ d ∧ Subgroup.closure (s : Set G) = ⊤) →
    (∀ A : Subgroup G, A.Normal → Group.IsSolvable A → A ≤ Subgroup.center G) →
    Nat.card (Subgroup.center G) ≤
      c * ((Subgroup.center G : Set G) ∩ commutatorSet G ^ k).ncard

/-- Only the derived subgroup of a maximal solvable normal subgroup. -/
def H3 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ k c : ℕ, ∀ (G : Type) [Group G] [Finite G],
    commutator G = ⊤ →
    (∃ s : Finset G, s.card ≤ d ∧ Subgroup.closure (s : Set G) = ⊤) →
    ∀ R : Subgroup G, Maximal (fun N : Subgroup G => N.Normal ∧ Group.IsSolvable N) R →
    Nat.card (⁅R, R⁆ : Subgroup G) ≤
      c * ((⁅R, R⁆ : Subgroup G) ∩ commutatorSet G ^ k : Set G).ncard

variable {G : Type} [Group G]

/-- One commutator per generator suffices on an abelian normal subgroup.
For a fixed generator g the map a ↦ [a,g] on A is a homomorphism.
Its image commutes with all the other images. -/
lemma generator_images (A : Subgroup G) [A.Normal]
    (ab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (s : Finset G) :
    ∃ K : Subgroup G, K ≤ A ∧ (∀ g ∈ s, ∀ a ∈ A, ⁅a,g⁆ ∈ K) ∧
      (K : Set G) ⊆ commutatorSet G ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⊥, bot_le, by simp, ?_⟩
    intro x hx
    rw [Subgroup.mem_bot.mp hx]
    exact Set.one_mem_pow (one_mem_commutatorSet G)
  | @insert g s hg ih =>
    obtain ⟨K, hK, gen, width⟩ := ih
    have inside (a : A) : ⁅a.val, g⁆ ∈ A :=
      Subgroup.commutator_le_left A ⊤
        (Subgroup.commutator_mem_commutator a.property (Subgroup.mem_top g))
    let f : A →* G :=
      { toFun := fun a => ⁅a.val, g⁆
        map_one' := by simp
        map_mul' := by
          intro a b
          change ⁅a.val * b.val, g⁆ = ⁅a.val, g⁆ * ⁅b.val, g⁆
          rw [commutatorElement_mul_left_eq_conj_mul, ab _ a.property _ (inside b),
            mul_inv_cancel_right, ab _ (inside b) _ (inside a)] }
    let p := f.noncommCoprod K.subtype (fun a b => ab _ (inside a) _ (hK b.property))
    refine ⟨p.range, ?_, ?_, ?_⟩
    · rintro _ ⟨⟨a,b⟩, rfl⟩
      exact A.mul_mem (inside a) (hK b.property)
    · intro y hy a ha
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact ⟨(⟨a,ha⟩,1), mul_one _⟩
      · exact ⟨(1,⟨_,gen y hy a ha⟩), by change f 1 * ⁅a,y⁆ = _; rw [map_one, one_mul]⟩
    · rw [Finset.card_insert_of_notMem hg, pow_succ']
      rintro _ ⟨⟨a,b⟩, rfl⟩
      exact Set.mul_mem_mul (commutator_mem_commutatorSet a.val g) (width b.property)

/-- In the second slot, [a,xy] = [a,y] [yay⁻¹,x]. Thus the subgroup
from the generating set contains all relative commutators. -/
lemma abelian_width (A : Subgroup G) [hn : A.Normal]
    (ab : ⁅A,A⁆ = ⊥) (s : Finset G) (hs : Subgroup.closure (s : Set G) = ⊤) :
    ∀ x ∈ ⁅A, (⊤ : Subgroup G)⁆, x ∈ commutatorSet G ^ s.card := by
  have hcomm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
    intro a ha b hb
    apply commutatorElement_eq_one_iff_mul_comm.mp
    exact Subgroup.mem_bot.mp (ab.le (Subgroup.commutator_mem_commutator ha hb))
  obtain ⟨K, _, gen, width⟩ := generator_images A hcomm s
  have h : ⁅A, (⊤ : Subgroup G)⁆ ≤ K := by
    apply Subgroup.commutator_le.mpr
    intro a ha g hg_top
    clear hg_top
    have hg : g ∈ Subgroup.closure (s : Set G) := hs.symm ▸ Subgroup.mem_top g
    revert a
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact gen x hx
    | one => simp
    | mul x y _ _ hx hy =>
      intro a ha
      have eq : ⁅a,x*y⁆ = ⁅a,y⁆ * ⁅y*a*y⁻¹,x⁆ := by
        simp only [commutatorElement_def]
        group
      rw [eq]
      exact K.mul_mem (hy a ha) (hx _ (hn.conj_mem a ha y))
    | inv x _ hx =>
      intro a ha
      have eq : ⁅a,x⁻¹⁆ = ⁅x⁻¹*a*x⁻¹⁻¹,x⁆⁻¹ := by
        simp only [commutatorElement_def]
        group
      rw [eq]
      exact K.inv_mem (hx _ (hn.conj_mem a ha x⁻¹))
  exact fun _ hx => width (h hx)

/-- Lifting two density bounds along a normal section. No choice of
representatives compatible with group multiplication is needed. -/
lemma extend_density [Finite G] (A N : Subgroup G) [N.Normal] (hNA : N ≤ A)
    (k l c e : ℕ)
    (hq : Nat.card (A.map (QuotientGroup.mk' N)) ≤ c *
      (((A.map (QuotientGroup.mk' N)) : Set (G ⧸ N)) ∩ commutatorSet (G ⧸ N) ^ k).ncard)
    (hn : Nat.card N ≤ e * ((N : Set G) ∩ commutatorSet G ^ l).ncard) :
    Nat.card A ≤ (c * e) * ((A : Set G) ∩ commutatorSet G ^ (k + l)).ncard := by
  let q := QuotientGroup.mk' N
  let B := A.map q
  have recover {a b : G} (h : q a = q b) : a⁻¹ * b ∈ N := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q (a⁻¹ * b) = 1
    rw [map_mul, map_inv, h, inv_mul_cancel]
  have total : Nat.card A ≤ Nat.card B * Nat.card N := by
    have rep : ∀ b : B, ∃ x ∈ A, q x = b.val := fun b => b.property
    choose r hr eq using rep
    let f : B × N → A := fun z => ⟨r z.1 * z.2.val, A.mul_mem (hr z.1) (hNA z.2.property)⟩
    rw [← Nat.card_prod]
    apply Nat.card_le_card_of_surjective f
    intro a
    let b : B := ⟨q a.val, ⟨a.val, a.property, rfl⟩⟩
    exact ⟨(b, ⟨_, recover (show q (r b) = q a.val from eq b)⟩),
      Subtype.ext (mul_inv_cancel_left _ _)⟩
  let X := (B : Set (G ⧸ N)) ∩ commutatorSet (G ⧸ N) ^ k
  let Y := (N : Set G) ∩ commutatorSet G ^ l
  let Z := (A : Set G) ∩ commutatorSet G ^ (k + l)
  have rep : ∀ b : X, ∃ x ∈ commutatorSet G ^ k, q x = b.val := by
    intro b
    have hb := b.property.2
    rw [← lift_product q (QuotientGroup.mk'_surjective N) k] at hb
    exact hb
  choose r hr eq using rep
  have member (b : X) : r b ∈ A := by
    obtain ⟨a, ha, h⟩ := b.property.1
    have ht := A.mul_mem ha (hNA (recover (show q a = q (r b) from h.trans (eq b).symm)))
    rwa [mul_inv_cancel_left] at ht
  let f : X × Y → Z := fun z => ⟨r z.1 * z.2.val,
    A.mul_mem (member z.1) (hNA z.2.property.1),
    by rw [pow_add]; exact Set.mul_mem_mul (hr z.1) z.2.property.2⟩
  have first (x : X) (y : Y) : q (f (x,y)).val = x.val := by
    change q (r x * y.val) = _
    have hy : q y.val = 1 := (QuotientGroup.eq_one_iff _).mpr y.property.1
    rw [map_mul, eq, hy, mul_one]
  have inj : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ h
    have hxx : x = x' := Subtype.ext (by rw [← first x y, h, first])
    subst x'
    have hyy : y = y' := Subtype.ext (mul_left_cancel
      (show r x * y.val = r x * y'.val from congrArg Subtype.val h))
    rw [hyy]
  have count : X.ncard * Y.ncard ≤ Z.ncard := by
    simpa only [Nat.card_prod, Nat.card_coe_set_eq] using Nat.card_le_card_of_injective f inj
  calc
    Nat.card A ≤ Nat.card B * Nat.card N := total
    _ ≤ (c * X.ncard) * (e * Y.ncard) := Nat.mul_le_mul hq hn
    _ = (c * e) * (X.ncard * Y.ncard) := mul_mul_mul_comm _ _ _ _
    _ ≤ (c * e) * Z.ncard := Nat.mul_le_mul_left _ count

/-- A maximal solvable normal subgroup leaves a quotient with no
nontrivial solvable normal subgroup. Pull back any proposed exception. -/
lemma radical_quotient [Finite G] (R : Subgroup G) [R.Normal] [Group.IsSolvable R]
    (maxR : Maximal (fun N : Subgroup G => N.Normal ∧ Group.IsSolvable N) R) :
    ∀ A : Subgroup (G ⧸ R), A.Normal → Group.IsSolvable A → A = ⊥ := by
  intro A hA hsol
  let q := QuotientGroup.mk' R
  let P := A.comap q
  have le : R ≤ P := QuotientGroup.le_comap_mk' R A
  -- Pullback extension argument adapted from
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/96964a4129bebf34072e63422f1798be5b036f9e/reductions/Erdos1160.erdos_1160.variants.sum.R3.H1.R1.H3.R3.H2.R1.H1.R2.lean#L86-L167 (via LTS Wiki)
  let g : P →* A := (q.comp P.subtype).codRestrict A (fun x => x.property)
  have solP : Group.IsSolvable P := by
    apply Group.isSolvable_of_ker_le_range (Subgroup.inclusion le) g
    intro x hx
    have hx' : q x.val = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
    exact ⟨⟨x.val, (QuotientGroup.eq_one_iff _).mp hx'⟩, rfl⟩
  have eq : P = R := le_antisymm (maxR.2 ⟨hA.comap q, solP⟩ le) le
  have h : P.map q = A :=
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective R) A
  rw [← h, eq, Subgroup.map_eq_bot_iff]
  exact (QuotientGroup.ker_mk' R).symm.le

/-- In the quotient by L = [R,G] the image of R is precisely the
center. Every solvable normal subgroup there lies in this center. -/
lemma central_image (R : Subgroup G) [R.Normal]
    (free : ∀ A : Subgroup (G ⧸ R), A.Normal → Group.IsSolvable A → A = ⊥) :
    let L := ⁅R, (⊤ : Subgroup G)⁆
    R.map (QuotientGroup.mk' L) = Subgroup.center (G ⧸ L) ∧
    ∀ A : Subgroup (G ⧸ L), A.Normal → Group.IsSolvable A → A ≤ Subgroup.center (G ⧸ L) := by
  intro L
  let q := QuotientGroup.mk' L
  have hq := QuotientGroup.mk'_surjective L
  have central : R.map q ≤ Subgroup.center (G ⧸ L) := by
    rw [← Subgroup.commutator_top_right_eq_bot_iff_le_center,
      ← Subgroup.map_top_of_surjective q hq, ← Subgroup.map_commutator,
      Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  have le : L ≤ (QuotientGroup.mk' R).ker := by
    rw [QuotientGroup.ker_mk']
    exact Subgroup.commutator_le_left _ _
  let p := QuotientGroup.lift L (QuotientGroup.mk' R) le
  have hp : Function.Surjective p :=
    QuotientGroup.lift_surjective_of_surjective L _ (QuotientGroup.mk'_surjective R) le
  have inside (A : Subgroup (G ⧸ L)) (hn : A.Normal) (hs : Group.IsSolvable A) :
      A ≤ R.map q := by
    have hsol : Group.IsSolvable (A.map p) :=
      Group.isSolvable_of_surjective (p.subgroupMap_surjective A)
    have zero := (A.map_eq_bot_iff.mp (free (A.map p) (hn.map p hp) hsol))
    intro a ha
    obtain ⟨x, rfl⟩ := hq a
    have hx : (QuotientGroup.mk' R) x = 1 := MonoidHom.mem_ker.mp (zero ha)
    exact ⟨x, (QuotientGroup.eq_one_iff _).mp hx, rfl⟩
  have hsc : Group.IsSolvable (Subgroup.center (G ⧸ L)) :=
    Group.isSolvable_of_comm (fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.property a.val))
  exact ⟨le_antisymm central (inside _ inferInstance hsc),
    fun A hn hs => (inside A hn hs).trans central⟩

/-- The entire section [R,G]/[R,R] is covered, with only d extra factors. -/
lemma section_width (R : Subgroup G) [R.Normal] {d : ℕ}
    (hg : ∃ s : Finset G, s.card ≤ d ∧ Subgroup.closure (s : Set G) = ⊤) :
    let D := ⁅R,R⁆
    let q := QuotientGroup.mk' D
    ((⁅R, (⊤ : Subgroup G)⁆.map q) : Set (G ⧸ D)) ⊆ commutatorSet (G ⧸ D) ^ d := by
  intro D q
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective D
  have normal : (R.map q).Normal := (inferInstance : R.Normal).map q sur
  have ab : ⁅R.map q, R.map q⁆ = ⊥ := by
    rw [← Subgroup.map_commutator, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  obtain ⟨s, hs, gen⟩ := finite_mark (q.comp (free_cover hg).choose)
    (sur.comp (free_cover hg).choose_spec)
  rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective q sur]
  exact fun x hx => Set.pow_subset_pow_right (one_mem_commutatorSet _) hs
    (abelian_width (R.map q) ab s gen x hx)

lemma quotient_data (N : Subgroup G) [N.Normal] {d : ℕ}
    (hp : commutator G = ⊤)
    (hg : ∃ s : Finset G, s.card ≤ d ∧ Subgroup.closure (s : Set G) = ⊤) :
    commutator (G ⧸ N) = ⊤ ∧
    ∃ s : Finset (G ⧸ N), s.card ≤ d ∧ Subgroup.closure (s : Set (G ⧸ N)) = ⊤ := by
  have sur := QuotientGroup.mk'_surjective N
  constructor
  · have eq := Subgroup.map_commutator (⊤ : Subgroup G) ⊤ (QuotientGroup.mk' N)
    rw [← commutator_def, hp, Subgroup.map_top_of_surjective _ sur, ← commutator_def] at eq
    exact eq.symm
  · obtain ⟨f,hf⟩ := free_cover hg
    exact finite_mark ((QuotientGroup.mk' N).comp f) (sur.comp hf)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2309_16252_R3_H1_R1.H2 := by
  intro outer central derived d hd
  obtain ⟨k₁, c₁, h₁⟩ := outer d hd
  obtain ⟨k₂, c₂, h₂⟩ := central d hd
  obtain ⟨k₃, c₃, h₃⟩ := derived d hd
  refine ⟨k₁ + (k₂ + (d + k₃)), c₁ * (c₂ * c₃), ?_⟩
  intro G _ _ hp hg
  obtain ⟨R, maxR⟩ := (Set.toFinite {N : Subgroup G | N.Normal ∧ Group.IsSolvable N}).exists_maximal
    ⟨⊥, inferInstance, inferInstance⟩
  have hr : R.Normal := maxR.1.1
  have sr : Group.IsSolvable R := maxR.1.2
  let L := ⁅R, (⊤ : Subgroup G)⁆
  let D := ⁅R,R⁆
  have free := radical_quotient R maxR
  obtain ⟨eq, cent⟩ := central_image R free
  obtain ⟨hpR, hgR⟩ := quotient_data R hp hg
  obtain ⟨hpL, hgL⟩ := quotient_data L hp hg
  have lower : Nat.card L ≤ c₃ * ((L : Set G) ∩ commutatorSet G ^ (d + k₃)).ncard := by
    rw [← one_mul c₃]
    apply extend_density L D (Subgroup.commutator_mono le_rfl le_top) d k₃ 1 c₃ _ (h₃ G hp hg R maxR)
    rw [Set.inter_eq_self_of_subset_left (section_width R hg), one_mul, ← Nat.card_coe_set_eq]
    exact le_rfl
  have middle : Nat.card R ≤ (c₂ * c₃) *
      ((R : Set G) ∩ commutatorSet G ^ (k₂ + (d + k₃))).ncard := by
    apply extend_density R L (Subgroup.commutator_le_left _ _) k₂ (d + k₃) c₂ c₃ _ lower
    rw [eq]
    exact h₂ _ hpL hgL cent
  have full := extend_density (⊤ : Subgroup G) R le_top k₁ (k₂ + (d + k₃)) c₁ (c₂ * c₃)
    (by
      rw [Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective R),
        Subgroup.coe_top, Set.univ_inter, Subgroup.card_top]
      exact h₁ _ hpR hgR free) middle
  rwa [Subgroup.card_top, Subgroup.coe_top, Set.univ_inter] at full

end OMA.R_arxiv_2309_16252_R3_H1_R1_H2_R2
