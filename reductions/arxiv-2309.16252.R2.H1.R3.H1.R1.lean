import OMAReductions.R_arxiv_2309_16252_R2_H1_R3
import Mathlib.GroupTheory.Solvable
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Group

-- Reduction arxiv-2309.16252.R2.H1.R3.H1.R1 of step arxiv-2309.16252.R2.H1.R3.H1
-- Credit: @winsid96

namespace OMA.R_arxiv_2309_16252_R2_H1_R3_H1_R1

open Function Subgroup

/-- Uniform conjugate generation over a soluble normal subgroup.
The independent supplement theorem in LTS Wiki 251ea71c0fa42b7da7eb
gives the same bound even for different supplements. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (G : Type) [Group G] [Finite G],
    commutator G = ⊤ →
    (∃ t : Finset G, t.card ≤ d ∧ closure (t : Set G) = ⊤) →
    ∀ (N : Subgroup G) [N.Normal] [Group.IsSolvable N],
      ∀ U : Subgroup G, N ⊔ U = ⊤ →
        ∃ u : Fin (d * 4) → N, (⨆ j, U.map (MulAut.conj (u j : G)).toMonoidHom) = ⊤

/-- There is no soluble radical here. K is the intersection of the
maximal proper normal subgroups. It suffices to treat a proper perfect
d-generated supplement whose intersection with K lies in its Frattini subgroup. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ b : ℕ, ∀ (G : Type) [Group G] [Finite G],
    commutator G = ⊤ →
    (∀ A : Subgroup G, A.Normal → Group.IsSolvable A → A = ⊥) →
    (∃ t : Finset G, t.card ≤ d ∧ closure (t : Set G) = ⊤) →
    ∀ (K : Subgroup G) [K.Normal],
      K = sInf {M : Subgroup G | Maximal (fun L => L.Normal ∧ L ≠ ⊤) M} →
      ∀ V : Subgroup G, V ≠ ⊤ → K ⊔ V = ⊤ → K.subgroupOf V ≤ frattini V →
        commutator V = ⊤ →
        (∃ t : Finset V, t.card ≤ d ∧ closure (t : Set V) = ⊤) →
        ∃ y : Fin (b + 1) → G, (⨆ i, V.map (MulAut.conj (y i)).toMonoidHom) = ⊤

variable {G : Type} [Group G]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/25819cc3c45f622f677773c564da0d9889a7be3a/reductions/mo-154025.R1.lean#L136-L153 (via LTS Wiki)
private lemma simple_quotient_of_maximal {G : Type} [Group G] {N : Subgroup G} [N.Normal]
    (hN : Maximal (fun M : Subgroup G => M.Normal ∧ M ≠ ⊤) N) : IsSimpleGroup (G ⧸ N) := by
  have : Nontrivial (G ⧸ N) := QuotientGroup.nontrivial_iff.mpr hN.1.2
  refine ⟨?_⟩
  intro S hS
  by_cases htop : S = ⊤
  · exact Or.inr htop
  left
  let q := QuotientGroup.mk' N
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective N
  have hle : N ≤ S.comap q := by
    simpa only [q, QuotientGroup.ker_mk'] using S.ker_le_comap q
  have hproper : S.comap q ≠ ⊤ := fun he =>
    htop (Subgroup.comap_injective hq (he.trans (Subgroup.comap_top q).symm))
  have hge : S.comap q ≤ N := hN.2 ⟨hS.comap q, hproper⟩ hle
  apply Subgroup.comap_injective hq
  change S.comap q = q.ker
  simpa only [q, QuotientGroup.ker_mk'] using le_antisymm hge hle

lemma perfect_image {Q : Type} [Group Q] (hp : commutator G = ⊤)
    (p : G →* Q) (sur : Surjective p) : commutator Q = ⊤ := by
  have eq := map_commutator_eq G p
  rw [hp, map_top_of_surjective _ sur, p.range_eq_top_of_surjective sur] at eq
  exact eq.symm

/-- All maximal normal quotients can be prescribed independently.
We use the separation criterion from the parent reduction. -/
lemma semisimple_quotient [Finite G] (hp : commutator G = ⊤) :
    ∃ (I : Type) (_ : Finite I) (S : I → Type) (_ : ∀ i, Group (S i))
      (_ : ∀ i, Finite (S i)) (_ : ∀ i, IsSimpleGroup (S i)) (q : G →* ∀ i, S i),
      Surjective q ∧ (∀ i, commutator (S i) = ⊤ ∧ center (S i) = ⊥) ∧
      q.ker = sInf {M : Subgroup G | Maximal (fun L => L.Normal ∧ L ≠ ⊤) M} := by
  let I := {M : Subgroup G // Maximal (fun L => L.Normal ∧ L ≠ ⊤) M}
  have norm (i : I) : i.val.Normal := i.property.1.1
  let S (i : I) := G ⧸ i.val
  have simple (i : I) : IsSimpleGroup (S i) := simple_quotient_of_maximal i.property
  let f (i : I) : G →* S i := QuotientGroup.mk' i.val
  have onto (i : I) : Surjective (f i) := QuotientGroup.mk'_surjective i.val
  have perf (i : I) := perfect_image hp (f i) (onto i)
  have sep (i j : I) (ne : i ≠ j) : ¬ (f i).ker ≤ (f j).ker := by
    rw [show (f i).ker = i.val from QuotientGroup.ker_mk' _,
      show (f j).ker = j.val from QuotientGroup.ker_mk' _]
    exact fun h => ne (Subtype.ext (le_antisymm h (i.property.2 j.property.1 h)))
  let q : G →* ∀ i, S i :=
    { toFun := fun g i => f i g
      map_one' := funext fun i => map_one (f i)
      map_mul' := fun x y => funext fun i => map_mul (f i) x y }
  refine ⟨I, inferInstance, S, inferInstance, inferInstance, simple, q, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, hx⟩ := OMA.R_arxiv_2309_16252_R2_H1_R3.simultaneous f onto perf sep y
    exact ⟨x, funext hx⟩
  · intro i
    refine ⟨perf i, (inferInstance : (center (S i)).Normal).eq_bot_or_eq_top.resolve_right ?_⟩
    intro h
    exact top_ne_bot ((perf i).symm.trans ((commutator_eq_bot_iff_center_eq_top (S i)).2 h))
  · ext g
    rw [MonoidHom.mem_ker, Subgroup.mem_sInf]
    constructor
    · intro h M hm
      have : M.Normal := hm.1.1
      exact (QuotientGroup.eq_one_iff g).mp (congrFun h (⟨M, hm⟩ : I))
    · intro h
      exact funext fun i => (QuotientGroup.eq_one_iff g).mpr (h i.val i.property)

/-- Minimize inside the specified subgroup. Its resulting Frattini
cover is still perfect and generated by at most d elements. -/
lemma refine_cover [Finite G] {Q : Type} [Group Q] (q : G →* Q)
    (perf : commutator Q = ⊤) {d : ℕ}
    (gen : ∃ t : Finset Q, t.card ≤ d ∧ closure (t : Set Q) = ⊤)
    (U : Subgroup G) (onto : Surjective (q.comp U.subtype)) :
    ∃ V : Subgroup G, V ≤ U ∧ q.ker ⊔ V = ⊤ ∧ q.ker.subgroupOf V ≤ frattini V ∧
      commutator V = ⊤ ∧ ∃ t : Finset V, t.card ≤ d ∧ closure (t : Set V) = ⊤ := by
  classical
  let C := {V : Subgroup G | V.map q = ⊤ ∧ V ≤ U}
  have full : U.map q = ⊤ := by
    simpa only [MonoidHom.range_comp, range_subtype] using
      MonoidHom.range_eq_top.mpr onto
  obtain ⟨V, ⟨hv, sub⟩, mn⟩ := (Set.toFinite C).exists_minimal ⟨U, full, le_rfl⟩
  let p := q.comp V.subtype
  have sur : Surjective p := by
    rw [← MonoidHom.range_eq_top, MonoidHom.range_comp, range_subtype]
    exact hv
  have minimal : ∀ W : Subgroup V, W.map p = ⊤ → W = ⊤ := by
    intro W hw
    have le := map_subtype_le W
    have e : (W.map V.subtype).map q = ⊤ := by rw [map_map]; exact hw
    apply map_injective V.subtype_injective
    rw [← MonoidHom.range_eq_map, range_subtype]
    exact le_antisymm le (mn ⟨e, le.trans sub⟩ le)
  refine ⟨V, sub, ?_, OMA.R_arxiv_2309_16252_R2_H1_R3.frattini_of_minimal p sur minimal, minimal _ ?_, ?_⟩
  · rw [sup_comm, ← comap_map_eq, hv, comap_top]
  · rw [map_commutator_eq, p.range_eq_top_of_surjective sur, ← commutator_def, perf]
  · obtain ⟨s, hc, hs⟩ := gen
    choose u hu using sur
    refine ⟨s.image u, Finset.card_image_le.trans hc, minimal _ ?_⟩
    rw [MonoidHom.map_closure, Finset.coe_image, Set.image_image]
    simpa only [hu, Set.image_id'] using hs

/-- Choose a maximal soluble normal subgroup. A soluble normal subgroup
downstairs would give a soluble extension upstairs. -/
lemma radical_quotient [Finite G] :
    ∃ (N : Subgroup G) (_ : N.Normal), Group.IsSolvable N ∧
      ∀ A : Subgroup (G ⧸ N), A.Normal → Group.IsSolvable A → A = ⊥ := by
  classical
  let pool := {N : Subgroup G | N.Normal ∧ Group.IsSolvable N}
  have start : (⊥ : Subgroup G) ∈ pool := ⟨inferInstance, inferInstance⟩
  obtain ⟨N, ⟨hn, sol⟩, maxi⟩ := (Set.toFinite pool).exists_maximal ⟨⊥, start⟩
  refine ⟨N, hn, sol, ?_⟩
  intro A ha sa
  let π := QuotientGroup.mk' N
  let B := A.comap π
  have sub : N ≤ B := by
    intro x hx
    change π x ∈ A
    rw [show π x = 1 from (QuotientGroup.eq_one_iff x).2 hx]
    exact A.one_mem
  let j := Subgroup.inclusion sub
  let f : B →* A := (π.comp B.subtype).codRestrict A (fun b => b.2)
  have ker : f.ker ≤ j.range := by
    intro b hb
    have e : π b = 1 := congrArg Subtype.val (show f b = 1 from hb)
    exact ⟨⟨b, (QuotientGroup.eq_one_iff (b : G)).1 e⟩, rfl⟩
  have back : B ≤ N :=
    maxi ⟨inferInstance, Group.isSolvable_of_ker_le_range j f ker⟩ sub
  apply eq_bot_iff.mpr
  intro a ax
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N a
  exact (QuotientGroup.eq_one_iff x).2 (back ax)

/-- Conjugate generation modulo N gives a supplement before taking any
further conjugates. There is no cost in the length of the first tuple. -/
lemma lift_supplement {m : ℕ} (N : Subgroup G) [N.Normal] (U : Subgroup G)
    (y : Fin m → G ⧸ N)
    (hy : (⨆ i, (U.map (QuotientGroup.mk' N)).map (MulAut.conj (y i)).toMonoidHom) = ⊤) :
    ∃ x : Fin m → G, N ⊔ (⨆ i, U.map (MulAut.conj (x i)).toMonoidHom) = ⊤ := by
  let π := QuotientGroup.mk' N
  choose x hx using fun i => QuotientGroup.mk'_surjective N (y i)
  refine ⟨x, ?_⟩
  have eq (i : Fin m) : (U.map (MulAut.conj (x i)).toMonoidHom).map π =
      (U.map π).map (MulAut.conj (y i)).toMonoidHom := by
    rw [map_map, map_map]
    congr 1
    ext z
    change π (x i * z * (x i)⁻¹) = y i * π z * (y i)⁻¹
    rw [map_mul, map_mul, map_inv, show π (x i) = y i from hx i]
  have hl : (⨆ i, U.map (MulAut.conj (x i)).toMonoidHom).map π = ⊤ := by
    rw [Subgroup.map_iSup]
    simp only [eq]
    exact hy
  have c := congrArg (Subgroup.comap π) hl
  rw [comap_map_eq, comap_top, show π.ker = N from QuotientGroup.ker_mk' N] at c
  rw [sup_comm]
  exact c

/-- Flatten the two consecutive families of conjugates. -/
lemma compose_tuples {m k : ℕ} (U : Subgroup G) (x : Fin m → G) (v : Fin k → G)
    (h : (⨆ j, (⨆ i, U.map (MulAut.conj (x i)).toMonoidHom).map
      (MulAut.conj (v j)).toMonoidHom) = ⊤) :
    ∃ z : Fin (k * m) → G, (⨆ t, U.map (MulAut.conj (z t)).toMonoidHom) = ⊤ := by
  let e : Fin k × Fin m ≃ Fin (k * m) := finProdFinEquiv
  refine ⟨fun t => v (e.symm t).1 * x (e.symm t).2, top_unique ?_⟩
  rw [← h]
  refine iSup_le fun j => ?_
  rw [Subgroup.map_iSup]
  refine iSup_le fun i => le_iSup_of_le (e (j, i)) ?_
  simp only [Equiv.symm_apply_apply, map_map]
  apply le_of_eq
  congr 1
  ext z
  change v j * (x i * z * (x i)⁻¹) * (v j)⁻¹ = v j * x i * z * (v j * x i)⁻¹
  group

/-- The cost of restoring the radical is at most a factor of 4d.
The map and the bound work simultaneously for all supplements. -/
theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R2_H1_R3.H1 := by
  intro lift base d hd
  obtain ⟨b, hm⟩ := base d hd
  refine ⟨d * 4 * (b + 1), ?_⟩
  intro G _ _ hp _ gen
  obtain ⟨N, hn, sn, clean⟩ := radical_quotient (G := G)
  let π := QuotientGroup.mk' N
  have sur : Surjective π := QuotientGroup.mk'_surjective N
  have perf := perfect_image hp π sur
  have down := OMA.R_arxiv_2309_16252_R2_H1_R3.generated_image π sur gen
  obtain ⟨I, fi, S, gs, fs, ss, q, hq, hs, hk⟩ := semisimple_quotient perf
  refine ⟨I, fi, S, gs, fs, ss, q.comp π, hq.comp sur, hs, ?_⟩
  intro U hu
  have onto : Surjective (q.comp (U.map π).subtype) := by
    intro a
    obtain ⟨u, he⟩ := hu a
    exact ⟨⟨π u, u, u.2, rfl⟩, he⟩
  obtain ⟨V, sub, cov, hf, pv, gv⟩ := refine_cover q (perfect_image perf q hq)
    (OMA.R_arxiv_2309_16252_R2_H1_R3.generated_image q hq down) (U.map π) onto
  have ex : ∃ y : Fin (b + 1) → G ⧸ N,
      (⨆ i, V.map (MulAut.conj (y i)).toMonoidHom) = ⊤ := by
    by_cases all : V = ⊤
    · refine ⟨fun _ => 1, top_unique (le_iSup_of_le 0 ?_)⟩
      intro x _
      exact ⟨x, by rw [all]; trivial, show (1 : G ⧸ N) * x * 1⁻¹ = x by simp⟩
    exact hm _ perf clean down q.ker hk V all cov hf pv gv
  obtain ⟨y, hy⟩ := ex
  have hy' : (⨆ i, (U.map π).map (MulAut.conj (y i)).toMonoidHom) = ⊤ :=
    top_unique (hy.ge.trans (iSup_mono fun _ => Subgroup.map_mono sub))
  obtain ⟨x, hx⟩ := lift_supplement N U y hy'
  obtain ⟨u, hu'⟩ := lift d hd G hp gen N _ hx
  exact compose_tuples U x (fun j => u j) hu'

end OMA.R_arxiv_2309_16252_R2_H1_R3_H1_R1
