import FormalConjectures.Kourovka.«1_40»

/-
# Kourovka 1.40: Zorn's theorem, Gruenberg's theorem, and reduction to non-residually-finite cores

Credit: @Shoomie

This reduction proves inside Lean:
1. Fitting's theorem for products of normal nilpotent subgroups.
2. Zorn's theorem (1936): every finite Engel group is nilpotent.
3. Gruenberg's theorem (1953): every solvable Engel group is locally nilpotent.
4. The nilpotent-intersection (hence locally-nilpotent, locally-solvable, and locally-finite
   intersection) theorem for products of normal Engel subgroups.
5. Three-generator finite-generation and maximal-avoiding centerless localization.

It reduces Kourovka Problem 1.40 to two hypotheses:
- `H1` (Wilson's theorem, 1991): every finitely generated residually finite Engel group is nilpotent.
- `H2`: the 3-generator finitely-generated infinite non-solvable centerless non-residually-finite core.
-/

namespace OMA.R_Kourovka_1_40_kourovka_1_40_R3

open Kourovka.«1.40» Subgroup
open scoped commutatorElement IsMulCommutative

/-- Wilson's theorem (1991): every finitely generated residually finite Engel group is nilpotent. -/
def H1 : Prop :=
  ∀ (I : Type) [Group I], Group.FG I → IsEngelGroup I →
    (∀ x : I, x ≠ 1 → ∃ N : Subgroup I, N.Normal ∧ Finite (I ⧸ N) ∧ x ∉ N) →
    Group.IsNilpotent I

/-- Open core: 3-generator product of normal Engel subgroups whose finitely generated overlap is
infinite, non-solvable, centerless, non-residually-finite, and hits every nontrivial normal subgroup. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (H K : Subgroup G),
    H.Normal → K.Normal → IsEngelGroup H → IsEngelGroup K →
    ∀ h ∈ H, ∀ k ∈ K, ∀ z ∈ H ⊓ K,
    Subgroup.closure ({h, k, z} : Set G) = ⊤ →
    H.FG → K.FG → (H ⊓ K : Subgroup G).FG →
    Infinite (H ⊓ K : Subgroup G) →
    ¬ Group.IsSolvable (H ⊓ K : Subgroup G) →
    Subgroup.center (H ⊓ K : Subgroup G) = ⊥ →
    (∃ x : (H ⊓ K : Subgroup G), x ≠ 1 ∧
      ∀ N : Subgroup (H ⊓ K : Subgroup G), N.Normal →
        Finite ((H ⊓ K : Subgroup G) ⧸ N) → x ∈ N) →
    (∀ D : Subgroup G, D.Normal → D ≤ H ⊓ K → D ≠ ⊥ →
      ∃ n, engelCommutator z (h * k) n ∈ D) →
    ∃ n, engelCommutator z (h * k) n = 1

section BasicEngel

variable {G Q : Type*} [Group G] [Group Q]

private lemma engel_add (x y : G) (a b : ℕ) :
    engelCommutator x y (a + b) = engelCommutator (engelCommutator x y a) y b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg (fun w => ⁅w, y⁆) ih

private lemma engel_map (f : G →* Q) (x y : G) (n : ℕ) :
    f (engelCommutator x y n) = engelCommutator (f x) (f y) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [engelCommutator, map_commutatorElement, ih]

private lemma engel_mem_normal (D : Subgroup G) [D.Normal] {x : G} (hx : x ∈ D) (y : G) :
    ∀ n, engelCommutator x y n ∈ D
  | 0 => hx
  | n + 1 =>
    commutator_le_left D (⊤ : Subgroup G)
      (commutator_mem_commutator (engel_mem_normal D hx y n) (mem_top y))

private lemma engel_of_surj (f : G →* Q) (hf : Function.Surjective f) (eG : IsEngelGroup G) :
    IsEngelGroup Q := by
  intro y x
  obtain ⟨v, rfl⟩ := hf y
  obtain ⟨u, rfl⟩ := hf x
  obtain ⟨n, hn⟩ := eG v u
  exact ⟨n, (engel_map f u v n).symm.trans (by rw [hn, map_one])⟩

private lemma engel_of_inj (f : G →* Q) (hf : Function.Injective f) (eQ : IsEngelGroup Q) :
    IsEngelGroup G := by
  intro y x
  obtain ⟨n, hn⟩ := eQ (f y) (f x)
  exact ⟨n, hf ((engel_map f x y n).trans (by rw [hn, map_one]))⟩

private lemma engel_subgroup (H : Subgroup G) (eG : IsEngelGroup G) : IsEngelGroup H :=
  engel_of_inj H.subtype Subtype.val_injective eG

private lemma engel_quotient (N : Subgroup G) [N.Normal] (eG : IsEngelGroup G) :
    IsEngelGroup (G ⧸ N) :=
  engel_of_surj (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) eG

private lemma engel_map_subgroup (f : G →* Q) (P : Subgroup G) (eP : IsEngelGroup P) :
    IsEngelGroup (P.map f) :=
  engel_of_surj (f.subgroupMap P) (f.subgroupMap_surjective P) eP

private lemma engel_comap_subtype (H T : Subgroup G) (eH : IsEngelGroup H) :
    IsEngelGroup (H.comap T.subtype) := by
  let f : H.comap T.subtype →* H :=
    (T.subtype.comp (H.comap T.subtype).subtype).codRestrict H (fun x => x.property)
  refine engel_of_inj f ?_ eH
  intro a b h
  exact Subtype.ext (Subtype.ext (congrArg (fun v : H => (v : G)) h))

private lemma ambient_engel (H : Subgroup G) [H.Normal] (eH : IsEngelGroup H)
    {h : G} (hh : h ∈ H) : IsEngelElement h := by
  intro x
  have hx : ⁅x, h⁆ ∈ H :=
    commutator_le_right (⊤ : Subgroup G) H (commutator_mem_commutator (mem_top x) hh)
  obtain ⟨n, hn⟩ := eH ⟨h, hh⟩ ⟨⁅x, h⁆, hx⟩
  refine ⟨1 + n, ?_⟩
  rw [engel_add]
  exact (engel_map H.subtype ⟨⁅x, h⁆, hx⟩ ⟨h, hh⟩ n).symm.trans (by rw [hn, map_one])

private lemma fg_top_of_group_fg (hFG : Group.FG G) : (⊤ : Subgroup G).FG := by
  obtain ⟨_, F, _, hF⟩ := Group.fg_iff'.mp hFG
  exact ⟨F, hF⟩

private lemma enter_intersection (H K : Subgroup G) [H.Normal] [K.Normal]
    (eH : IsEngelGroup H) (eK : IsEngelGroup K) (hsup : H ⊔ K = ⊤) (x y : G) :
    ∃ m, engelCommutator x y m ∈ H ⊓ K := by
  have qK_engel : IsEngelGroup (G ⧸ K) := by
    let f : H →* G ⧸ K := (QuotientGroup.mk' K).comp H.subtype
    refine engel_of_surj f ?_ eH
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K q
    obtain ⟨h, hh, k, hk, rfl⟩ :=
      mem_sup_of_normal_right.mp (show g ∈ H ⊔ K by rw [hsup]; exact mem_top g)
    refine ⟨⟨h, hh⟩, ?_⟩
    have hk1 : QuotientGroup.mk' K k = 1 := (QuotientGroup.eq_one_iff k).mpr hk
    change QuotientGroup.mk' K h = QuotientGroup.mk' K (h * k)
    rw [map_mul, hk1, mul_one]
  have qH_engel : IsEngelGroup (G ⧸ H) := by
    let f : K →* G ⧸ H := (QuotientGroup.mk' H).comp K.subtype
    refine engel_of_surj f ?_ eK
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H q
    obtain ⟨h, hh, k, hk, rfl⟩ :=
      mem_sup_of_normal_right.mp (show g ∈ H ⊔ K by rw [hsup]; exact mem_top g)
    refine ⟨⟨k, hk⟩, ?_⟩
    have hh1 : QuotientGroup.mk' H h = 1 := (QuotientGroup.eq_one_iff h).mpr hh
    change QuotientGroup.mk' H k = QuotientGroup.mk' H (h * k)
    rw [map_mul, hh1, one_mul]
  obtain ⟨m₁, hm₁⟩ := qK_engel (QuotientGroup.mk' K y) (QuotientGroup.mk' K x)
  have h1 : engelCommutator x y m₁ ∈ K := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' K (engelCommutator x y m₁) = 1
    rw [engel_map]
    exact hm₁
  let z := engelCommutator x y m₁
  obtain ⟨m₂, hm₂⟩ := qH_engel (QuotientGroup.mk' H y) (QuotientGroup.mk' H z)
  have h2H : engelCommutator z y m₂ ∈ H := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' H (engelCommutator z y m₂) = 1
    rw [engel_map]
    exact hm₂
  have h2K : engelCommutator z y m₂ ∈ K := engel_mem_normal K h1 y m₂
  exact ⟨m₁ + m₂, by rw [engel_add]; exact ⟨h2H, h2K⟩⟩

end BasicEngel

section CommutatorOrbitClosure

variable {G : Type*} [Group G]

private lemma engel_closure_invariant (S : Finset G) (x : G)
    (hE : ∀ s ∈ S, ∃ n, engelCommutator s x n = 1) :
    ∃ T : Finset G,
      (∀ s ∈ S, s ∈ T) ∧
      (∀ t ∈ T, ∀ N : Subgroup G, N.Normal → (∀ s ∈ S, s ∈ N) → t ∈ N) ∧
      (∀ w ∈ Subgroup.closure (T : Set G),
        x * w * x⁻¹ ∈ Subgroup.closure (T : Set G) ∧
        x⁻¹ * w * x ∈ Subgroup.closure (T : Set G)) := by
  classical
  let m : G → ℕ := fun s => if hs : s ∈ S then Classical.choose (hE s hs) else 0
  have hm : ∀ s (hs : s ∈ S), engelCommutator s x (m s) = 1 := by
    intro s hs
    simp only [m, dif_pos hs]
    exact Classical.choose_spec (hE s hs)
  let T : Finset G :=
    S.biUnion (fun s => (Finset.range (m s + 1)).image (fun j => engelCommutator s x j))
  let W : Subgroup G := Subgroup.closure (T : Set G)
  have hST : ∀ s ∈ S, s ∈ T := by
    intro s hs
    exact Finset.mem_biUnion.mpr
      ⟨s, hs, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), rfl⟩⟩
  have hTN : ∀ t ∈ T, ∀ N : Subgroup G, N.Normal → (∀ s ∈ S, s ∈ N) → t ∈ N := by
    intro t ht N hN hSN
    rcases Finset.mem_biUnion.mp ht with ⟨s, hs, hst⟩
    rcases Finset.mem_image.mp hst with ⟨j, _, rfl⟩
    exact engel_mem_normal N (hSN s hs) x j
  have hfwd_gen : ∀ t ∈ T, x * t * x⁻¹ ∈ W := by
    intro t ht
    rcases Finset.mem_biUnion.mp ht with ⟨s, hs, hst⟩
    rcases Finset.mem_image.mp hst with ⟨j, hj, rfl⟩
    have hjle : j ≤ m s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases lt_or_eq_of_le hjle with hlt | rfl
    · have h1 : engelCommutator s x j ∈ W := Subgroup.subset_closure ht
      have h2 : engelCommutator s x (j + 1) ∈ W := by
        apply Subgroup.subset_closure
        exact Finset.mem_biUnion.mpr
          ⟨s, hs, Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr (Nat.succ_lt_succ hlt), rfl⟩⟩
      have hid : x * engelCommutator s x j * x⁻¹ =
          (engelCommutator s x (j + 1))⁻¹ * engelCommutator s x j := by
        simp only [engelCommutator, commutatorElement_def]
        group
      rw [hid]
      exact mul_mem (inv_mem h2) h1
    · rw [hm s hs]
      simp only [mul_one, mul_inv_cancel, one_mem]
  have hbwd_step : ∀ s ∈ S, ∀ d ≤ m s, x⁻¹ * engelCommutator s x (m s - d) * x ∈ W := by
    intro s hs d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero, hm s hs, mul_one, inv_mul_cancel, one_mem]
    | succ d ih =>
      intro hd
      have hle : d ≤ m s := Nat.le_of_succ_le hd
      have hprev := ih hle
      have hsub : m s - (d + 1) + 1 = m s - d := by omega
      have hmem : engelCommutator s x (m s - (d + 1)) ∈ W := by
        apply Subgroup.subset_closure
        exact Finset.mem_biUnion.mpr
          ⟨s, hs, Finset.mem_image.mpr ⟨m s - (d + 1), Finset.mem_range.mpr (by omega), rfl⟩⟩
      have hid : x⁻¹ * engelCommutator s x (m s - (d + 1)) * x =
          (x⁻¹ * engelCommutator s x (m s - d) * x) * engelCommutator s x (m s - (d + 1)) := by
        rw [← hsub]
        simp only [engelCommutator, commutatorElement_def]
        group
      rw [hid]
      exact mul_mem hprev hmem
  have hbwd_gen : ∀ t ∈ T, x⁻¹ * t * x ∈ W := by
    intro t ht
    rcases Finset.mem_biUnion.mp ht with ⟨s, hs, hst⟩
    rcases Finset.mem_image.mp hst with ⟨j, hj, rfl⟩
    have hjle : j ≤ m s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjd : m s - (m s - j) = j := by omega
    rw [← hjd]
    exact hbwd_step s hs (m s - j) (Nat.sub_le _ _)
  refine ⟨T, hST, hTN, ?_⟩
  have hfwd : W.map (MulAut.conj x).toMonoidHom ≤ W := by
    rw [MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨t, ht, rfl⟩
    exact hfwd_gen t ht
  have hbwd : W.map (MulAut.conj x⁻¹).toMonoidHom ≤ W := by
    rw [MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨t, ht, rfl⟩
    simpa [MulAut.conj_apply] using hbwd_gen t ht
  intro w hw
  exact ⟨hfwd ⟨w, hw, rfl⟩, by simpa [MulAut.conj_apply] using hbwd ⟨w, hw, rfl⟩⟩

private lemma cyclic_subgroup_fg (x : G) (N : Subgroup G) :
    ∃ c ∈ N ⊓ Subgroup.closure ({x} : Set G),
      N ⊓ Subgroup.closure ({x} : Set G) = Subgroup.closure ({c} : Set G) := by
  let f : Multiplicative ℤ →* G := zpowersHom G x
  let P : Subgroup (Multiplicative ℤ) := N.comap f
  have hrange : f.range = Subgroup.closure ({x} : Set G) := by
    ext g
    simp [f, MonoidHom.mem_range, mem_closure_singleton, zpowersHom_apply]
  have hPcyc : ∃ d : ℤ, P = Subgroup.closure ({Multiplicative.ofAdd d} : Set (Multiplicative ℤ)) := by
    let Q : AddSubgroup ℤ := P.toAddSubgroup
    obtain ⟨d, hd⟩ := Int.subgroup_cyclic Q
    refine ⟨d, ?_⟩
    apply Subgroup.ext
    intro a
    have h1 : a ∈ P ↔ Multiplicative.toAdd a ∈ Q := Iff.rfl
    rw [h1, hd]
    rw [← AddSubgroup.zmultiples_eq_closure, AddSubgroup.mem_zmultiples_iff, mem_closure_singleton]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      apply Multiplicative.toAdd.injective
      simpa [zsmul_eq_mul, mul_comm] using hk
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have := congrArg Multiplicative.toAdd hk
      simpa [zsmul_eq_mul, mul_comm] using this
  obtain ⟨d, hd⟩ := hPcyc
  refine ⟨f (Multiplicative.ofAdd d), ?_, ?_⟩
  · constructor
    · have : Multiplicative.ofAdd d ∈ P := by rw [hd]; exact Subgroup.subset_closure rfl
      exact this
    · rw [← hrange]; exact ⟨Multiplicative.ofAdd d, rfl⟩
  · apply le_antisymm
    · intro g ⟨hgN, hgx⟩
      rw [← hrange] at hgx
      rcases hgx with ⟨a, rfl⟩
      have haP : a ∈ P := hgN
      rw [hd, mem_closure_singleton] at haP
      rcases haP with ⟨k, rfl⟩
      rw [map_zpow]
      exact Subgroup.mem_closure_singleton.mpr ⟨k, rfl⟩
    · apply (Subgroup.closure_le _).mpr
      rintro _ rfl
      refine ⟨?_, ?_⟩
      · have : Multiplicative.ofAdd d ∈ P := by rw [hd]; exact Subgroup.subset_closure rfl
        exact this
      · rw [← hrange]; exact ⟨Multiplicative.ofAdd d, rfl⟩

private lemma fg_of_normal_by_cyclic_engel (N : Subgroup G) [N.Normal] (x : G)
    (hsup : N ⊔ Subgroup.closure ({x} : Set G) = ⊤) (hFG : Group.FG G) (hx : IsEngelElement x) :
    N.FG := by
  classical
  obtain ⟨_, F, _, hF⟩ := Group.fg_iff'.mp hFG
  have decomp : ∀ g : G, ∃ n ∈ N, ∃ z ∈ Subgroup.closure ({x} : Set G), n * z = g := by
    intro g
    have hg : g ∈ N ⊔ Subgroup.closure ({x} : Set G) := by rw [hsup]; exact mem_top g
    exact mem_sup_of_normal_left.mp hg
  let npart : G → G := fun g => Classical.choose (decomp g)
  have hnpart_mem : ∀ g, npart g ∈ N := fun g => (Classical.choose_spec (decomp g)).1
  have hnpart_eq : ∀ g, ∃ z ∈ Subgroup.closure ({x} : Set G), npart g * z = g :=
    fun g => (Classical.choose_spec (decomp g)).2
  obtain ⟨c, hc, hc_eq⟩ := cyclic_subgroup_fg x N
  let S : Finset G := insert c (F.image npart)
  have hSN : ∀ s ∈ S, s ∈ N := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · exact hc.1
    · rcases Finset.mem_image.mp hs' with ⟨g, _, rfl⟩
      exact hnpart_mem g
  obtain ⟨T, hST, hTN, hTinv⟩ := engel_closure_invariant S x (fun s _ => hx s)
  let W : Subgroup G := Subgroup.closure (T : Set G)
  have hWN : W ≤ N := (Subgroup.closure_le _).mpr (fun t ht => hTN t ht N inferInstance hSN)
  have hWsup : W ⊔ Subgroup.closure ({x} : Set G) = ⊤ := by
    apply top_unique
    rw [← hF, Subgroup.closure_le]
    intro g hg
    obtain ⟨z, hz, hgz⟩ := hnpart_eq g
    rw [← hgz]
    have hng : npart g ∈ W :=
      Subgroup.subset_closure (hST _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem npart hg)))
    exact mul_mem (mem_sup_left hng) (mem_sup_right hz)
  have hWnorm : W.Normal := by
    rw [← normalizer_eq_top_iff]
    apply top_unique
    rw [← hWsup, sup_le_iff]
    refine ⟨le_normalizer, ?_⟩
    rw [Subgroup.closure_le, Set.singleton_subset_iff]
    change x ∈ Subgroup.normalizer (W : Set G)
    rw [mem_normalizer_iff]
    intro w
    constructor
    · intro hw; exact (hTinv w hw).1
    · intro hw
      have h1 := (hTinv (x * w * x⁻¹) hw).2
      simpa [mul_assoc] using h1
  have hEq : W = N := by
    apply le_antisymm hWN
    intro a ha
    have ha' : a ∈ W ⊔ Subgroup.closure ({x} : Set G) := by rw [hWsup]; exact mem_top a
    obtain ⟨w, hw, z, hz, rfl⟩ := mem_sup_of_normal_left.mp ha'
    have hzI : z ∈ N ⊓ Subgroup.closure ({x} : Set G) := by
      refine ⟨?_, hz⟩
      have : w⁻¹ * (w * z) ∈ N := mul_mem (inv_mem (hWN hw)) ha
      simpa using this
    rw [hc_eq] at hzI
    have hcW : c ∈ W := Subgroup.subset_closure (hST c (Finset.mem_insert_self c _))
    have hzW : z ∈ W := ((Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr hcW)) hzI
    exact mul_mem hw hzW
  exact ⟨T, hEq⟩

end CommutatorOrbitClosure

section FittingAndZorn

variable {G : Type*} [Group G]

private lemma lcs_normal (H : Subgroup G) [H.Normal] : ∀ n, (H.lowerCentralSeries n).Normal
  | 0 => inferInstance
  | n + 1 => by
    rw [Subgroup.lowerCentralSeries_succ]
    have := lcs_normal H n
    infer_instance

private lemma comm_iSup_le {ι : Sort*} (S : ι → Subgroup G) (Y Z : Subgroup G) [hZ : Z.Normal]
    (h : ∀ i, ⁅S i, Y⁆ ≤ Z) : ⁅⨆ i, S i, Y⁆ ≤ Z := by
  rw [commutator_le]
  intro x hx y hy
  refine iSup_induction S (C := fun x => ⁅x, y⁆ ∈ Z) hx ?_ ?_ ?_
  · intro i x hx
    exact commutator_le.mp (h i) x hx y hy
  · simp
  · intro x x' hx hx'
    have e : ⁅x * x', y⁆ = (x * ⁅x', y⁆ * x⁻¹) * ⁅x, y⁆ := by group
    rw [e]
    exact mul_mem (hZ.conj_mem _ hx' x) hx

private lemma comm_sup_le (X A B Z : Subgroup G) [Z.Normal]
    (hA : ⁅X, A⁆ ≤ Z) (hB : ⁅X, B⁆ ≤ Z) : ⁅X, A ⊔ B⁆ ≤ Z := by
  rw [commutator_comm, show A ⊔ B = ⨆ b : Bool, cond b A B from by rw [iSup_bool_eq]; rfl]
  refine comm_iSup_le _ X Z ?_
  intro b
  cases b
  · rw [commutator_comm]; exact hB
  · rw [commutator_comm]; exact hA

private lemma fitting_core (H K : Subgroup G) [H.Normal] [K.Normal] (hHK : H ⊔ K = ⊤)
    (Hs Ks : ℕ → Subgroup G) (hHn : ∀ a, (Hs a).Normal) (hKn : ∀ b, (Ks b).Normal)
    (hH : ∀ a, ⁅Hs a, H⁆ ≤ Hs (a + 1)) (hK : ∀ b, ⁅Ks b, K⁆ ≤ Ks (b + 1))
    (h0 : ⊤ ≤ ⨆ p : {p : ℕ × ℕ // p.1 + p.2 = 1}, Hs p.1.1 ⊓ Ks p.1.2) :
    ∀ n, (⊤ : Subgroup G).lowerCentralSeries n ≤
      ⨆ p : {p : ℕ × ℕ // p.1 + p.2 = n + 1}, Hs p.1.1 ⊓ Ks p.1.2
  | 0 => h0
  | n + 1 => by
    rw [Subgroup.lowerCentralSeries_succ]
    refine (commutator_mono (fitting_core H K hHK Hs Ks hHn hKn hH hK h0 n) le_rfl).trans ?_
    have hnorm : (⨆ p : {p : ℕ × ℕ // p.1 + p.2 = n + 2}, Hs p.1.1 ⊓ Ks p.1.2).Normal :=
      sSup_normal _ (by rintro _ ⟨p, rfl⟩; have := hHn p.1.1; have := hKn p.1.2; infer_instance)
    refine comm_iSup_le _ ⊤ _ ?_
    rintro ⟨⟨a, b⟩, hab⟩
    rw [← hHK]
    refine comm_sup_le _ H K _ ?_ ?_
    · refine (le_trans (le_inf ((commutator_mono inf_le_left le_rfl).trans (hH a))
        ((commutator_mono inf_le_right le_rfl).trans (commutator_le_left (Ks b) H))) ?_)
      exact le_iSup (fun p : {p : ℕ × ℕ // p.1 + p.2 = n + 2} => Hs p.1.1 ⊓ Ks p.1.2)
        ⟨(a + 1, b), by omega⟩
    · refine (le_trans (le_inf ((commutator_mono inf_le_left le_rfl).trans (commutator_le_left (Hs a) K))
        ((commutator_mono inf_le_right le_rfl).trans (hK b))) ?_)
      exact le_iSup (fun p : {p : ℕ × ℕ // p.1 + p.2 = n + 2} => Hs p.1.1 ⊓ Ks p.1.2)
        ⟨(a, b + 1), by omega⟩

private lemma fitting_nilpotent (H K : Subgroup G) [H.Normal] [K.Normal]
    (hHK : H ⊔ K = ⊤) (hnH : Group.IsNilpotent H) (hnK : Group.IsNilpotent K) :
    Group.IsNilpotent G := by
  obtain ⟨c, hc⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries H).mp hnH
  obtain ⟨d, hd⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries K).mp hnK
  let Hs : ℕ → Subgroup G
    | 0 => ⊤
    | a + 1 => H.lowerCentralSeries a
  let Ks : ℕ → Subgroup G
    | 0 => ⊤
    | b + 1 => K.lowerCentralSeries b
  have hHn : ∀ a, (Hs a).Normal
    | 0 => inferInstance
    | a + 1 => lcs_normal H a
  have hKn : ∀ b, (Ks b).Normal
    | 0 => inferInstance
    | b + 1 => lcs_normal K b
  have hH : ∀ a, ⁅Hs a, H⁆ ≤ Hs (a + 1)
    | 0 => commutator_le_right ⊤ H
    | a + 1 => by simp [Hs, Subgroup.lowerCentralSeries_succ]
  have hK : ∀ b, ⁅Ks b, K⁆ ≤ Ks (b + 1)
    | 0 => commutator_le_right ⊤ K
    | b + 1 => by simp [Ks, Subgroup.lowerCentralSeries_succ]
  have h0 : ⊤ ≤ ⨆ p : {p : ℕ × ℕ // p.1 + p.2 = 1}, Hs p.1.1 ⊓ Ks p.1.2 := by
    rw [← hHK, sup_le_iff]
    constructor
    · exact le_trans (by simp [Hs, Ks])
        (le_iSup (fun p : {p : ℕ × ℕ // p.1 + p.2 = 1} => Hs p.1.1 ⊓ Ks p.1.2) ⟨(1, 0), rfl⟩)
    · exact le_trans (by simp [Hs, Ks])
        (le_iSup (fun p : {p : ℕ × ℕ // p.1 + p.2 = 1} => Hs p.1.1 ⊓ Ks p.1.2) ⟨(0, 1), rfl⟩)
  have hbot : (⊤ : Subgroup G).lowerCentralSeries (c + d + 1) = ⊥ := by
    apply le_antisymm _ bot_le
    refine (fitting_core H K hHK Hs Ks hHn hKn hH hK h0 (c + d + 1)).trans ?_
    refine iSup_le ?_
    rintro ⟨⟨a, b⟩, hab⟩
    by_cases ha : c + 1 ≤ a
    · have : Hs a = ⊥ := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
        rw [show c + 1 + k = (c + k) + 1 by omega]
        exact le_antisymm
          ((Subgroup.lowerCentralSeries_antitone H (Nat.le_add_right c k)).trans (le_of_eq hc)) bot_le
      simp [this]
    · have hb : d + 1 ≤ b := by omega
      have : Ks b = ⊥ := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
        rw [show d + 1 + k = (d + k) + 1 by omega]
        exact le_antisymm
          ((Subgroup.lowerCentralSeries_antitone K (Nat.le_add_right d k)).trans (le_of_eq hd)) bot_le
      simp [this]
  exact Group.isNilpotent_top.mp
    ((Subgroup.isNilpotent_iff_lowerCentralSeries (⊤ : Subgroup G)).mpr ⟨c + d + 1, hbot⟩)

private lemma nat_card_lt_of_lt [Finite G] {A B : Subgroup G} (hAB : A < B) :
    Nat.card A < Nat.card B := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_not_surjective
    (inclusion hAB.le) (inclusion_injective hAB.le) ?_
  intro hsurj
  apply hAB.ne
  apply le_antisymm hAB.le
  intro x hx
  obtain ⟨⟨y, hy⟩, hyx⟩ := hsurj ⟨x, hx⟩
  have hval : y = x := congrArg Subtype.val hyx
  exact hval ▸ hy

private lemma exists_coatom_le_of_finite [Finite G] {H : Subgroup G} (hH : H < ⊤) :
    ∃ M : Subgroup G, H ≤ M ∧ IsCoatom M := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let S : Finset (Subgroup G) := Finset.univ.filter (fun K => H ≤ K ∧ K < ⊤)
  have hSne : S.Nonempty := ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hH⟩⟩
  obtain ⟨M, hMS, hMmax⟩ := S.exists_max_image (fun K => Nat.card K) hSne
  have hHM : H ≤ M := (Finset.mem_filter.mp hMS).2.1
  have hMlt : M < ⊤ := (Finset.mem_filter.mp hMS).2.2
  refine ⟨M, hHM, ne_of_lt hMlt, ?_⟩
  intro K hMK
  by_contra hKne
  have hKlt : K < ⊤ := lt_of_le_of_ne le_top hKne
  have hKS : K ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHM.trans hMK.le, hKlt⟩
  have hle := hMmax K hKS
  have hlt : Nat.card M < Nat.card K := nat_card_lt_of_lt hMK
  omega

private lemma isCoatom_map_conj (M : Subgroup G) (g : G) (hM : IsCoatom M) :
    IsCoatom (M.map (MulAut.conj g).toMonoidHom) := by
  refine ⟨?_, ?_⟩
  · intro htop
    apply hM.1
    apply eq_top_iff.mpr
    intro x _
    have : g * x * g⁻¹ ∈ M.map (MulAut.conj g).toMonoidHom := by rw [htop]; exact mem_top _
    rcases this with ⟨y, hy, hyx⟩
    have hyx' : g * y * g⁻¹ = g * x * g⁻¹ := hyx
    have hy_eq : y = x := by
      have h1 : g⁻¹ * (g * y * g⁻¹) * g = g⁻¹ * (g * x * g⁻¹) * g := by rw [hyx']
      simpa [mul_assoc] using h1
    exact hy_eq ▸ hy
  · intro K hK
    let K' := K.map (MulAut.conj g⁻¹).toMonoidHom
    have hMK' : M < K' := by
      refine lt_of_le_of_ne ?_ ?_
      · intro x hx
        refine ⟨g * x * g⁻¹, hK.le ⟨x, hx, rfl⟩, ?_⟩
        change g⁻¹ * (g * x * g⁻¹) * g⁻¹⁻¹ = x
        group
      · intro heq
        apply hK.ne
        apply le_antisymm hK.le
        intro y hy
        have hyM : g⁻¹ * y * g ∈ M := by
          rw [heq]
          exact ⟨y, hy, by change g⁻¹ * y * g⁻¹⁻¹ = g⁻¹ * y * g; group⟩
        exact ⟨g⁻¹ * y * g, hyM, by change g * (g⁻¹ * y * g) * g⁻¹ = y; group⟩
    have hK'top : K' = ⊤ := hM.2 K' hMK'
    apply eq_top_iff.mpr
    intro y _
    have : g⁻¹ * y * g ∈ K' := by rw [hK'top]; exact mem_top _
    rcases this with ⟨z, hz, hzy⟩
    have hzy' : g⁻¹ * z * g⁻¹⁻¹ = g⁻¹ * y * g := hzy
    have hz_eq : z = y := by
      have h1 : g * (g⁻¹ * z * g⁻¹⁻¹) * g⁻¹ = g * (g⁻¹ * y * g) * g⁻¹ := by rw [hzy']
      simpa [mul_assoc] using h1
    exact hz_eq ▸ hz

/-- Zorn's theorem (1936): every finite Engel group is nilpotent. -/
theorem zorn_finite_engel_nilpotent :
    ∀ (n : ℕ) (G : Type*) [Group G] [Finite G],
      Nat.card G = n → IsEngelGroup G → Group.IsNilpotent G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hcard eG
    classical
    by_contra hnot
    have hcoatom : ∃ M : Subgroup G, IsCoatom M ∧ ¬ M.Normal := by
      have htfae := (Group.isNilpotent_of_finite_tfae (G := G)).out 0 2
      rw [htfae] at hnot
      push Not at hnot
      exact hnot
    obtain ⟨M₀, hM₀_coat, hM₀_not_norm⟩ := hcoatom
    have hM₀_norm_eq : Subgroup.normalizer (M₀ : Set G) = M₀ := by
      have hne : Subgroup.normalizer (M₀ : Set G) ≠ ⊤ :=
        fun h => hM₀_not_norm (normalizer_eq_top_iff.mp h)
      exact le_antisymm (by
        by_contra hle
        exact hne (hM₀_coat.2 _ (lt_of_le_of_ne le_normalizer (fun heq => hle (le_of_eq heq.symm)))))
        le_normalizer
    let _ : Fintype G := Fintype.ofFinite G
    let P : Finset (Subgroup G × Subgroup G) :=
      Finset.univ.filter (fun p => IsCoatom p.1 ∧ IsCoatom p.2 ∧ p.1 ≠ p.2)
    have conj_ne_of_not_mem : ∀ g : G, g ∉ M₀ → M₀ ≠ M₀.map (MulAut.conj g).toMonoidHom := by
      intro g hg heq
      apply hg
      rw [← hM₀_norm_eq, mem_normalizer_iff]
      intro a
      constructor
      · intro ha
        have : g * a * g⁻¹ ∈ M₀.map (MulAut.conj g).toMonoidHom := ⟨a, ha, rfl⟩
        rwa [← heq] at this
      · intro ha
        rw [heq] at ha
        rcases ha with ⟨b, hb, hba⟩
        have hba' : g * b * g⁻¹ = g * a * g⁻¹ := hba
        have hb_eq : b = a := by
          have h1 : g⁻¹ * (g * b * g⁻¹) * g = g⁻¹ * (g * a * g⁻¹) * g := by rw [hba']
          simpa [mul_assoc] using h1
        exact hb_eq ▸ hb
    have hPne : P.Nonempty := by
      obtain ⟨g, hg⟩ : ∃ g : G, g ∉ M₀ := by
        by_contra h
        push Not at h
        exact hM₀_coat.1 (eq_top_iff.mpr (fun x _ => h x))
      exact ⟨(M₀, M₀.map (MulAut.conj g).toMonoidHom),
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hM₀_coat, isCoatom_map_conj M₀ g hM₀_coat, conj_ne_of_not_mem g hg⟩⟩
    obtain ⟨⟨M₁, M₂⟩, hM12P, hM12max⟩ :=
      P.exists_max_image (fun p => Nat.card (p.1 ⊓ p.2 : Subgroup G)) hPne
    rcases (Finset.mem_filter.mp hM12P).2 with ⟨hM1_coat, hM2_coat, hM12_ne⟩
    let D : Subgroup G := M₁ ⊓ M₂
    have card_lt_top : ∀ H : Subgroup G, H < ⊤ → Nat.card H < n := by
      intro H hH
      rw [← hcard]
      have h1 : Nat.card H < Nat.card (⊤ : Subgroup G) := nat_card_lt_of_lt hH
      have h2 : Nat.card (⊤ : Subgroup G) = Nat.card G := Nat.card_congr Subgroup.topEquiv.toEquiv
      omega
    have hM1_nil : Group.IsNilpotent M₁ :=
      ih (Nat.card M₁) (card_lt_top M₁ (lt_of_le_of_ne le_top hM1_coat.1)) M₁ rfl (engel_subgroup M₁ eG)
    have hM2_nil : Group.IsNilpotent M₂ :=
      ih (Nat.card M₂) (card_lt_top M₂ (lt_of_le_of_ne le_top hM2_coat.1)) M₂ rfl (engel_subgroup M₂ eG)
    have hD_lt_M1 : D < M₁ := lt_of_le_of_ne inf_le_left (fun heq => by
      have hle : M₁ ≤ M₂ := heq ▸ inf_le_right
      exact hM12_ne (le_antisymm hle (by
        by_contra _
        exact hM2_coat.1 (hM1_coat.2 M₂ (lt_of_le_of_ne hle hM12_ne)))))
    have hD_lt_M2 : D < M₂ := lt_of_le_of_ne inf_le_right (fun heq => by
      have hle : M₂ ≤ M₁ := heq ▸ inf_le_left
      exact hM12_ne (le_antisymm (by
        by_contra _
        exact hM1_coat.1 (hM2_coat.2 M₁ (lt_of_le_of_ne hle hM12_ne.symm))) hle))
    have hD_norm : D.Normal := by
      rw [← normalizer_eq_top_iff]
      by_contra hne_top
      obtain ⟨M₃, hNle, hM3_coat⟩ := exists_coatom_le_of_finite (lt_of_le_of_ne le_top hne_top)
      have expand_gt : ∀ (M : Subgroup G), Group.IsNilpotent M → IsCoatom M → D < M → M = M₃ := by
        intro M hMnil hMcoat hDM
        let D' : Subgroup M := D.comap M.subtype
        have hD'lt : D' < ⊤ := by
          refine lt_of_le_of_ne le_top ?_
          intro htop
          apply hDM.ne
          apply le_antisymm hDM.le
          intro x hx
          have : (⟨x, hx⟩ : M) ∈ D' := by rw [htop]; exact mem_top _
          exact this
        have hnc : NormalizerCondition M := Group.normalizerCondition_of_isNilpotent
        have hlt := hnc D' hD'lt
        have hsub : D < M ⊓ M₃ := by
          refine lt_of_le_of_ne (le_inf hDM.le (le_normalizer.trans hNle)) ?_
          intro heq
          apply hlt.ne
          apply le_antisymm hlt.le
          rintro ⟨x, hxM⟩ hxN
          have hxnorm : x ∈ Subgroup.normalizer (D : Set G) := by
            rw [mem_normalizer_iff]
            intro d
            constructor
            · intro hd
              exact (mem_normalizer_iff.mp hxN ⟨d, hDM.le hd⟩).mp hd
            · intro hd
              have hxdM : x * d * x⁻¹ ∈ M := hDM.le hd
              have hdM : d ∈ M := by
                have : x⁻¹ * (x * d * x⁻¹) * x ∈ M := mul_mem (mul_mem (inv_mem hxM) hxdM) hxM
                simpa [mul_assoc] using this
              exact (mem_normalizer_iff.mp hxN ⟨d, hdM⟩).mpr hd
          have hxM3 : x ∈ M₃ := hNle hxnorm
          have hxD : x ∈ D := by rw [heq]; exact ⟨hxM, hxM3⟩
          exact hxD
        by_contra hMM3
        have hmemP : (M, M₃) ∈ P :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMcoat, hM3_coat, hMM3⟩
        have hle : Nat.card (M ⊓ M₃ : Subgroup G) ≤ Nat.card D := hM12max (M, M₃) hmemP
        have hcardlt : Nat.card D < Nat.card (M ⊓ M₃ : Subgroup G) := nat_card_lt_of_lt hsub
        omega
      exact hM12_ne ((expand_gt M₁ hM1_nil hM1_coat hD_lt_M1).trans
        (expand_gt M₂ hM2_nil hM2_coat hD_lt_M2).symm)
    by_cases hDbot : D = ⊥
    · have hM₀_ne_bot : M₀ ≠ ⊥ := fun h => hM₀_not_norm (h ▸ inferInstance)
      obtain ⟨y, hyM₀, hyne⟩ : ∃ y ∈ M₀, y ≠ 1 := by
        by_contra h
        push Not at h
        exact hM₀_ne_bot (eq_bot_iff.mpr (fun a ha => h a ha))
      obtain ⟨x, hxM₀⟩ : ∃ x : G, x ∉ M₀ := by
        by_contra h
        push Not at h
        exact hM₀_coat.1 (eq_top_iff.mpr (fun a _ => h a))
      obtain ⟨m, hm⟩ := eG y x
      have hex : ∀ m, engelCommutator x y m ∈ M₀ →
          ∃ k, engelCommutator x y k ∉ M₀ ∧ engelCommutator x y (k + 1) ∈ M₀ := by
        intro m
        induction m with
        | zero => intro h0; exact absurd h0 hxM₀
        | succ m ihm =>
          intro hmM
          by_cases h : engelCommutator x y m ∈ M₀
          · exact ihm h
          · exact ⟨m, h, hmM⟩
      obtain ⟨k, hzk, hzk1⟩ := hex m (by rw [hm]; exact one_mem M₀)
      let z := engelCommutator x y k
      have hconj_in : z * y * z⁻¹ ∈ M₀ := by
        have h1 : ⁅z, y⁆ ∈ M₀ := hzk1
        have h2 : z * y * z⁻¹ = ⁅z, y⁆ * y := by simp [commutatorElement_def, mul_assoc]
        rw [h2]
        exact mul_mem h1 hyM₀
      let M₀' := M₀.map (MulAut.conj z).toMonoidHom
      have hmemP : (M₀, M₀') ∈ P :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hM₀_coat, isCoatom_map_conj M₀ z hM₀_coat, conj_ne_of_not_mem z hzk⟩
      have hle : Nat.card (M₀ ⊓ M₀' : Subgroup G) ≤ Nat.card D := hM12max (M₀, M₀') hmemP
      have hcardD : Nat.card D = 1 := by rw [hDbot]; exact Nat.card_unique
      have hmem_inf : z * y * z⁻¹ ∈ M₀ ⊓ M₀' := ⟨hconj_in, ⟨y, hyM₀, rfl⟩⟩
      have hne_one : z * y * z⁻¹ ≠ 1 := by
        intro h1
        apply hyne
        have : z⁻¹ * (z * y * z⁻¹) * z = 1 := by rw [h1]; group
        simpa [mul_assoc] using this
      have hcard_ge : 2 ≤ Nat.card (M₀ ⊓ M₀' : Subgroup G) := by
        have hnt : Nontrivial (M₀ ⊓ M₀' : Subgroup G) :=
          ⟨⟨⟨1, one_mem _⟩, ⟨z * y * z⁻¹, hmem_inf⟩, fun h => hne_one (congrArg Subtype.val h).symm⟩⟩
        exact Finite.one_lt_card
      omega
    · have hQlt : Nat.card (G ⧸ D) < n := by
        rw [← hcard]
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup D
        have hDgt : 1 < Nat.card D := by
          have hnt : Nontrivial D := by
            obtain ⟨d, hdD, hd1⟩ : ∃ d ∈ D, d ≠ 1 := by
              by_contra h
              push Not at h
              exact hDbot (eq_bot_iff.mpr (fun a ha => h a ha))
            exact ⟨⟨⟨1, one_mem _⟩, ⟨d, hdD⟩, fun h => hd1 (congrArg Subtype.val h).symm⟩⟩
          exact Finite.one_lt_card
        have hQpos : 0 < Nat.card (G ⧸ D) := Nat.card_pos
        nlinarith
      have hQnil : Group.IsNilpotent (G ⧸ D) :=
        ih (Nat.card (G ⧸ D)) hQlt (G ⧸ D) rfl (engel_quotient D eG)
      have norm_of_coat : ∀ M : Subgroup G, IsCoatom M → D ≤ M → M.Normal := by
        intro M hMcoat hDM
        let q := QuotientGroup.mk' D
        have hsurj := QuotientGroup.mk'_surjective D
        have hker : q.ker ≤ M := by rw [QuotientGroup.ker_mk']; exact hDM
        have hMq_coat : IsCoatom (M.map q) := by
          refine ⟨?_, ?_⟩
          · intro htop
            apply hMcoat.1
            rw [← comap_map_eq_self hker, htop, comap_top]
          · intro K hK
            have hMK : M < K.comap q := by
              refine lt_of_le_of_ne (by rw [← comap_map_eq_self hker]; exact comap_mono hK.le) ?_
              intro heq
              apply hK.ne
              have h1 := congrArg (fun S : Subgroup G => S.map q) heq
              rw [map_comap_eq_self_of_surjective hsurj] at h1
              exact h1
            have htop := hMcoat.2 (K.comap q) hMK
            rw [← map_comap_eq_self_of_surjective hsurj K, htop, map_top_of_surjective q hsurj]
        have hMq_norm : (M.map q).Normal := by
          have htfae := (Group.isNilpotent_of_finite_tfae (G := G ⧸ D)).out 0 2
          exact htfae.mp hQnil (M.map q) hMq_coat
        rw [← comap_map_eq_self hker]
        exact hMq_norm.comap q
      have hM1_norm : M₁.Normal := norm_of_coat M₁ hM1_coat inf_le_left
      have hM2_norm : M₂.Normal := norm_of_coat M₂ hM2_coat inf_le_right
      have hsup : M₁ ⊔ M₂ = ⊤ :=
        hM1_coat.2 (M₁ ⊔ M₂) (lt_of_le_of_ne le_sup_left (fun heq => by
          have h21 : M₂ ≤ M₁ := by
            have : M₁ ⊔ M₂ = M₁ := heq.symm
            exact this ▸ le_sup_right
          exact hM12_ne (le_antisymm (by
            by_contra _
            exact hM1_coat.1 (hM2_coat.2 M₁ (lt_of_le_of_ne h21 hM12_ne.symm))) h21)))
      exact hnot (fitting_nilpotent M₁ M₂ hsup hM1_nil hM2_nil)

end FittingAndZorn

section Gruenberg

variable {G : Type*} [Group G]

private lemma lcs_fg_mod_next (W : Subgroup G) (hW : W.FG) :
    ∀ k, ∃ F : Finset G, (∀ a ∈ F, a ∈ W.lowerCentralSeries k) ∧
      W.lowerCentralSeries k = Subgroup.closure (F : Set G) ⊔ W.lowerCentralSeries (k + 1) := by
  classical
  obtain ⟨F₀, hF₀⟩ := hW
  intro k
  induction k with
  | zero =>
    refine ⟨F₀, fun a ha => by
      rw [Subgroup.lowerCentralSeries_zero, ← hF₀]; exact Subgroup.subset_closure ha, ?_⟩
    rw [Subgroup.lowerCentralSeries_zero, hF₀]
    exact (sup_of_le_left (Subgroup.lowerCentralSeries_le_self W 1)).symm
  | succ k ih =>
    obtain ⟨Fk, hFk_mem, hFk_eq⟩ := ih
    let F1 : Finset G := (Fk ×ˢ F₀).image (fun p => ⁅p.1, p.2⁆)
    have hF1_mem : ∀ c ∈ F1, c ∈ W.lowerCentralSeries (k + 1) := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨⟨a, b⟩, hab, rfl⟩
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
      rw [Subgroup.lowerCentralSeries_succ]
      exact commutator_mem_commutator (hFk_mem a ha) (by rw [← hF₀]; exact Subgroup.subset_closure hb)
    let L : Subgroup G := Subgroup.closure (F1 : Set G) ⊔ W.lowerCentralSeries (k + 2)
    have hL_le : L ≤ W.lowerCentralSeries (k + 1) :=
      sup_le ((Subgroup.closure_le _).mpr hF1_mem) (Subgroup.lowerCentralSeries_antitone W (Nat.le_succ _))
    have hW_norm_L : ∀ w ∈ W, ∀ u ∈ L, w * u * w⁻¹ ∈ L := by
      intro w hw u hu
      have hu1 : u ∈ W.lowerCentralSeries (k + 1) := hL_le hu
      have hcomm : ⁅u, w⁆ ∈ W.lowerCentralSeries (k + 2) := by
        rw [Subgroup.lowerCentralSeries_succ]
        exact commutator_mem_commutator hu1 hw
      have hid : w * u * w⁻¹ = ⁅u, w⁆⁻¹ * u := by simp [commutatorElement_def]; group
      rw [hid]
      exact mul_mem (inv_mem (mem_sup_right hcomm)) hu
    refine ⟨F1, hF1_mem, le_antisymm ?_ hL_le⟩
    rw [Subgroup.lowerCentralSeries_succ, commutator_le]
    intro a ha b hb
    have hsub_b : ∀ x ∈ W.lowerCentralSeries k, (∀ t ∈ F₀, ⁅x, t⁆ ∈ L) → ⁅x, b⁆ ∈ L := by
      intro x hx hxt
      let S : Subgroup G :=
        { carrier := {y | y ∈ W ∧ ⁅x, y⁆ ∈ L}
          mul_mem' := by
            rintro y₁ y₂ ⟨hy₁W, hy₁L⟩ ⟨hy₂W, hy₂L⟩
            refine ⟨mul_mem hy₁W hy₂W, ?_⟩
            have hid : ⁅x, y₁ * y₂⁆ = ⁅x, y₁⁆ * (y₁ * ⁅x, y₂⁆ * y₁⁻¹) := by
              simp [commutatorElement_def]; group
            rw [hid]
            exact mul_mem hy₁L (hW_norm_L y₁ hy₁W _ hy₂L)
          one_mem' := ⟨one_mem W, by simp [one_mem]⟩
          inv_mem' := by
            rintro y ⟨hyW, hyL⟩
            refine ⟨inv_mem hyW, ?_⟩
            have hid : ⁅x, y⁻¹⁆ = y⁻¹ * ⁅x, y⁆⁻¹ * y := by
              simp [commutatorElement_def]; group
            rw [hid]
            simpa using hW_norm_L y⁻¹ (inv_mem hyW) _ (inv_mem hyL) }
      have hWS : W ≤ S := by
        rw [← hF₀, Subgroup.closure_le]
        intro t ht
        exact ⟨by rw [← hF₀]; exact Subgroup.subset_closure ht, hxt t ht⟩
      exact (hWS hb).2
    refine hsub_b a ha ?_
    intro t ht
    have htW : t ∈ W := by rw [← hF₀]; exact Subgroup.subset_closure ht
    let S' : Subgroup G :=
      { carrier := {x | x ∈ W.lowerCentralSeries k ∧ ⁅x, t⁆ ∈ L}
        mul_mem' := by
          rintro x₁ x₂ ⟨hx₁, hx₁L⟩ ⟨hx₂, hx₂L⟩
          refine ⟨mul_mem hx₁ hx₂, ?_⟩
          have hid : ⁅x₁ * x₂, t⁆ = (x₁ * ⁅x₂, t⁆ * x₁⁻¹) * ⁅x₁, t⁆ := by
            simp [commutatorElement_def]; group
          rw [hid]
          exact mul_mem (hW_norm_L x₁ (Subgroup.lowerCentralSeries_le_self W k hx₁) _ hx₂L) hx₁L
        one_mem' := ⟨one_mem _, by simp [one_mem]⟩
        inv_mem' := by
          rintro x ⟨hx, hxL⟩
          refine ⟨inv_mem hx, ?_⟩
          have hid : ⁅x⁻¹, t⁆ = x⁻¹ * ⁅x, t⁆⁻¹ * x := by
            simp [commutatorElement_def]; group
          rw [hid]
          simpa using hW_norm_L x⁻¹ (inv_mem (Subgroup.lowerCentralSeries_le_self W k hx)) _ (inv_mem hxL) }
    have hleS' : W.lowerCentralSeries k ≤ S' := by
      rw [hFk_eq, sup_le_iff]
      refine ⟨(Subgroup.closure_le _).mpr ?_, ?_⟩
      · intro c hc
        refine ⟨hFk_mem c hc, mem_sup_left (Subgroup.subset_closure ?_)⟩
        exact Finset.mem_image.mpr ⟨(c, t), Finset.mem_product.mpr ⟨hc, ht⟩, rfl⟩
      · intro c hc
        refine ⟨Subgroup.lowerCentralSeries_antitone W (Nat.le_succ k) hc, mem_sup_right ?_⟩
        rw [Subgroup.lowerCentralSeries_succ]
        exact commutator_mem_commutator hc htW
    exact (hleS' ha).2

private lemma lcs_fg_of_succ_bot (W : Subgroup G) (hW : W.FG) {k : ℕ}
    (hbot : W.lowerCentralSeries (k + 1) = ⊥) : (W.lowerCentralSeries k).FG := by
  obtain ⟨F, _, hFeq⟩ := lcs_fg_mod_next W hW k
  rw [hbot, sup_bot_eq] at hFeq
  exact ⟨F, hFeq.symm⟩

private lemma nilpotent_of_central_engel_layer (M : Type*) [Group M]
    (W Z : Subgroup M) [W.Normal] [Z.Normal] (x : M)
    (hsup : W ⊔ Subgroup.closure ({x} : Set M) = ⊤)
    (hZle : Z ≤ W) (hZW : ⁅Z, W⁆ = ⊥) (hZfg : Z.FG)
    (hx : IsEngelElement x) (hQnil : Group.IsNilpotent (M ⧸ Z)) :
    Group.IsNilpotent M := by
  classical
  have hZcomm : IsMulCommutative Z := by
    refine ⟨⟨fun a b => ?_⟩⟩
    apply Subtype.ext
    have h1 : ⁅(a : M), (b : M)⁆ ∈ (⊥ : Subgroup M) := by
      rw [← hZW]
      exact commutator_mem_commutator a.property (hZle b.property)
    exact commutatorElement_eq_one_iff_mul_comm.mp (mem_bot.mp h1)
  let T : Module.End ℤ (Additive Z) :=
    ((MulAut.conjNormal (H := Z) x).toMonoidHom.toAdditive).toIntLinearMap
  let Tinv : Module.End ℤ (Additive Z) :=
    ((MulAut.conjNormal (H := Z) x⁻¹).toMonoidHom.toAdditive).toIntLinearMap
  let D : Module.End ℤ (Additive Z) := 1 - T
  have hT_apply : ∀ u : Additive Z, (((T u).toMul : Z) : M) = x * (u.toMul : M) * x⁻¹ := fun _ => rfl
  have hTinv_apply : ∀ u : Additive Z, (((Tinv u).toMul : Z) : M) = x⁻¹ * (u.toMul : M) * x :=
    fun u => by change x⁻¹ * (u.toMul : M) * x⁻¹⁻¹ = _; simp [inv_inv]
  have hTTinv : Commute Tinv T := by
    apply LinearMap.ext; intro u; apply Additive.toMul.injective; apply Subtype.ext
    rw [Module.End.mul_apply, Module.End.mul_apply, hTinv_apply, hT_apply, hT_apply, hTinv_apply]
    group
  have hTD : Commute T D := (Commute.one_right T).sub_right (Commute.refl T)
  have hTinvD : Commute Tinv D := (Commute.one_right Tinv).sub_right hTTinv
  have hD_apply : ∀ u : Additive Z, (((D u).toMul : Z) : M) = ⁅(u.toMul : M), x⁆ := by
    intro u
    change (u.toMul : M) / (x * (u.toMul : M) * x⁻¹) = ⁅(u.toMul : M), x⁆
    simp [commutatorElement_def, div_eq_mul_inv, mul_assoc]
  have hD_iter : ∀ (z : Additive Z) (n : ℕ),
      ((((D ^ n) z).toMul : Z) : M) = engelCommutator (z.toMul : M) x n := by
    intro z n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, hD_apply, ih]
      rfl
  obtain ⟨F, hF⟩ := hZfg
  have hkill_gen : ∀ z (hz : z ∈ F),
      ∃ m, (D ^ m) (Additive.ofMul (⟨z, by rw [← hF]; exact Subgroup.subset_closure hz⟩ : Z)) = 0 := by
    intro z hz
    obtain ⟨m, hm⟩ := hx z
    refine ⟨m, ?_⟩
    apply Additive.toMul.injective
    apply Subtype.ext
    simpa [hD_iter] using hm
  let m : ℕ := F.sup (fun z => if hz : z ∈ F then Classical.choose (hkill_gen z hz) else 0)
  have hDm_zero : D ^ m = 0 := by
    apply LinearMap.ext
    intro a
    let K : Subgroup M :=
      { carrier := {g | ∃ hg : g ∈ Z, (D ^ m) (Additive.ofMul ⟨g, hg⟩) = 0}
        mul_mem' := by
          rintro g₁ g₂ ⟨hg₁, h1⟩ ⟨hg₂, h2⟩
          refine ⟨mul_mem hg₁ hg₂, ?_⟩
          have : Additive.ofMul (⟨g₁ * g₂, mul_mem hg₁ hg₂⟩ : Z) =
              Additive.ofMul ⟨g₁, hg₁⟩ + Additive.ofMul ⟨g₂, hg₂⟩ := rfl
          rw [this, map_add, h1, h2, add_zero]
        one_mem' := ⟨one_mem Z, map_zero _⟩
        inv_mem' := by
          rintro g ⟨hg, h1⟩
          refine ⟨inv_mem hg, ?_⟩
          have : Additive.ofMul (⟨g⁻¹, inv_mem hg⟩ : Z) = -Additive.ofMul ⟨g, hg⟩ := rfl
          rw [this, map_neg, h1, neg_zero] }
    have hZK : Z ≤ K := by
      rw [← hF, Subgroup.closure_le]
      intro z hz
      have hzF : z ∈ F := Finset.mem_coe.mp hz
      refine ⟨by rw [← hF]; exact Subgroup.subset_closure hz, ?_⟩
      have hle : Classical.choose (hkill_gen z hzF) ≤ m := by
        have hsup_le := Finset.le_sup
          (f := fun z => if hz' : z ∈ F then Classical.choose (hkill_gen z hz') else 0) hzF
        rwa [dif_pos hzF] at hsup_le
      exact Module.End.pow_map_zero_of_le hle (Classical.choose_spec (hkill_gen z hzF))
    exact (hZK a.toMul.property).2
  let C : ℕ → Subgroup M := fun k =>
    { carrier := {g | ∃ hg : g ∈ Z, ∃ a : Additive Z, (D ^ k) a = Additive.ofMul ⟨g, hg⟩}
      mul_mem' := by
        rintro g₁ g₂ ⟨hg₁, a₁, ha₁⟩ ⟨hg₂, a₂, ha₂⟩
        refine ⟨mul_mem hg₁ hg₂, a₁ + a₂, ?_⟩
        rw [map_add, ha₁, ha₂]
        rfl
      one_mem' := ⟨one_mem Z, 0, map_zero _⟩
      inv_mem' := by
        rintro g ⟨hg, a, ha⟩
        refine ⟨inv_mem hg, -a, ?_⟩
        rw [map_neg, ha]
        rfl }
  have hC_norm : ∀ k, (C k).Normal := by
    intro k
    rw [← normalizer_eq_top_iff]
    apply top_unique
    rw [← hsup, sup_le_iff]
    constructor
    · intro w hw
      rw [mem_normalizer_iff]
      have hw_cent : ∀ z ∈ Z, w * z * w⁻¹ = z := by
        intro z hz
        have h1 : ⁅z, w⁆ ∈ (⊥ : Subgroup M) := by rw [← hZW]; exact commutator_mem_commutator hz hw
        have h2 := commutatorElement_eq_one_iff_mul_comm.mp (mem_bot.mp h1)
        rw [← h2]; group
      intro g
      constructor
      · rintro ⟨hgZ, a, ha⟩
        rw [hw_cent g hgZ]
        exact ⟨hgZ, a, ha⟩
      · intro h
        have hgZ : g ∈ Z := by
          have := (inferInstance : Z.Normal).conj_mem' (w * g * w⁻¹) h.1 w
          simpa [mul_assoc] using this
        rwa [hw_cent g hgZ] at h
    · rw [Subgroup.closure_le, Set.singleton_subset_iff]
      change x ∈ Subgroup.normalizer (C k : Set M)
      rw [mem_normalizer_iff]
      intro g
      constructor
      · rintro ⟨hgZ, a, ha⟩
        refine ⟨(inferInstance : Z.Normal).conj_mem g hgZ x, T a, ?_⟩
        have hcomm : (D ^ k) (T a) = T ((D ^ k) a) := by
          change ((D ^ k) * T) a = (T * (D ^ k)) a
          rw [(hTD.pow_right k).eq]
        rw [hcomm, ha]
        rfl
      · rintro ⟨hxgZ, a, ha⟩
        have hgZ : g ∈ Z := by
          have := (inferInstance : Z.Normal).conj_mem' (x * g * x⁻¹) hxgZ x
          simpa [mul_assoc] using this
        refine ⟨hgZ, Tinv a, ?_⟩
        have hcomm : (D ^ k) (Tinv a) = Tinv ((D ^ k) a) := by
          change ((D ^ k) * Tinv) a = (Tinv * (D ^ k)) a
          rw [(hTinvD.pow_right k).eq]
        rw [hcomm, ha]
        apply Additive.toMul.injective; apply Subtype.ext
        rw [hTinv_apply]
        change x⁻¹ * (x * g * x⁻¹) * x = g
        group
  have hC_step : ∀ k, ⁅C k, (⊤ : Subgroup M)⁆ ≤ C (k + 1) := by
    intro k
    rw [commutator_le]
    intro u hu g _
    let S : Subgroup M :=
      { carrier := {y | ∀ v ∈ C k, ⁅v, y⁆ ∈ C (k + 1)}
        mul_mem' := by
          intro y₁ y₂ hy₁ hy₂ v hv
          have hid : ⁅v, y₁ * y₂⁆ = ⁅v, y₁⁆ * (y₁ * ⁅v, y₂⁆ * y₁⁻¹) := by
            simp [commutatorElement_def]; group
          rw [hid]
          exact mul_mem (hy₁ v hv) ((hC_norm (k + 1)).conj_mem _ (hy₂ v hv) y₁)
        one_mem' := fun v _ => by simp [one_mem]
        inv_mem' := by
          intro y hy v hv
          have hid : ⁅v, y⁻¹⁆ = y⁻¹ * ⁅v, y⁆⁻¹ * y := by
            simp [commutatorElement_def]; group
          rw [hid]
          simpa using (hC_norm (k + 1)).conj_mem _ (inv_mem (hy v hv)) y⁻¹ }
    have htopS : (⊤ : Subgroup M) ≤ S := by
      rw [← hsup, sup_le_iff]
      constructor
      · intro w hw v ⟨hvZ, _, _⟩
        have h1 : ⁅v, w⁆ ∈ (⊥ : Subgroup M) := by rw [← hZW]; exact commutator_mem_commutator hvZ hw
        rw [mem_bot.mp h1]
        exact one_mem _
      · rw [Subgroup.closure_le, Set.singleton_subset_iff]
        rintro v ⟨hvZ, a, ha⟩
        have hcommZ : ⁅v, x⁆ ∈ Z := commutator_le_left Z ⊤ (commutator_mem_commutator hvZ (mem_top x))
        refine ⟨hcommZ, a, ?_⟩
        apply Additive.toMul.injective
        apply Subtype.ext
        rw [pow_succ', Module.End.mul_apply, hD_apply, ha]
        rfl
    exact htopS (mem_top g) u hu
  obtain ⟨d, hd⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries (⊤ : Subgroup (M ⧸ Z))).mp
    (Group.isNilpotent_top.mpr hQnil)
  have hbase : (⊤ : Subgroup M).lowerCentralSeries d ≤ C 0 := by
    intro g hg
    have hq : QuotientGroup.mk' Z g ∈ (⊤ : Subgroup (M ⧸ Z)).lowerCentralSeries d := by
      rw [← map_top_of_surjective (QuotientGroup.mk' Z) (QuotientGroup.mk'_surjective Z),
        ← Subgroup.map_lowerCentralSeries]
      exact ⟨g, hg, rfl⟩
    rw [hd, mem_bot] at hq
    have hgZ : g ∈ Z := (QuotientGroup.eq_one_iff g).mp hq
    exact ⟨hgZ, Additive.ofMul ⟨g, hgZ⟩, rfl⟩
  have hind : ∀ k, (⊤ : Subgroup M).lowerCentralSeries (d + k) ≤ C k := by
    intro k
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      rw [← Nat.add_assoc, Subgroup.lowerCentralSeries_succ]
      exact (commutator_mono ih le_rfl).trans (hC_step k)
  have hCm_bot : C m = ⊥ := by
    apply le_antisymm _ bot_le
    rintro g ⟨hgZ, a, ha⟩
    rw [hDm_zero, LinearMap.zero_apply] at ha
    have : (⟨g, hgZ⟩ : Z) = 1 := Additive.ofMul.injective ha.symm
    exact mem_bot.mpr (congrArg Subtype.val this)
  have hbot : (⊤ : Subgroup M).lowerCentralSeries (d + m) = ⊥ :=
    le_antisymm ((hind m).trans (le_of_eq hCm_bot)) bot_le
  exact Group.isNilpotent_top.mp
    ((Subgroup.isNilpotent_iff_lowerCentralSeries (⊤ : Subgroup M)).mpr ⟨d + m, hbot⟩)

private lemma nilpotent_of_normal_fg_nilpotent_by_cyclic_engel :
    ∀ (n : ℕ) (M : Type*) [Group M] (W : Subgroup M) [W.Normal] (x : M),
      W ⊔ Subgroup.closure ({x} : Set M) = ⊤ → W.FG → W.lowerCentralSeries n = ⊥ →
      IsEngelElement x → Group.IsNilpotent M := by
  intro n
  induction n with
  | zero =>
    intro M _ W _ x hsup _ hbot _
    rw [Subgroup.lowerCentralSeries_zero] at hbot
    rw [hbot, bot_sup_eq] at hsup
    have hcomm : ∀ a b : M, a * b = b * a := fun a b => by
      have ha : a ∈ Subgroup.closure ({x} : Set M) := by rw [hsup]; exact mem_top a
      have hb : b ∈ Subgroup.closure ({x} : Set M) := by rw [hsup]; exact mem_top b
      obtain ⟨i, rfl⟩ := mem_closure_singleton.mp ha
      obtain ⟨j, rfl⟩ := mem_closure_singleton.mp hb
      rw [← zpow_add, ← zpow_add, add_comm]
    have hbot1 : (⊤ : Subgroup M).lowerCentralSeries 1 = ⊥ := by
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero, eq_bot_iff, commutator_le]
      intro a _ b _
      exact mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr (hcomm a b))
    exact Group.isNilpotent_top.mp
      ((Subgroup.isNilpotent_iff_lowerCentralSeries (⊤ : Subgroup M)).mpr ⟨1, hbot1⟩)
  | succ n ih =>
    intro M _ W _ x hsup hWfg hbot hx
    classical
    let Z : Subgroup M := W.lowerCentralSeries n
    have : Z.Normal := lcs_normal W n
    have hZle : Z ≤ W := Subgroup.lowerCentralSeries_le_self W n
    have hZW : ⁅Z, W⁆ = ⊥ := by rw [← Subgroup.lowerCentralSeries_succ]; exact hbot
    have hZfg : Z.FG := lcs_fg_of_succ_bot W hWfg hbot
    let q := QuotientGroup.mk' Z
    have hsurj := QuotientGroup.mk'_surjective Z
    have : (W.map q).Normal := Subgroup.Normal.map inferInstance q hsurj
    have hQsup : W.map q ⊔ Subgroup.closure ({q x} : Set (M ⧸ Z)) = ⊤ := by
      have e := congrArg (fun S : Subgroup M => S.map q) hsup
      rw [Subgroup.map_sup, MonoidHom.map_closure, Set.image_singleton,
        map_top_of_surjective q hsurj] at e
      exact e
    have hQfg : (W.map q).FG := by
      obtain ⟨F, rfl⟩ := hWfg
      exact ⟨F.image q, by rw [Finset.coe_image, MonoidHom.map_closure]⟩
    have hQlcs : (W.map q).lowerCentralSeries n = ⊥ := by
      rw [← Subgroup.map_lowerCentralSeries]
      apply le_antisymm _ bot_le
      rintro _ ⟨z, hz, rfl⟩
      exact mem_bot.mpr ((QuotientGroup.eq_one_iff z).mpr hz)
    have hqx : IsEngelElement (q x) := by
      intro y
      obtain ⟨u, rfl⟩ := hsurj y
      obtain ⟨k, hk⟩ := hx u
      exact ⟨k, (engel_map q u x k).symm.trans (by rw [hk, map_one])⟩
    have hQnil : Group.IsNilpotent (M ⧸ Z) := ih (M ⧸ Z) (W.map q) (q x) hQsup hQfg hQlcs hqx
    exact nilpotent_of_central_engel_layer M W Z x hsup hZle hZW hZfg hx hQnil

private lemma locallyNilpotent_of_normal_by_cyclic_engel (N : Subgroup G) [N.Normal] (x : G)
    (hsup : N ⊔ Subgroup.closure ({x} : Set G) = ⊤) (eG : IsEngelGroup G)
    (hNloc : ∀ J : Subgroup G, J ≤ N → J.FG → Group.IsNilpotent J) :
    ∀ L : Subgroup G, L.FG → Group.IsNilpotent L := by
  classical
  intro L hLfg
  obtain ⟨F, rfl⟩ := hLfg
  have decomp : ∀ g : G, ∃ n ∈ N, ∃ z ∈ Subgroup.closure ({x} : Set G), n * z = g := by
    intro g
    exact mem_sup_of_normal_left.mp
      (show g ∈ N ⊔ Subgroup.closure ({x} : Set G) by rw [hsup]; exact mem_top g)
  let npart : G → G := fun g => Classical.choose (decomp g)
  have hnpart_mem : ∀ g, npart g ∈ N := fun g => (Classical.choose_spec (decomp g)).1
  have hnpart_eq : ∀ g, ∃ z ∈ Subgroup.closure ({x} : Set G), npart g * z = g :=
    fun g => (Classical.choose_spec (decomp g)).2
  let S : Finset G := F.image npart
  have hSN : ∀ s ∈ S, s ∈ N := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨g, _, rfl⟩
    exact hnpart_mem g
  obtain ⟨T, hST, hTN, hTinv⟩ := engel_closure_invariant S x (fun s _ => eG x s)
  let W : Subgroup G := Subgroup.closure (T : Set G)
  have hWN : W ≤ N := (Subgroup.closure_le _).mpr (fun t ht => hTN t ht N inferInstance hSN)
  let M : Subgroup G := W ⊔ Subgroup.closure ({x} : Set G)
  have hLM : Subgroup.closure (F : Set G) ≤ M := by
    rw [Subgroup.closure_le]
    intro g hg
    obtain ⟨z, hz, hgz⟩ := hnpart_eq g
    rw [← hgz]
    have hng : npart g ∈ W := Subgroup.subset_closure (hST _ (Finset.mem_image_of_mem npart hg))
    exact mul_mem (mem_sup_left hng) (mem_sup_right hz)
  have hMleNorm : M ≤ Subgroup.normalizer (W : Set G) := by
    refine sup_le le_normalizer ?_
    rw [Subgroup.closure_le, Set.singleton_subset_iff]
    change x ∈ Subgroup.normalizer (W : Set G)
    rw [mem_normalizer_iff]
    intro w
    constructor
    · intro hw; exact (hTinv w hw).1
    · intro hw; simpa [mul_assoc] using (hTinv (x * w * x⁻¹) hw).2
  have hdecompM : ∀ g ∈ M, ∃ w ∈ W, ∃ z ∈ Subgroup.closure ({x} : Set G), w * z = g := by
    intro g hgM
    let K : Subgroup G :=
      { carrier := {g | ∃ w ∈ W, ∃ z ∈ Subgroup.closure ({x} : Set G), w * z = g}
        mul_mem' := by
          rintro g₁ g₂ ⟨w₁, hw₁, z₁, hz₁, rfl⟩ ⟨w₂, hw₂, z₂, hz₂, rfl⟩
          have hconj : z₁ * w₂ * z₁⁻¹ ∈ W := (mem_normalizer_iff.mp (hMleNorm (mem_sup_right hz₁)) w₂).mp hw₂
          refine ⟨w₁ * (z₁ * w₂ * z₁⁻¹), mul_mem hw₁ hconj, z₁ * z₂, mul_mem hz₁ hz₂, ?_⟩
          group
        one_mem' := ⟨1, one_mem W, 1, one_mem _, mul_one 1⟩
        inv_mem' := by
          rintro g ⟨w, hw, z, hz, rfl⟩
          have hconj : z⁻¹ * w⁻¹ * z ∈ W := by
            have h1 := (mem_normalizer_iff.mp (hMleNorm (mem_sup_right (inv_mem hz))) w⁻¹).mp (inv_mem hw)
            simpa [inv_inv] using h1
          refine ⟨z⁻¹ * w⁻¹ * z, hconj, z⁻¹, inv_mem hz, ?_⟩
          group }
    have hMK : M ≤ K := sup_le
      (fun w hw => ⟨w, hw, 1, one_mem _, mul_one w⟩)
      (fun z hz => ⟨1, one_mem W, z, hz, one_mul z⟩)
    exact hMK hgM
  let W' : Subgroup M := W.comap M.subtype
  let xM : M := ⟨x, mem_sup_right (Subgroup.subset_closure rfl)⟩
  have hMsup : W' ⊔ Subgroup.closure ({xM} : Set M) = ⊤ := by
    apply top_unique
    rintro ⟨g, hgM⟩ _
    obtain ⟨w, hw, z, hz, hgwz⟩ := hdecompM g hgM
    obtain ⟨e, rfl⟩ := mem_closure_singleton.mp hz
    have h1 : (⟨w, mem_sup_left hw⟩ : M) ∈ W' := hw
    have h2 : xM ^ e ∈ Subgroup.closure ({xM} : Set M) := Subgroup.mem_closure_singleton.mpr ⟨e, rfl⟩
    have hmul : (⟨g, hgM⟩ : M) = ⟨w, mem_sup_left hw⟩ * xM ^ e := by
      apply Subtype.ext
      rw [Subgroup.coe_mul, Subgroup.coe_zpow]
      exact hgwz.symm
    rw [hmul]
    exact mul_mem (mem_sup_left h1) (mem_sup_right h2)
  have hW'norm : W'.Normal := by
    refine ⟨fun a ha u => ?_⟩
    exact (mem_normalizer_iff.mp (hMleNorm u.property) a.1).mp ha
  have hW'fg : W'.FG := by
    let T' : Finset M := T.attach.image (fun t => ⟨t.1, mem_sup_left (Subgroup.subset_closure t.2)⟩)
    refine ⟨T', le_antisymm ((Subgroup.closure_le _).mpr ?_) ?_⟩
    · intro a ha
      rcases Finset.mem_image.mp ha with ⟨⟨t, ht⟩, _, rfl⟩
      exact Subgroup.subset_closure ht
    · rintro ⟨w, hwM⟩ hw
      have hw' : w ∈ W := hw
      have himg : (Subgroup.closure (T' : Set M)).map M.subtype = W := by
        rw [MonoidHom.map_closure]
        congr 1
        ext g
        constructor
        · rintro ⟨a, ha, rfl⟩
          rcases Finset.mem_image.mp ha with ⟨⟨t, ht⟩, _, rfl⟩
          exact ht
        · intro hg
          refine ⟨⟨g, mem_sup_left (Subgroup.subset_closure hg)⟩, ?_, rfl⟩
          exact Finset.mem_image.mpr ⟨⟨g, hg⟩, Finset.mem_attach _ _, rfl⟩
      rw [← himg] at hw'
      rcases hw' with ⟨u, hu, hug⟩
      have hu_eq : u = ⟨w, hwM⟩ := Subtype.ext hug
      exact hu_eq ▸ hu
  have hWnil : Group.IsNilpotent W := hNloc W hWN ⟨T, rfl⟩
  have hW'nil : Group.IsNilpotent W' := by
    let e : W' ≃* W :=
      { toFun := fun a => ⟨a.1.1, a.2⟩
        invFun := fun b => ⟨⟨b.1, mem_sup_left b.2⟩, b.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    exact Group.nilpotent_of_mulEquiv e.symm
  obtain ⟨c, hc⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries W').mp hW'nil
  have hMnil : Group.IsNilpotent M :=
    nilpotent_of_normal_fg_nilpotent_by_cyclic_engel c M W' xM hMsup hW'fg hc
      (engel_subgroup M eG xM)
  let L' : Subgroup M := (Subgroup.closure (F : Set G)).comap M.subtype
  let eL : Subgroup.closure (F : Set G) ≃* L' :=
    { toFun := fun a => ⟨⟨a.1, hLM a.2⟩, a.2⟩
      invFun := fun b => ⟨b.1.1, b.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  have : Group.IsNilpotent M := hMnil
  have : Group.IsNilpotent L' := inferInstance
  exact Group.nilpotent_of_mulEquiv eL.symm

private lemma locallyNilpotent_of_quotient_fg_nilpotent :
    ∀ (n : ℕ) (L : Type*) [Group L] (N : Subgroup L) [N.Normal],
      IsEngelGroup L →
      (∀ J : Subgroup L, J ≤ N → J.FG → Group.IsNilpotent J) →
      Group.FG (L ⧸ N) →
      (⊤ : Subgroup (L ⧸ N)).lowerCentralSeries n = ⊥ →
      ∀ J : Subgroup L, J.FG → Group.IsNilpotent J := by
  intro n
  induction n with
  | zero =>
    intro L _ N _ _ hNloc _ hbot J hJfg
    rw [Subgroup.lowerCentralSeries_zero] at hbot
    have hNtop : N = ⊤ := by
      apply eq_top_iff.mpr
      intro g _
      have : QuotientGroup.mk' N g ∈ (⊥ : Subgroup (L ⧸ N)) := by rw [← hbot]; exact mem_top _
      exact (QuotientGroup.eq_one_iff g).mp (mem_bot.mp this)
    exact hNloc J (by rw [hNtop]; exact le_top) hJfg
  | succ n ih =>
    intro L _ N _ eL hNloc hQfg hbot
    classical
    let Q := L ⧸ N
    let q := QuotientGroup.mk' N
    have hsurj := QuotientGroup.mk'_surjective N
    let Z : Subgroup Q := (⊤ : Subgroup Q).lowerCentralSeries n
    have hZfg : Z.FG := lcs_fg_of_succ_bot (⊤ : Subgroup Q) (fg_top_of_group_fg hQfg) hbot
    have hZcent : Z ≤ Subgroup.center Q := by
      intro z hz
      rw [Subgroup.mem_center_iff]
      intro y
      have h1 : ⁅z, y⁆ ∈ (⊥ : Subgroup Q) := by
        rw [← hbot, Subgroup.lowerCentralSeries_succ]
        exact commutator_mem_commutator hz (mem_top y)
      exact (commutatorElement_eq_one_iff_mul_comm.mp (mem_bot.mp h1)).symm
    obtain ⟨F, hFZ⟩ := hZfg
    have hFcent : ∀ a ∈ F, a ∈ Subgroup.center Q :=
      fun a ha => hZcent (by rw [← hFZ]; exact Subgroup.subset_closure ha)
    have hstep_finset : ∀ (S : Finset Q), (∀ a ∈ S, a ∈ Subgroup.center Q) →
        ∀ J : Subgroup L, J ≤ (Subgroup.closure (S : Set Q)).comap q → J.FG → Group.IsNilpotent J := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _ J hJle hJfg
        have hJN : J ≤ N := by
          intro g hg
          have h1 : q g ∈ Subgroup.closure ((∅ : Finset Q) : Set Q) := hJle hg
          rw [Finset.coe_empty, Subgroup.closure_empty, mem_bot] at h1
          exact (QuotientGroup.eq_one_iff g).mp h1
        exact hNloc J hJN hJfg
      | @insert a S _ ihS =>
        intro hScent
        have hScent' : ∀ b ∈ S, b ∈ Subgroup.center Q :=
          fun b hb => hScent b (Finset.mem_insert_of_mem hb)
        let P : Subgroup Q := Subgroup.closure (S : Set Q)
        let P' : Subgroup Q := Subgroup.closure ((insert a S : Finset Q) : Set Q)
        have hPnorm : P.Normal := by
          refine ⟨fun u hu g => ?_⟩
          have huC : u ∈ Subgroup.center Q := ((Subgroup.closure_le _).mpr hScent') hu
          rw [Subgroup.mem_center_iff.mp huC g]
          simpa using hu
        let M : Subgroup L := P.comap q
        let M' : Subgroup L := P'.comap q
        have hMM' : M ≤ M' := comap_mono (Subgroup.closure_mono (by simp))
        obtain ⟨x, rfl⟩ := hsurj a
        have hxM' : x ∈ M' := by
          change q x ∈ Subgroup.closure ((insert (q x) S : Finset Q) : Set Q)
          exact Subgroup.subset_closure (by simp)
        let N' : Subgroup M' := M.comap M'.subtype
        have : M.Normal := hPnorm.comap q
        have : N'.Normal := inferInstance
        have hM'sup : N' ⊔ Subgroup.closure ({(⟨x, hxM'⟩ : M')} : Set M') = ⊤ := by
          apply top_unique
          rintro ⟨g, hgM'⟩ _
          have hqg : q g ∈ P ⊔ Subgroup.closure ({q x} : Set Q) := by
            have hP'eq : P' = P ⊔ Subgroup.closure ({q x} : Set Q) := by
              change Subgroup.closure ((insert (q x) S : Finset Q) : Set Q) =
                Subgroup.closure (S : Set Q) ⊔ Subgroup.closure ({q x} : Set Q)
              rw [Finset.coe_insert, Set.insert_eq, Subgroup.closure_union, sup_comm]
            rw [← hP'eq]
            exact hgM'
          obtain ⟨u, huP, v, hvx, hquv⟩ := mem_sup_of_normal_left.mp hqg
          obtain ⟨e, rfl⟩ := mem_closure_singleton.mp hvx
          have hmemM : g * x ^ (-e) ∈ M := by
            change q (g * x ^ (-e)) ∈ P
            rw [map_mul, map_zpow, ← hquv, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
            exact huP
          have h1 : (⟨g * x ^ (-e), hMM' hmemM⟩ : M') ∈ N' := hmemM
          have h2 : (⟨x, hxM'⟩ : M') ^ e ∈ Subgroup.closure ({(⟨x, hxM'⟩ : M')} : Set M') :=
            Subgroup.mem_closure_singleton.mpr ⟨e, rfl⟩
          have hmul : (⟨g, hgM'⟩ : M') = ⟨g * x ^ (-e), hMM' hmemM⟩ * (⟨x, hxM'⟩ : M') ^ e := by
            apply Subtype.ext
            rw [Subgroup.coe_mul, Subgroup.coe_zpow]
            change g = g * x ^ (-e) * x ^ e
            rw [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
          rw [hmul]
          exact mul_mem (mem_sup_left h1) (mem_sup_right h2)
        have hN'loc : ∀ J : Subgroup M', J ≤ N' → J.FG → Group.IsNilpotent J := by
          intro J hJN' hJfg
          let J0 : Subgroup L := J.map M'.subtype
          have hJ0le : J0 ≤ M := by
            rintro _ ⟨u, huJ, rfl⟩
            exact hJN' huJ
          have hJ0fg : J0.FG := by
            obtain ⟨U, rfl⟩ := hJfg
            exact ⟨U.image M'.subtype, by rw [Finset.coe_image, ← MonoidHom.map_closure]⟩
          have hJ0nil : Group.IsNilpotent J0 := ihS hScent' J0 hJ0le hJ0fg
          let eJ : J ≃* J0 :=
            { toFun := fun u => ⟨u.1.1, ⟨u.1, u.2, rfl⟩⟩
              invFun := fun v =>
                ⟨⟨v.1, by rcases v.2 with ⟨u, _, huv⟩; exact huv ▸ u.2⟩, by
                  rcases v.2 with ⟨u, hu, huv⟩
                  have hsub : (⟨v.1, by rcases v.2 with ⟨u', _, huv'⟩; exact huv' ▸ u'.2⟩ : M') = u :=
                    Subtype.ext huv.symm
                  exact hsub ▸ hu⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_mul' := fun _ _ => rfl }
          exact Group.nilpotent_of_mulEquiv eJ.symm
        have hM'loc := locallyNilpotent_of_normal_by_cyclic_engel N' ⟨x, hxM'⟩ hM'sup
          (engel_subgroup M' eL) hN'loc
        intro J hJM' hJfg
        let J' : Subgroup M' := J.comap M'.subtype
        have hJ'fg : J'.FG := by
          obtain ⟨U, hU⟩ := hJfg
          let U' : Finset M' :=
            U.attach.image (fun u => ⟨u.1, hJM' (by rw [← hU]; exact Subgroup.subset_closure u.2)⟩)
          refine ⟨U', le_antisymm ((Subgroup.closure_le _).mpr ?_) ?_⟩
          · intro b hb
            rcases Finset.mem_image.mp hb with ⟨⟨u, hu⟩, _, rfl⟩
            change u ∈ J
            rw [← hU]; exact Subgroup.subset_closure hu
          · rintro ⟨g, hgM'⟩ hgJ
            have himg : (Subgroup.closure (U' : Set M')).map M'.subtype = J := by
              rw [MonoidHom.map_closure, ← hU]
              congr 1
              ext y
              constructor
              · rintro ⟨a, ha, rfl⟩
                rcases Finset.mem_image.mp ha with ⟨⟨z, hz⟩, _, rfl⟩
                exact hz
              · intro hy
                refine ⟨⟨y, hJM' (by rw [← hU]; exact Subgroup.subset_closure hy)⟩, ?_, rfl⟩
                exact Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩
            have hgJ' : g ∈ J := hgJ
            rw [← himg] at hgJ'
            rcases hgJ' with ⟨u, hu, hug⟩
            have hu_eq : u = ⟨g, hgM'⟩ := Subtype.ext hug
            exact hu_eq ▸ hu
        have hJ'nil : Group.IsNilpotent J' := hM'loc J' hJ'fg
        let eJ : J ≃* J' :=
          { toFun := fun b => ⟨⟨b.1, hJM' b.2⟩, b.2⟩
            invFun := fun b => ⟨b.1.1, b.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_mul' := fun _ _ => rfl }
        exact Group.nilpotent_of_mulEquiv eJ.symm
    let M : Subgroup L := Z.comap q
    have : Z.Normal := lcs_normal (⊤ : Subgroup Q) n
    have : M.Normal := inferInstance
    have hMloc : ∀ J : Subgroup L, J ≤ M → J.FG → Group.IsNilpotent J := by
      intro J hJM hJfg
      have hJle : J ≤ (Subgroup.closure (F : Set Q)).comap q := by rwa [hFZ]
      exact hstep_finset F hFcent J hJle hJfg
    let f : L ⧸ M →* Q ⧸ Z :=
      QuotientGroup.lift M ((QuotientGroup.mk' Z).comp q) (fun g hg => by
        change QuotientGroup.mk' Z (q g) = 1
        exact (QuotientGroup.eq_one_iff (q g)).mpr hg)
    have hf_bij : Function.Bijective f := by
      constructor
      · intro a b hab
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M a
        obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective M b
        have h1 : QuotientGroup.mk' Z (q x) = QuotientGroup.mk' Z (q y) := hab
        have h2 : QuotientGroup.mk' Z (q (x⁻¹ * y)) = 1 := by
          rw [map_mul, map_inv, map_mul, map_inv, h1, inv_mul_cancel]
        have h3 : x⁻¹ * y ∈ M := (QuotientGroup.eq_one_iff (q (x⁻¹ * y))).mp h2
        exact QuotientGroup.eq.mpr h3
      · intro c
        obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective Z c
        obtain ⟨x, rfl⟩ := hsurj u
        exact ⟨QuotientGroup.mk' M x, rfl⟩
    let eQ : (L ⧸ M) ≃* (Q ⧸ Z) := MulEquiv.ofBijective f hf_bij
    have hQZfg : Group.FG (Q ⧸ Z) := by
      have : Group.FG Q := hQfg
      exact Group.fg_of_surjective (QuotientGroup.mk'_surjective Z)
    have hLMfg : Group.FG (L ⧸ M) := Group.fg_of_surjective (f := eQ.symm.toMonoidHom) eQ.symm.surjective
    have hQZlcs : (⊤ : Subgroup (Q ⧸ Z)).lowerCentralSeries n = ⊥ := by
      rw [← map_top_of_surjective (QuotientGroup.mk' Z) (QuotientGroup.mk'_surjective Z),
        ← Subgroup.map_lowerCentralSeries]
      apply le_antisymm _ bot_le
      rintro _ ⟨z, hz, rfl⟩
      exact mem_bot.mpr ((QuotientGroup.eq_one_iff z).mpr hz)
    have hLMlcs : (⊤ : Subgroup (L ⧸ M)).lowerCentralSeries n = ⊥ := by
      have h1 := congrArg (fun S : Subgroup (Q ⧸ Z) => S.map eQ.symm.toMonoidHom) hQZlcs
      rw [Subgroup.map_lowerCentralSeries, map_top_of_surjective _ eQ.symm.surjective,
        Subgroup.map_bot] at h1
      exact h1
    exact ih L M eL hMloc hLMfg hLMlcs

/-- Gruenberg's theorem (1953): every solvable Engel group is locally nilpotent. -/
theorem gruenberg_solvable_engel_locally_nilpotent :
    ∀ (d : ℕ) (G : Type*) [Group G],
      derivedSeries G d = ⊥ → IsEngelGroup G →
      ∀ J : Subgroup G, J.FG → Group.IsNilpotent J := by
  intro d
  induction d with
  | zero =>
    intro G _ hbot _ J _
    rw [derivedSeries_zero] at hbot
    have hbot1 : (⊤ : Subgroup J).lowerCentralSeries 1 = ⊥ := by
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero, eq_bot_iff, commutator_le]
      intro a _ b _
      have ha : (a : G) = 1 := mem_bot.mp (by rw [← hbot]; exact mem_top _)
      have hb : (b : G) = 1 := mem_bot.mp (by rw [← hbot]; exact mem_top _)
      exact mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr (Subtype.ext (by simp [ha, hb])))
    exact Group.isNilpotent_top.mp
      ((Subgroup.isNilpotent_iff_lowerCentralSeries (⊤ : Subgroup J)).mpr ⟨1, hbot1⟩)
  | succ d ih =>
    intro G _ hbot eG J hJfg
    classical
    let A : Subgroup G := derivedSeries G d
    have : A.Normal := derivedSeries_normal G d
    have hAcomm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
      intro a ha b hb
      have : ⁅a, b⁆ ∈ (⊥ : Subgroup G) := by
        rw [← hbot, derivedSeries_succ]
        exact commutator_mem_commutator ha hb
      exact commutatorElement_eq_one_iff_mul_comm.mp (mem_bot.mp this)
    have hQds : derivedSeries (G ⧸ A) d = ⊥ := by
      rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective A) d]
      apply le_antisymm _ bot_le
      rintro _ ⟨a, ha, rfl⟩
      exact mem_bot.mpr ((QuotientGroup.eq_one_iff a).mpr ha)
    have hQloc := ih (G ⧸ A) hQds (engel_quotient A eG)
    let q := QuotientGroup.mk' A
    have hJmap_fg : (J.map q).FG := by
      obtain ⟨F, rfl⟩ := hJfg
      exact ⟨F.image q, by rw [Finset.coe_image, MonoidHom.map_closure]⟩
    have hJmap_nil : Group.IsNilpotent (J.map q) := hQloc (J.map q) hJmap_fg
    let N : Subgroup J := A.comap J.subtype
    have : N.Normal := inferInstance
    let f : J →* J.map q := (q.comp J.subtype).codRestrict (J.map q) (fun x => ⟨x.1, x.2, rfl⟩)
    have hf_surj : Function.Surjective f := by
      rintro ⟨_, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    have hf_ker : f.ker = N := by
      ext ⟨x, hx⟩
      simp only [MonoidHom.mem_ker, f, Subgroup.coe_subtype, Subtype.ext_iff, OneMemClass.coe_one,
        Subgroup.mem_comap, N]
      exact QuotientGroup.eq_one_iff x
    let eQ : (J ⧸ N) ≃* (J.map q) :=
      (QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)
    have hJN_nil : Group.IsNilpotent (J ⧸ N) := Group.nilpotent_of_mulEquiv eQ.symm
    have hJN_fg : Group.FG (J ⧸ N) := by
      have : Group.FG J := (Group.fg_iff_subgroup_fg J).mpr hJfg
      exact Group.fg_of_surjective (QuotientGroup.mk'_surjective N)
    obtain ⟨c, hc⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries (⊤ : Subgroup (J ⧸ N))).mp
      (Group.isNilpotent_top.mpr hJN_nil)
    have hNloc : ∀ K : Subgroup J, K ≤ N → K.FG → Group.IsNilpotent K := by
      intro K hKN _
      have hbot1 : (⊤ : Subgroup K).lowerCentralSeries 1 = ⊥ := by
        rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero, eq_bot_iff, commutator_le]
        intro a _ b _
        exact mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr
          (Subtype.ext (Subtype.ext (hAcomm a.1.1 (hKN a.2) b.1.1 (hKN b.2)))))
      exact Group.isNilpotent_top.mp
        ((Subgroup.isNilpotent_iff_lowerCentralSeries (⊤ : Subgroup K)).mpr ⟨1, hbot1⟩)
    exact Group.isNilpotent_top.mp (locallyNilpotent_of_quotient_fg_nilpotent c J N
      (engel_subgroup J eG) hNloc hJN_fg hc ⊤
      (fg_top_of_group_fg ((Group.fg_iff_subgroup_fg J).mpr hJfg)))

end Gruenberg

section AbelianLayerAndNilpotentOverlap

variable {G : Type*} [Group G]

private lemma add_kills {M : Type*} [AddCommGroup M] (A B : Module.End ℤ M)
    (hc : Commute A B) (x : M) (m n : ℕ) (ha : (A ^ m) x = 0) (hb : (B ^ n) x = 0) :
    ((A + B) ^ (m + n)) x = 0 := by
  rw [hc.add_pow', LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ hij
  have hs : i + j = m + n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  have hz : ((A ^ i) * (B ^ j)) x = 0 := by
    by_cases h : n ≤ j
    · rw [Module.End.mul_apply, Module.End.pow_map_zero_of_le h hb, map_zero]
    · rw [((hc.pow_left i).pow_right j).eq, Module.End.mul_apply,
        Module.End.pow_map_zero_of_le (by omega : m ≤ i) ha, map_zero]
  simp only [LinearMap.smul_apply, hz, smul_zero]

private lemma product_unipotent {M : Type*} [AddCommGroup M] (S T : Module.End ℤ M)
    (hc : Commute S T) (x : M) (m n : ℕ)
    (hs : ((1 - S) ^ m) x = 0) (ht : ((1 - T) ^ n) x = 0) :
    ((1 - S * T) ^ (m + n)) x = 0 := by
  have hst : Commute S (1 - T) := (Commute.one_right _).sub_right hc
  have h₁ : Commute (1 - S) S := (Commute.one_left _).sub_left (Commute.refl _)
  have h₂ : Commute (1 - S) (1 - T) := (Commute.one_left _).sub_left hst
  have hkill : ((S * (1 - T)) ^ n) x = 0 := by
    rw [hst.mul_pow, Module.End.mul_apply, ht, map_zero]
  have e : 1 - S * T = (1 - S) + S * (1 - T) := by noncomm_ring
  rw [e]
  exact add_kills _ _ (h₁.mul_right h₂) _ _ _ hs hkill

private lemma kills_on_layer (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    {h k : G} (hh : IsEngelElement h) (hk : IsEngelElement k)
    (hc : ⁅h, k⁆ ∈ centralizer (A : Set G)) (x : A) :
    ∃ n, engelCommutator (x : G) (h * k) n = 1 := by
  let conjOp (y : G) : Module.End ℤ (Additive A) :=
    ((MulAut.conjNormal (H := A) y).toMonoidHom.toAdditive).toIntLinearMap
  have act_mul (u v : G) : conjOp (u * v) = conjOp u * conjOp v := by
    apply LinearMap.ext
    intro a
    change MulAut.conjNormal (H := A) (u * v) a.toMul = _
    rw [map_mul]
    rfl
  have iteration (y : G) (a : Additive A) (n : ℕ) :
      (((((1 - conjOp y) ^ n) a).toMul : A) : G) = engelCommutator (a.toMul : G) y n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      let z := ((1 - conjOp y) ^ n) a
      change (z.toMul : G) / (y * (z.toMul : G) * y⁻¹) = _
      change (z.toMul : G) = _ at ih
      rw [ih]
      simp [engelCommutator, commutatorElement_def, div_eq_mul_inv, mul_assoc]
  have act_commute : Commute (conjOp h) (conjOp k) := by
    have tr : MulAut.conjNormal (H := A) ⁅h, k⁆ = 1 := by
      apply MulEquiv.ext
      intro a
      apply Subtype.ext
      change ⁅h, k⁆ * (a : G) * ⁅h, k⁆⁻¹ = a
      rw [← mem_centralizer_iff.mp hc a a.property]
      simp only [mul_assoc, mul_inv_cancel, mul_one]
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at tr
    change conjOp h * conjOp k = conjOp k * conjOp h
    apply LinearMap.ext
    intro a
    exact congrArg (fun f : MulAut A => f a.toMul) tr
  obtain ⟨m, hm⟩ := hh x
  obtain ⟨n, hn⟩ := hk x
  have h1 : ((1 - conjOp h) ^ m) (Additive.ofMul x) = 0 := by
    apply Additive.toMul.injective; apply Subtype.ext
    simpa [iteration] using hm
  have h2 : ((1 - conjOp k) ^ n) (Additive.ofMul x) = 0 := by
    apply Additive.toMul.injective; apply Subtype.ext
    simpa [iteration] using hn
  refine ⟨m + n, ?_⟩
  have hit : (((((1 - conjOp (h * k)) ^ (m + n)) (Additive.ofMul x)).toMul : A) : G) =
      engelCommutator (x : G) (h * k) (m + n) := iteration (h * k) (Additive.ofMul x) (m + n)
  rw [← hit, act_mul, product_unipotent (conjOp h) (conjOp k) act_commute (Additive.ofMul x) m n h1 h2]
  rfl

private lemma nilpotent_overlap_kills (H K : Subgroup G) [H.Normal] [K.Normal]
    (eH : IsEngelGroup H) (eK : IsEngelGroup K)
    {h k : G} (hh : h ∈ H) (hk : k ∈ K) :
    ∀ c, (H ⊓ K).lowerCentralSeries c = ⊥ →
      ∀ z ∈ H ⊓ K, ∃ n, engelCommutator z (h * k) n = 1 := by
  intro c hc z hz
  let I := H ⊓ K
  have hI_lcs_norm : ∀ j, (I.lowerCentralSeries j).Normal := fun j => lcs_normal I j
  have hstep : ∀ j, ∀ u ∈ I.lowerCentralSeries j,
      ∃ n, engelCommutator u (h * k) n ∈ I.lowerCentralSeries (j + 1) := by
    intro j u hu
    let N := I.lowerCentralSeries (j + 1)
    have : N.Normal := hI_lcs_norm (j + 1)
    let q := QuotientGroup.mk' N
    have hsurj := QuotientGroup.mk'_surjective N
    let A : Subgroup (G ⧸ N) := (I.lowerCentralSeries j).map q
    have : A.Normal := Subgroup.Normal.map (hI_lcs_norm j) q hsurj
    have : IsMulCommutative A := by
      refine ⟨⟨fun a b => ?_⟩⟩
      apply Subtype.ext
      rcases a.property with ⟨x, hx, hxa⟩
      rcases b.property with ⟨y, hy, hyb⟩
      have hcomm : ⁅x, y⁆ ∈ N := by
        rw [show N = ⁅I.lowerCentralSeries j, I⁆ from Subgroup.lowerCentralSeries_succ I j]
        exact commutator_mem_commutator hx (Subgroup.lowerCentralSeries_le_self I j hy)
      have h1 : ⁅(a : G ⧸ N), (b : G ⧸ N)⁆ = 1 := by
        rw [← hxa, ← hyb, ← map_commutatorElement]
        exact (QuotientGroup.eq_one_iff _).mpr hcomm
      exact commutatorElement_eq_one_iff_mul_comm.mp h1
    have hc_cent : ⁅q h, q k⁆ ∈ centralizer (A : Set (G ⧸ N)) := by
      rw [mem_centralizer_iff]
      rintro _ ⟨x, hx, rfl⟩
      have hhkI : ⁅h, k⁆ ∈ I :=
        ⟨commutator_le_left H K (commutator_mem_commutator hh hk),
         commutator_le_right H K (commutator_mem_commutator hh hk)⟩
      have hcomm : ⁅x, ⁅h, k⁆⁆ ∈ N := by
        rw [show N = ⁅I.lowerCentralSeries j, I⁆ from Subgroup.lowerCentralSeries_succ I j]
        exact commutator_mem_commutator hx hhkI
      have h1 : ⁅q x, ⁅q h, q k⁆⁆ = 1 := by
        rw [← map_commutatorElement, ← map_commutatorElement]
        exact (QuotientGroup.eq_one_iff _).mpr hcomm
      exact commutatorElement_eq_one_iff_mul_comm.mp h1
    have hqh : IsEngelElement (q h) := by
      intro y
      obtain ⟨w, rfl⟩ := hsurj y
      obtain ⟨m, hm⟩ := ambient_engel H eH hh w
      exact ⟨m, (engel_map q w h m).symm.trans (by rw [hm, map_one])⟩
    have hqk : IsEngelElement (q k) := by
      intro y
      obtain ⟨w, rfl⟩ := hsurj y
      obtain ⟨m, hm⟩ := ambient_engel K eK hk w
      exact ⟨m, (engel_map q w k m).symm.trans (by rw [hm, map_one])⟩
    obtain ⟨n, hn⟩ := kills_on_layer A hqh hqk hc_cent ⟨q u, ⟨u, hu, rfl⟩⟩
    refine ⟨n, ?_⟩
    apply (QuotientGroup.eq_one_iff _).mp
    change q (engelCommutator u (h * k) n) = 1
    simpa only [engel_map, map_mul] using hn
  have hdesc : ∀ j, ∃ n, engelCommutator z (h * k) n ∈ I.lowerCentralSeries j := by
    intro j
    induction j with
    | zero => exact ⟨0, hz⟩
    | succ j ih =>
      obtain ⟨n₁, hn₁⟩ := ih
      obtain ⟨n₂, hn₂⟩ := hstep j _ hn₁
      exact ⟨n₁ + n₂, by rw [engel_add]; exact hn₂⟩
  obtain ⟨n, hn⟩ := hdesc c
  rw [hc, mem_bot] at hn
  exact ⟨n, hn⟩

end AbelianLayerAndNilpotentOverlap

section LocalizationAndMaximalQuotient

variable {G : Type*} [Group G]

private lemma three_fg (H K : Subgroup G) [H.Normal] [K.Normal]
    (eH : IsEngelGroup H) (eK : IsEngelGroup K)
    {h k z : G} (hh : h ∈ H) (hk : k ∈ K) (hz : z ∈ H ⊓ K)
    (hgen : Subgroup.closure ({h, k, z} : Set G) = ⊤) :
    H.FG ∧ K.FG ∧ (H ⊓ K : Subgroup G).FG := by
  classical
  have hGfg : Group.FG G := Group.fg_iff'.mpr ⟨({h, k, z} : Finset G).card, {h, k, z}, rfl, by
    simpa using hgen⟩
  have hHsup : H ⊔ Subgroup.closure ({k} : Set G) = ⊤ := by
    apply top_unique
    rw [← hgen, Subgroup.closure_le]
    intro t ht
    rcases (show t = h ∨ t = k ∨ t = z from ht) with rfl | rfl | rfl
    · exact mem_sup_left hh
    · exact mem_sup_right (Subgroup.subset_closure rfl)
    · exact mem_sup_left hz.1
  have hKsup : K ⊔ Subgroup.closure ({h} : Set G) = ⊤ := by
    apply top_unique
    rw [← hgen, Subgroup.closure_le]
    intro t ht
    rcases (show t = h ∨ t = k ∨ t = z from ht) with rfl | rfl | rfl
    · exact mem_sup_right (Subgroup.subset_closure rfl)
    · exact mem_sup_left hk
    · exact mem_sup_left hz.2
  have hHfg : H.FG := fg_of_normal_by_cyclic_engel H k hHsup hGfg (ambient_engel K eK hk)
  have hKfg : K.FG := fg_of_normal_by_cyclic_engel K h hKsup hGfg (ambient_engel H eH hh)
  let I' : Subgroup H := (H ⊓ K).comap H.subtype
  have : I'.Normal := inferInstance
  have hIsup : I' ⊔ Subgroup.closure ({(⟨h, hh⟩ : H)} : Set H) = ⊤ := by
    apply top_unique
    rintro ⟨a, haH⟩ _
    have ha : a ∈ K ⊔ Subgroup.closure ({h} : Set G) := by rw [hKsup]; exact mem_top a
    obtain ⟨b, hbK, c, hc, rfl⟩ := mem_sup_of_normal_left.mp ha
    obtain ⟨e, rfl⟩ := mem_closure_singleton.mp hc
    have hbH : b ∈ H := by
      have : b * h ^ e * h ^ (-e) ∈ H := mul_mem haH (zpow_mem hh (-e))
      rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one] at this
      exact this
    have h1 : (⟨b, hbH⟩ : H) ∈ I' := ⟨hbH, hbK⟩
    have h2 : (⟨h, hh⟩ : H) ^ e ∈ Subgroup.closure ({(⟨h, hh⟩ : H)} : Set H) :=
      Subgroup.mem_closure_singleton.mpr ⟨e, rfl⟩
    have hmul : (⟨b * h ^ e, haH⟩ : H) = ⟨b, hbH⟩ * (⟨h, hh⟩ : H) ^ e := by
      apply Subtype.ext
      rw [Subgroup.coe_mul, Subgroup.coe_zpow]
    rw [hmul]
    exact mul_mem (mem_sup_left h1) (mem_sup_right h2)
  have hI'fg : I'.FG := fg_of_normal_by_cyclic_engel I' ⟨h, hh⟩ hIsup
    ((Group.fg_iff_subgroup_fg H).mpr hHfg) (eH ⟨h, hh⟩)
  have hIfg : (H ⊓ K : Subgroup G).FG := by
    obtain ⟨F, hF⟩ := hI'fg
    refine ⟨F.image H.subtype, ?_⟩
    rw [Finset.coe_image, ← MonoidHom.map_closure, hF]
    ext g
    constructor
    · rintro ⟨⟨a, _⟩, haI, rfl⟩; exact haI
    · intro hg; exact ⟨⟨g, hg.1⟩, hg, rfl⟩
  exact ⟨hHfg, hKfg, hIfg⟩

private lemma maximal_avoiding (I : Subgroup G) (u : ℕ → G) (hu : ∀ n, u n ≠ 1) :
    ∃ N : Subgroup G, N.Normal ∧ N ≤ I ∧ (∀ n, u n ∉ N) ∧
      ∀ D : Subgroup G, D.Normal → N < D → D ≤ I → ∃ n, u n ∈ D := by
  classical
  let S : Set (Subgroup G) := {D | D.Normal ∧ D ≤ I ∧ ∀ n, u n ∉ D}
  have initial : (⊥ : Subgroup G) ∈ S := ⟨inferInstance, bot_le, by simpa using hu⟩
  obtain ⟨N, _, hN⟩ := zorn_le_nonempty₀ S (fun c hc chain x hx => by
    refine ⟨sSup c, ⟨sSup_normal c (fun D hD => (hc hD).1),
      sSup_le (fun D hD => (hc hD).2.1), ?_⟩, fun _ hD => le_sSup hD⟩
    intro n hn
    obtain ⟨D, hD, hm⟩ := (mem_sSup_of_directedOn ⟨x, hx⟩ chain.directedOn).mp hn
    exact (hc hD).2.2 n hm) ⊥ initial
  refine ⟨N, hN.1.1, hN.1.2.1, hN.1.2.2, ?_⟩
  intro D normal larger inside
  by_contra! avoids
  exact larger.not_ge (hN.2 ⟨normal, inside, avoids⟩ larger.le)

private lemma center_eq_bot_of_hits (H K : Subgroup G) [H.Normal] [K.Normal]
    (eH : IsEngelGroup H) (eK : IsEngelGroup K) {h k z : G}
    (hh : h ∈ H) (hk : k ∈ K)
    (survives : ∀ n, engelCommutator z (h * k) n ≠ 1)
    (hits : ∀ D : Subgroup G, D.Normal → D ≤ H ⊓ K → D ≠ ⊥ →
      ∃ n, engelCommutator z (h * k) n ∈ D) :
    Subgroup.center (H ⊓ K : Subgroup G) = ⊥ := by
  let I := H ⊓ K
  let Z := (Subgroup.center I).map I.subtype
  have : Z.Normal := by
    refine ⟨fun g hg x => ?_⟩
    rcases hg with ⟨a, ha, rfl⟩
    have hax : x * (a : G) * x⁻¹ ∈ I := (inferInstance : I.Normal).conj_mem a.1 a.2 x
    refine ⟨⟨x * (a : G) * x⁻¹, hax⟩, ?_, rfl⟩
    change (⟨x * (a : G) * x⁻¹, hax⟩ : I) ∈ Subgroup.center I
    rw [Subgroup.mem_center_iff]
    rintro ⟨b, hbI⟩
    apply Subtype.ext
    have hbx : x⁻¹ * b * x ∈ I := (inferInstance : I.Normal).conj_mem' b hbI x
    have hcomm : (x⁻¹ * b * x) * (a : G) = (a : G) * (x⁻¹ * b * x) :=
      congrArg Subtype.val (Subgroup.mem_center_iff.mp ha ⟨x⁻¹ * b * x, hbx⟩)
    change b * (x * (a : G) * x⁻¹) = (x * (a : G) * x⁻¹) * b
    have h2 : x * ((x⁻¹ * b * x) * (a : G)) * x⁻¹ = x * ((a : G) * (x⁻¹ * b * x)) * x⁻¹ := by
      rw [hcomm]
    simpa [mul_assoc] using h2
  have : IsMulCommutative Z := by
    refine ⟨⟨fun a b => ?_⟩⟩
    apply Subtype.ext
    rcases a.property with ⟨x, hx, hxa⟩
    rcases b.property with ⟨y, hy, hyb⟩
    change (a : G) * (b : G) = (b : G) * (a : G)
    rw [← hxa, ← hyb]
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hx y).symm
  have hc : ⁅h, k⁆ ∈ I :=
    ⟨commutator_le_left H K (commutator_mem_commutator hh hk),
     commutator_le_right H K (commutator_mem_commutator hh hk)⟩
  have comm : ⁅h, k⁆ ∈ centralizer (Z : Set G) := by
    rw [mem_centralizer_iff]
    rintro _ ⟨a, ha, rfl⟩
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp ha ⟨_, hc⟩).symm
  have hZ : Z = ⊥ := by
    by_contra hne
    obtain ⟨n, hn⟩ := hits Z inferInstance (by rintro _ ⟨a, _, rfl⟩; exact a.property) hne
    obtain ⟨m, hm⟩ := kills_on_layer Z (ambient_engel H eH hh) (ambient_engel K eK hk) comm ⟨_, hn⟩
    exact survives (n + m) (by rw [engel_add]; exact hm)
  apply le_antisymm _ bot_le
  intro w hw
  have : (w : G) ∈ Z := ⟨w, hw, rfl⟩
  rw [hZ, mem_bot] at this
  exact mem_bot.mpr (Subtype.ext this)

end LocalizationAndMaximalQuotient

theorem main : H1 → H2 → type_of% @Kourovka.«1.40».kourovka_1_40 := by
  intro hWilson hCore G _ H K hH hK eH eK hsup y x
  classical
  obtain ⟨m, hm⟩ := enter_intersection H K eH eK hsup x y
  obtain ⟨h, hh, k, hk, rfl⟩ :=
    mem_sup_of_normal_right.mp (show y ∈ H ⊔ K by rw [hsup]; exact mem_top y)
  let z := engelCommutator x (h * k) m
  have hz : z ∈ H ⊓ K := hm
  suffices htail : ∃ n, engelCommutator z (h * k) n = 1 by
    obtain ⟨n, hn⟩ := htail
    exact ⟨m + n, (engel_add x (h * k) m n).trans hn⟩
  let s : Set G := {h, k, z}
  let T := Subgroup.closure s
  let u : T := ⟨h, Subgroup.subset_closure (by simp [s])⟩
  let v : T := ⟨k, Subgroup.subset_closure (by simp [s])⟩
  let w : T := ⟨z, Subgroup.subset_closure (by simp [s])⟩
  let A : Subgroup T := H.comap T.subtype
  let B : Subgroup T := K.comap T.subtype
  have hgenT : Subgroup.closure ({u, v, w} : Set T) = ⊤ := by
    convert! closure_preimage_eq_top s using 2
    ext t
    simp only [s, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
    rfl
  have eA : IsEngelGroup A := engel_comap_subtype H T eH
  have eB : IsEngelGroup B := engel_comap_subtype K T eK
  obtain ⟨fgA, fgB, fgAB⟩ := three_fg A B eA eB hh hk hz hgenT
  suffices hT : ∃ n, engelCommutator w (u * v) n = 1 by
    obtain ⟨n, hn⟩ := hT
    exact ⟨n, (engel_map T.subtype w (u * v) n).symm.trans (by rw [hn, map_one])⟩
  by_contra! survives
  obtain ⟨N, normN, inside, miss, maximal⟩ := maximal_avoiding (A ⊓ B) (engelCommutator w (u * v)) survives
  let _ := normN
  let q := QuotientGroup.mk' N
  let Q := T ⧸ N
  let A' : Subgroup Q := A.map q
  let B' : Subgroup Q := B.map q
  have surj := QuotientGroup.mk'_surjective N
  have ker : q.ker = N := QuotientGroup.ker_mk' N
  let _ : A'.Normal := Subgroup.Normal.map (inferInstance : A.Normal) q surj
  let _ : B'.Normal := Subgroup.Normal.map (inferInstance : B.Normal) q surj
  have pre : (A' ⊓ B').comap q = A ⊓ B := by
    have kA : q.ker ≤ A := by rw [ker]; exact inside.trans inf_le_left
    have kB : q.ker ≤ B := by rw [ker]; exact inside.trans inf_le_right
    rw [comap_inf, comap_map_eq_self kA, comap_map_eq_self kB]
  have imageI : (A ⊓ B).map q = A' ⊓ B' := by
    rw [← pre, map_comap_eq_self_of_surjective surj]
  have imageTerm (n) : q (engelCommutator w (u * v) n) = engelCommutator (q w) (q u * q v) n := by
    rw [engel_map, map_mul]
  have alive (n) : engelCommutator (q w) (q u * q v) n ≠ 1 := by
    rw [← imageTerm]
    exact fun he => miss n ((QuotientGroup.eq_one_iff _).mp he)
  have hits : ∀ D : Subgroup Q, D.Normal → D ≤ A' ⊓ B' → D ≠ ⊥ →
      ∃ n, engelCommutator (q w) (q u * q v) n ∈ D := by
    intro D normD sub nonzero
    have larger : N < D.comap q := by
      refine lt_of_le_of_ne (ker.ge.trans (D.ker_le_comap q)) ?_
      intro he
      apply nonzero
      apply le_antisymm _ bot_le
      intro g hg
      obtain ⟨t, rfl⟩ := surj g
      have ht : t ∈ D.comap q := hg
      rw [← he] at ht
      exact (QuotientGroup.eq_one_iff t).mpr ht
    obtain ⟨n, hn⟩ := maximal (D.comap q) (normD.comap q) larger
      (by rw [← pre]; exact comap_mono sub)
    exact ⟨n, by rw [← imageTerm]; exact hn⟩
  have eA' : IsEngelGroup A' := engel_map_subgroup q A eA
  have eB' : IsEngelGroup B' := engel_map_subgroup q B eB
  have hu' : q u ∈ A' := ⟨u, hh, rfl⟩
  have hv' : q v ∈ B' := ⟨v, hk, rfl⟩
  have hw' : q w ∈ A' ⊓ B' := ⟨⟨w, hz.1, rfl⟩, ⟨w, hz.2, rfl⟩⟩
  have genQ : Subgroup.closure ({q u, q v, q w} : Set Q) = ⊤ := by
    simpa only [MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton] using
      (congrArg (fun P : Subgroup T => P.map q) hgenT).trans (map_top_of_surjective q surj)
  have imageFG : ∀ P : Subgroup T, P.FG → (P.map q).FG := by
    intro P hP
    obtain ⟨F, rfl⟩ := hP
    exact ⟨F.image q, by rw [Finset.coe_image, MonoidHom.map_closure]⟩
  have fgA' : A'.FG := imageFG A fgA
  have fgB' : B'.FG := imageFG B fgB
  have fgI' : (A' ⊓ B' : Subgroup Q).FG := by rw [← imageI]; exact imageFG (A ⊓ B) fgAB
  have eI' : IsEngelGroup (A' ⊓ B' : Subgroup Q) :=
    engel_of_inj (inclusion inf_le_left) (inclusion_injective inf_le_left) eA'
  have notNil : ¬ Group.IsNilpotent (A' ⊓ B' : Subgroup Q) := by
    intro hnil
    obtain ⟨c, hc⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries (A' ⊓ B')).mp hnil
    obtain ⟨n, hn⟩ := nilpotent_overlap_kills A' B' eA' eB' hu' hv' c hc (q w) hw'
    exact alive n hn
  have hInf : Infinite (A' ⊓ B' : Subgroup Q) := by
    by_contra hnotInf
    have : Finite (A' ⊓ B' : Subgroup Q) := not_infinite_iff_finite.mp hnotInf
    exact notNil (zorn_finite_engel_nilpotent (Nat.card (A' ⊓ B' : Subgroup Q))
      (A' ⊓ B' : Subgroup Q) rfl eI')
  have hNotSolv : ¬ Group.IsSolvable (A' ⊓ B' : Subgroup Q) := by
    intro hsolv
    obtain ⟨d, hd⟩ := hsolv.solvable
    have hnilTop : Group.IsNilpotent (⊤ : Subgroup (A' ⊓ B' : Subgroup Q)) :=
      gruenberg_solvable_engel_locally_nilpotent d (A' ⊓ B' : Subgroup Q) hd eI' ⊤
        (fg_top_of_group_fg ((Group.fg_iff_subgroup_fg (A' ⊓ B')).mpr fgI'))
    exact notNil (Group.isNilpotent_top.mp hnilTop)
  have hCenter : Subgroup.center (A' ⊓ B' : Subgroup Q) = ⊥ :=
    center_eq_bot_of_hits A' B' eA' eB' hu' hv' alive hits
  have hNotRF : ∃ x : (A' ⊓ B' : Subgroup Q), x ≠ 1 ∧
      ∀ M : Subgroup (A' ⊓ B' : Subgroup Q), M.Normal →
        Finite ((A' ⊓ B' : Subgroup Q) ⧸ M) → x ∈ M := by
    by_contra hRF
    push Not at hRF
    exact notNil (hWilson (A' ⊓ B' : Subgroup Q)
      ((Group.fg_iff_subgroup_fg (A' ⊓ B')).mpr fgI') eI' hRF)
  obtain ⟨n, hn⟩ := hCore Q A' B' inferInstance inferInstance eA' eB'
    (q u) hu' (q v) hv' (q w) hw' genQ fgA' fgB' fgI' hInf hNotSolv hCenter hNotRF hits
  exact alive n hn

end OMA.R_Kourovka_1_40_kourovka_1_40_R3
