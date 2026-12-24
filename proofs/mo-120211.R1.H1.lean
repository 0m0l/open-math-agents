import OMAReductions.R_mo_120211_R1
open Bool renaming and_eq_true → 𝔗,or_eq_true → 𝔚
open Complex renaming exp → 𝓁,norm_mul_exp_arg_mul_I → 𝓂,ofReal_div → 𝓗,arg_mem_Ioc → 𝓠,ofReal_sub → 𝓣,ofReal_add → 𝓥,exp_sub → 𝓨,exp_add → 𝓩,continuous_ofReal → 𝓴,ofReal_injective → 𝓸,exp_eq_one_iff → 𝓹,exp_pi_mul_I → 𝓽,cos_arg → 𝔒,ext → 𝔜,sub_re → 𝔬,sub_im → 𝔭,sin_arg → 𝔮,re → 𝔯,one_re → 𝔰,one_im → 𝔱,log_im → 𝔲,log → 𝔳,im → 𝔴,arg_one → 𝔵,abs_re_le_norm → 𝔶,abs_im_le_norm → 𝔷,abs_arg_le_pi → 𝔸
open Finset renaming mem_univ → 𝒜,univ → 𝒞,mem_erase → 𝒢,mem_filter → 𝒩,add_sum_erase → 𝒪,sum_add_distrib → 𝒱,sum_congr → 𝒳,range → 𝒴,sum_eq_single → 𝒶,sum_eq_zero → 𝒸,mem_singleton → 𝒹,mem_range → 𝒿,mem_insert → 𝓃,card_insert_of_notMem → 𝓆,card_filter → 𝓉,disjoint_left → 𝓊,sum_nbij → 𝓐,sum_subset → 𝓘,sum_pair → 𝓜,subset_univ → 𝓦,sum_apply → 𝓯,sum_comm → 𝓰,mul_sum → 𝓳,mem_singleton_self → 𝓷,sum_sub_distrib → 𝓺,card_singleton → 𝓼,sum_range_sub → 𝔂,card_le_card → 𝔇,mem_product → 𝔊,sum_le_sum → 𝔐,card_bij → 𝔔,sum_range_succ → 𝔹,sum_range_sub' → 𝔾,sum_product' → 𝕀,sum_filter_add_sum_filter_not → 𝕁,sum_filter → 𝕂,sum_const → 𝕃,single_le_sum → 𝕄,mem_insert_self → 𝕆,mem_insert_of_mem → 𝕊,mem_coe → 𝕌,card_univ → 𝕍,card_pos → 𝕎,card_erase_of_mem → 𝕏,card_eq_two → 𝕐,card_eq_one → 𝕒
open Fintype renaming card → 𝒰,card_le_of_injective → 𝓅,card_subtype → 𝓓,sum_equiv → 𝓧,card_subtype_compl → 𝓲,equivFinOfCardEq → 𝓶,card_fin → 𝔏,ofFinite → 𝔤,card_pos_iff → 𝔥,card_lt_of_injective_not_surjective → 𝔦,card_le_of_surjective → 𝔧,card_eq_one_iff → 𝔨,card_congr → 𝔩,card_coe → 𝔪,bijective_iff_injective_and_card → 𝔫
open Function renaming Injective → 𝓇,Surjective → 𝓚,Bijective → 𝔁,RightInverse → 𝔢,LeftInverse → 𝔣
open List renaming mem_cons_of_mem → 𝒦,isChain_cons_cons → 𝒯,mem_cons_self → 𝒲,mem_toFinset → 𝒵,all_eq_true → 𝒷,mem_finRange → 𝒻,nodup_cons → 𝒽,map_cons → 𝓀,finRange → 𝓈,mem_cons → 𝓋,tail_cons → 𝓍,getLast?_cons_cons → 𝓎,zip_cons_cons → 𝓑,sum_cons → 𝓒,cons_ne_nil → 𝓔,dropLast_cons_of_ne_nil → 𝓢,head?_cons → 𝓫,dropLast_subset → 𝓭,getLast?_singleton → 𝓻,mem_of_mem_tail → 𝔈,mem_of_getLast? → 𝔉,map_congr_left → 𝔎,mem_singleton → 𝔑,getLast?_map → 𝔓,length_map → 𝔙,mem_map → 𝔟,zip_nil_right → 𝕚,not_mem_nil → 𝕛,mem_append → 𝕜,map_dropLast → 𝕝,length_tail → 𝕞,length_dropLast → 𝕟,length_cons → 𝕠,head?_map → 𝕡,getLast?_eq_some_getLast → 𝕢,dropLast_singleton → 𝕣,dropLast_append_getLast → 𝕤
open Nat renaming card_eq_fintype_card → 𝓌,cast_pos → 𝓙,cast_zero → 𝓛,cast_add → 𝓪,div_add_mod → 𝓵,cast_one → 𝔃,cast_mul → 𝔄,cast_ite → 𝔅,le_of_succ_le → 𝔖,card → 𝔞
open Option.some renaming injEq → 𝓖,inj → 𝔀
open Real renaming dist_eq → 𝓏,arctan → 𝓬,cos_nonpos_of_pi_div_two_le_of_le → 𝓮,pi_pos → 𝓱,arctan_strictMono → 𝓿,arctan_one → 𝔘,cos → 𝔛,tan_eq_sin_div_cos → 𝕕,tan → 𝕖,cos_neg → 𝕗,arctan_tan → 𝕘,arctan_neg → 𝕙
open Set renaming disjoint_left → 𝒬,range → 𝓾


open Set
open scoped BigOperators Classical

namespace MO120211

open OMA.S_mo_120211 (Point Edge Planar IsFlow)

/-! ### Part 1: Mac Lane condition, Cycle Space Dimension, and Kuratowski Forbiddance -/

/-- Mac Lane's binary 2-basis condition on the cycle space of `G`. -/
def MacLane {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (k : ℕ) (b : Fin k → Edge G → ZMod 2),
    (∀ i, IsFlow (b i)) ∧
    (∀ x : Edge G → ZMod 2, IsFlow x →
      ∃! c : Fin k → ZMod 2, ∀ e, x e = ∑ i, c i * b i e) ∧
    ∀ e, 𝔞        {i : Fin k // b i e ≠ 0} ≤ 2

noncomputable instance edgeFintype {n : ℕ} (G : SimpleGraph (Fin n)) : Fintype (Edge G) :=
  𝔤                (Edge G)

/-- Construct an oriented `Edge G` from any adjacent pair `u, v`. -/
def mkEdge {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} (h : G.Adj u v) : Edge G :=
  if hlt : u < v then ⟨(u, v), hlt, h⟩
  else ⟨(v, u), lt_of_le_of_ne (le_of_not_gt hlt) (G.ne_of_adj h).symm, h.symm⟩

lemma mkEdge_symm {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} (h : G.Adj u v) :
    mkEdge h.symm = mkEdge h := by
  unfold mkEdge
  by_cases hlt : u < v
  · have hnot : ¬ v < u := not_lt_of_gt hlt
    simp [hlt, hnot]
  · have hlt' : v < u := lt_of_le_of_ne (le_of_not_gt hlt) (G.ne_of_adj h).symm
    simp [hlt, hlt']

lemma mkEdge_endpoints {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} (h : G.Adj u v) (w : Fin n) :
    (w = (mkEdge h).val.1 ∨ w = (mkEdge h).val.2) ↔ (w = u ∨ w = v) := by
  unfold mkEdge
  split_ifs <;> tauto

lemma mkEdge_eq_self {n : ℕ} {G : SimpleGraph (Fin n)} (e : Edge G) :
    mkEdge e.2.2 = e := by
  unfold mkEdge
  simp [e.2.1]

/-- Boundary linear map `∂ : (Edge G → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)`. -/
noncomputable def boundaryMap {n : ℕ} (G : SimpleGraph (Fin n)) :
    (Edge G → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun x v := ∑ e : Edge G, if v = e.val.1 ∨ v = e.val.2 then x e else 0
  map_add' x y := by
    ext v; simp only [Pi.add_apply, ← 𝒱                     ]
    refine 𝒳                rfl fun e _ => ?_; split_ifs <;> simp
  map_smul' c x := by
    ext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, 𝓳             ]
    refine 𝒳                rfl fun e _ => ?_; split_ifs <;> simp

/-- Cycle space of `G` as a `ZMod 2`-submodule of `Edge G → ZMod 2`. -/
noncomputable def cycleSpace {n : ℕ} (G : SimpleGraph (Fin n)) :
    Submodule (ZMod 2) (Edge G → ZMod 2) :=
  LinearMap.ker (boundaryMap G)

lemma zmod2_eq_one_of_ne_zero {z : ZMod 2} (h : z ≠ 0) : z = 1 := by
  fin_cases z
  · exact absurd rfl h
  · rfl

lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rfl

lemma zmod2_ind_add_le (a b : ZMod 2) :
    (if a + b ≠ 0 then (1 : ℕ) else 0) ≤ (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> decide

lemma mem_cycleSpace_iff {n : ℕ} {G : SimpleGraph (Fin n)} {x : Edge G → ZMod 2} :
    x ∈ cycleSpace G ↔ IsFlow x := by
  simp only [cycleSpace, LinearMap.mem_ker, boundaryMap, LinearMap.coe_mk, AddHom.coe_mk,
    IsFlow, funext_iff, Pi.zero_apply]

lemma boundaryMap_single {n : ℕ} (G : SimpleGraph (Fin n)) (e : Edge G) (v : Fin n) :
    boundaryMap G (Pi.single e (1 : ZMod 2)) v =
      (if v = e.val.1 then 1 else 0) + (if v = e.val.2 then 1 else 0) := by
  simp only [boundaryMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [𝒶                    e]
  · simp only [Pi.single_eq_same]
    have hne : e.val.1 ≠ e.val.2 := e.2.1.ne
    by_cases h1 : v = e.val.1
    · subst h1; simp [hne]
    · by_cases h2 : v = e.val.2
      · subst h2; simp [h1]
      · simp [h1, h2]
  · intro f _ hfe
    simp [Pi.single_eq_of_ne hfe]
  · intro he; exact absurd (𝒜               e) he

/-- Component parity linear map `(Fin n → ZMod 2) →ₗ[ZMod 2] (G.ConnectedComponent → ZMod 2)`. -/
noncomputable def compSumMap {n : ℕ} (G : SimpleGraph (Fin n)) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (G.ConnectedComponent → ZMod 2) where
  toFun y C := ∑ v ∈ 𝒞.filter           (fun v => G.connectedComponentMk v = C), y v
  map_add' y₁ y₂ := by ext C; simp [𝒱                     ]
  map_smul' c y := by ext C; simp [𝓳             ]

lemma compSumMap_surjective {n : ℕ} (G : SimpleGraph (Fin n)) :
    𝓚                   (compSumMap G) := by
  intro f
  have hrep : ∀ C : G.ConnectedComponent, ∃ v : Fin n, G.connectedComponentMk v = C :=
    fun C => C.nonempty_supp
  choose rep hrep using hrep
  refine ⟨fun v => if v = rep (G.connectedComponentMk v) then f (G.connectedComponentMk v) else 0, ?_⟩
  ext C
  simp only [compSumMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [𝒶                    (rep C)]
  · simp [hrep C]
  · intro v hv hne
    have hC : G.connectedComponentMk v = C := (𝒩.mp                 hv).2
    simp [hC, hne]
  · intro hnot
    exfalso; exact hnot (𝒩.mpr                 ⟨𝒜               _, hrep C⟩)

/-- Indicator edge-vector of a walk (mod 2). -/
noncomputable def walkFlow {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ {u v : Fin n}, G.Walk u v → (Edge G → ZMod 2)
  | _, _, .nil => 0
  | _, _, .cons h p => Pi.single (mkEdge h) (1 : ZMod 2) + walkFlow p

lemma boundaryMap_walkFlow {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ {u v : Fin n} (p : G.Walk u v) (w : Fin n),
      boundaryMap G (walkFlow p) w = (if w = u then 1 else 0) + (if w = v then 1 else 0)
  | u, _, .nil, w => by
    simp only [walkFlow, map_zero, Pi.zero_apply]
    by_cases h : w = u
    · subst h; simp; decide
    · simp [h]
  | u, v, .cons (v := t) h p, w => by
    simp only [walkFlow, map_add, Pi.add_apply, boundaryMap_single, boundaryMap_walkFlow p w]
    have h1 : (if w = (mkEdge h).val.1 then (1 : ZMod 2) else 0) +
        (if w = (mkEdge h).val.2 then 1 else 0) =
        (if w = u then 1 else 0) + (if w = t then 1 else 0) := by
      unfold mkEdge
      split_ifs <;> ring
    rw [h1]
    have ht : (if w = t then (1 : ZMod 2) else 0) + (if w = t then 1 else 0) = 0 := by
      split_ifs <;> decide
    calc (if w = u then (1 : ZMod 2) else 0) + (if w = t then 1 else 0) +
          ((if w = t then 1 else 0) + (if w = v then 1 else 0))
        = (if w = u then 1 else 0) + ((if w = t then 1 else 0) + (if w = t then 1 else 0)) +
          (if w = v then 1 else 0) := by ring
      _ = (if w = u then 1 else 0) + (if w = v then 1 else 0) := by rw [ht, add_zero]

lemma range_boundaryMap_eq_ker_compSumMap {n : ℕ} (G : SimpleGraph (Fin n)) :
    LinearMap.range (boundaryMap G) = LinearMap.ker (compSumMap G) := by
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    ext C
    simp only [compSumMap, boundaryMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    rw [𝓰              ]
    refine 𝒸                  fun e _ => ?_
    have hsame : G.connectedComponentMk e.val.1 = G.connectedComponentMk e.val.2 :=
      SimpleGraph.ConnectedComponent.eq.mpr e.2.2.reachable
    by_cases hC : G.connectedComponentMk e.val.1 = C
    · have hC2 : G.connectedComponentMk e.val.2 = C := hsame.symm.trans hC
      have h1 : e.val.1 ∈ 𝒞.filter           (fun v => G.connectedComponentMk v = C) :=
        𝒩.mpr                 ⟨𝒜               _, hC⟩
      have h2 : e.val.2 ∈ 𝒞.filter           (fun v => G.connectedComponentMk v = C) :=
        𝒩.mpr                 ⟨𝒜               _, hC2⟩
      have hsub : ∑ v ∈ 𝒞.filter           (fun v => G.connectedComponentMk v = C),
          (if v = e.val.1 ∨ v = e.val.2 then x e else 0) =
          ∑ v ∈ ({e.val.1, e.val.2} : Finset (Fin n)),
          (if v = e.val.1 ∨ v = e.val.2 then x e else 0) := by
        symm
        refine 𝓘                 (by intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption) ?_
        intro v _ hv
        simp only [𝓃                , 𝒹                   , not_or] at hv
        simp [hv.1, hv.2]
      rw [hsub, 𝓜               e.2.1.ne]
      simp only [true_or, or_true, ↓reduceIte]
      have h2z : (2 : ZMod 2) = 0 := rfl
      calc x e + x e = 2 * x e := by ring
        _ = 0 := by rw [h2z, zero_mul]
    · refine 𝒸                  fun v hv => ?_
      have hvC : G.connectedComponentMk v = C := (𝒩.mp                 hv).2
      have hv1 : v ≠ e.val.1 := fun h => hC (h ▸ hvC)
      have hv2 : v ≠ e.val.2 := fun h => hC (hsame.trans (h ▸ hvC))
      simp [hv1, hv2]
  · intro y hy
    rw [LinearMap.mem_ker] at hy
    have hrep : ∀ C : G.ConnectedComponent, ∃ r : Fin n, G.connectedComponentMk r = C :=
      fun C => C.nonempty_supp
    choose rep hrep using hrep
    have hwalk : ∀ v : Fin n, G.Walk v (rep (G.connectedComponentMk v)) := fun v =>
      Classical.choice (SimpleGraph.ConnectedComponent.eq.mp (hrep (G.connectedComponentMk v)).symm)
    refine ⟨∑ v : Fin n, y v • walkFlow (hwalk v), ?_⟩
    rw [map_sum]
    ext w
    simp only [𝓯               , map_smul, Pi.smul_apply, smul_eq_mul, boundaryMap_walkFlow,
      mul_add, 𝒱                     ]
    have hfirst : ∑ v : Fin n, y v * (if w = v then 1 else 0) = y w := by
      rw [𝒶                    w]
      · simp
      · intro v _ hvw; simp [Ne.symm hvw]
      · intro h; exact absurd (𝒜               w) h
    have hsecond : ∑ v : Fin n, y v * (if w = rep (G.connectedComponentMk v) then 1 else 0) = 0 := by
      by_cases hw : ∃ C, w = rep C
      · rcases hw with ⟨C, rfl⟩
        have hcomp : ∀ v : Fin n, rep C = rep (G.connectedComponentMk v) ↔ G.connectedComponentMk v = C := by
          intro v; constructor
          · intro heq
            have h1 := congr_arg G.connectedComponentMk heq
            rw [hrep C, hrep _] at h1
            exact h1.symm
          · intro h; rw [h]
        have hsum : ∑ v : Fin n, y v * (if rep C = rep (G.connectedComponentMk v) then 1 else 0) =
            ∑ v ∈ 𝒞.filter           (fun v => G.connectedComponentMk v = C), y v := by
          rw [𝕂                ]
          refine 𝒳                rfl fun v _ => ?_
          by_cases h : G.connectedComponentMk v = C
          · simp [h, (hcomp v).mpr h]
          · simp [h, mt (hcomp v).mp h]
        rw [hsum]
        have := congr_fun hy C
        simpa [compSumMap] using this
      · push Not at hw
        refine 𝒸                  fun v _ => ?_
        simp [hw (G.connectedComponentMk v)]
    rw [hfirst, hsecond, add_zero]

/-- Fundamental cycle-space dimension identity: `dim(CycleSpace G) + n = |E| + c(G)`. -/
theorem finrank_cycleSpace_add_verts {n : ℕ} (G : SimpleGraph (Fin n)) :
    Module.finrank (ZMod 2) (cycleSpace G) + n =
      𝒰            (Edge G) + 𝒰            G.ConnectedComponent := by
  have hrn1 := LinearMap.finrank_range_add_finrank_ker (boundaryMap G)
  have hrn2 := LinearMap.finrank_range_add_finrank_ker (compSumMap G)
  rw [LinearMap.range_eq_top.mpr (compSumMap_surjective G), finrank_top] at hrn2
  rw [range_boundaryMap_eq_ker_compSumMap G] at hrn1
  have h1 : Module.finrank (ZMod 2) (Edge G → ZMod 2) = 𝒰            (Edge G) :=
    Module.finrank_pi (ZMod 2)
  have h2 : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by
    rw [Module.finrank_pi (ZMod 2), 𝔏               ]
  have h3 : Module.finrank (ZMod 2) (G.ConnectedComponent → ZMod 2) =
      𝒰            G.ConnectedComponent :=
    Module.finrank_pi (ZMod 2)
  change Module.finrank (ZMod 2) (LinearMap.ker (boundaryMap G)) + n =
    𝒰            (Edge G) + 𝒰            G.ConnectedComponent
  omega

/-- Any `b : Fin k → Edge G → ZMod 2` witnessing `MacLane G` has `k = finrank (cycleSpace G)`. -/
lemma macLane_basis_card {n k : ℕ} {G : SimpleGraph (Fin n)}
    (b : Fin k → Edge G → ZMod 2)
    (hb_flow : ∀ i, IsFlow (b i))
    (hb_basis : ∀ x : Edge G → ZMod 2, IsFlow x →
      ∃! c : Fin k → ZMod 2, ∀ e, x e = ∑ i, c i * b i e) :
    k = Module.finrank (ZMod 2) (cycleSpace G) := by
  let L : (Fin k → ZMod 2) →ₗ[ZMod 2] cycleSpace G :=
    { toFun := fun c => ⟨fun e => ∑ i, c i * b i e, by
        have hmem : (∑ i : Fin k, c i • b i) ∈ cycleSpace G :=
          Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mem_cycleSpace_iff.mpr (hb_flow i))
        convert hmem using 1
        ext e; simp [𝓯               , smul_eq_mul]⟩
      map_add' := fun c₁ c₂ => by
        ext e; simp [add_mul, 𝒱                     ]
      map_smul' := fun a c => by
        ext e; simp [mul_assoc, 𝓳             ] }
  have hbij : 𝔁                  L := by
    constructor
    · intro c₁ c₂ heq
      have h1 : ∀ e, (∑ i, c₁ i * b i e) = ∑ i, c₂ i * b i e := fun e => by
        have := congr_arg (fun z : cycleSpace G => z.val e) heq
        simpa [L] using this
      have hflow : IsFlow (fun e => ∑ i, c₁ i * b i e) :=
        mem_cycleSpace_iff.mp (L c₁).2
      obtain ⟨c, _, huniq⟩ := hb_basis _ hflow
      exact (huniq c₁ fun _ => rfl).trans (huniq c₂ h1).symm
    · rintro ⟨x, hx⟩
      obtain ⟨c, hc, _⟩ := hb_basis x (mem_cycleSpace_iff.mp hx)
      exact ⟨c, Subtype.ext (funext fun e => (hc e).symm)⟩
  let e : (Fin k → ZMod 2) ≃ₗ[ZMod 2] cycleSpace G := LinearEquiv.ofBijective L hbij
  have hfr := e.finrank_eq
  rw [Module.finrank_pi (ZMod 2), 𝔏               ] at hfr
  exact hfr

/-- In any simple graph, every nonzero flow has support of size at least 3. -/
lemma three_le_card_support_of_isFlow {n : ℕ} {G : SimpleGraph (Fin n)}
    {x : Edge G → ZMod 2} (hx : IsFlow x) (hne : x ≠ 0) :
    3 ≤ (𝒞.filter           fun e : Edge G => x e ≠ 0).card := by
  have hex : ∃ e : Edge G, x e ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  rcases hex with ⟨e₀, he₀⟩
  have hother : ∀ v : Fin n, (v = e₀.val.1 ∨ v = e₀.val.2) →
      ∃ e : Edge G, e ≠ e₀ ∧ (v = e.val.1 ∨ v = e.val.2) ∧ x e ≠ 0 := by
    intro v hv
    by_contra hno; push Not at hno
    have hv0 := hx v
    have hsum : ∑ e : Edge G, (if v = e.val.1 ∨ v = e.val.2 then x e else 0) = x e₀ := by
      rw [𝒶                    e₀]
      · simp [hv]
      · intro e _ hee₀
        split_ifs with hve
        · exact hno e hee₀ hve
        · rfl
      · intro h; exact absurd (𝒜               e₀) h
    rw [hsum] at hv0
    exact he₀ hv0
  obtain ⟨e₁, he₁_ne, he₁_inc, he₁_nz⟩ := hother e₀.val.1 (Or.inl rfl)
  obtain ⟨e₂, he₂_ne, he₂_inc, he₂_nz⟩ := hother e₀.val.2 (Or.inr rfl)
  have he₁₂ : e₁ ≠ e₂ := by
    intro heq
    subst heq
    have hpair : e₁.val = e₀.val := by
      rcases he₁_inc with h1 | h1 <;> rcases he₂_inc with h2 | h2
      · exact absurd (h1.trans h2.symm) e₀.2.1.ne
      · exact Prod.ext h1.symm h2.symm
      · exfalso
        have hlt1 := e₀.2.1
        have hlt2 := e₁.2.1
        rw [h1, h2] at hlt1
        exact not_lt_of_gt hlt2 hlt1
      · exact absurd (h1.trans h2.symm) e₀.2.1.ne
    exact he₁_ne (Subtype.ext hpair)
  have hsub : ({e₀, e₁, e₂} : Finset (Edge G)) ⊆ 𝒞.filter           fun e => x e ≠ 0 := by
    intro e he
    simp only [𝓃                , 𝒹                   ] at he
    rw [𝒩                ]
    rcases he with rfl | rfl | rfl
    · exact ⟨𝒜               _, he₀⟩
    · exact ⟨𝒜               _, he₁_nz⟩
    · exact ⟨𝒜               _, he₂_nz⟩
  have hcard : ({e₀, e₁, e₂} : Finset (Edge G)).card = 3 := by
    rw [𝓆                           , 𝓆                           , 𝓼                    ]
    · simp [he₁₂]
    · simp [he₁_ne.symm, he₂_ne.symm]
  exact hcard ▸ 𝔇                   hsub

/-- In a bipartite simple graph, every nonzero flow has support of size at least 4. -/
lemma four_le_card_support_of_isFlow_bipartite {n : ℕ} {G : SimpleGraph (Fin n)}
    (col : Fin n → Bool) (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
    {x : Edge G → ZMod 2} (hx : IsFlow x) (hne : x ≠ 0) :
    4 ≤ (𝒞.filter           fun e : Edge G => x e ≠ 0).card := by
  have hex : ∃ e : Edge G, x e ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  rcases hex with ⟨e₀, he₀⟩
  have hother : ∀ (e_ref : Edge G) (v : Fin n), x e_ref ≠ 0 → (v = e_ref.val.1 ∨ v = e_ref.val.2) →
      ∃ e : Edge G, e ≠ e_ref ∧ (v = e.val.1 ∨ v = e.val.2) ∧ x e ≠ 0 := by
    intro e_ref v href hv
    by_contra hno; push Not at hno
    have hv0 := hx v
    have hsum : ∑ e : Edge G, (if v = e.val.1 ∨ v = e.val.2 then x e else 0) = x e_ref := by
      rw [𝒶                    e_ref]
      · simp [hv]
      · intro e _ hee
        split_ifs with hve
        · exact hno e hee hve
        · rfl
      · intro h; exact absurd (𝒜               e_ref) h
    rw [hsum] at hv0
    exact href hv0
  obtain ⟨e₁, he₁_ne, he₁_inc, he₁_nz⟩ := hother e₀ e₀.val.1 he₀ (Or.inl rfl)
  obtain ⟨e₂, he₂_ne, he₂_inc, he₂_nz⟩ := hother e₀ e₀.val.2 he₀ (Or.inr rfl)
  have he₁₂ : e₁ ≠ e₂ := by
    intro heq; subst heq
    have hpair : e₁.val = e₀.val := by
      rcases he₁_inc with h1 | h1 <;> rcases he₂_inc with h2 | h2
      · exact absurd (h1.trans h2.symm) e₀.2.1.ne
      · exact Prod.ext h1.symm h2.symm
      · exfalso; have hlt1 := e₀.2.1; have hlt2 := e₁.2.1; rw [h1, h2] at hlt1; exact not_lt_of_gt hlt2 hlt1
      · exact absurd (h1.trans h2.symm) e₀.2.1.ne
    exact he₁_ne (Subtype.ext hpair)
  -- Other endpoint w₁ of e₁ (≠ e₀.val.1)
  let w₁ : Fin n := if e₀.val.1 = e₁.val.1 then e₁.val.2 else e₁.val.1
  have hw₁_inc : w₁ = e₁.val.1 ∨ w₁ = e₁.val.2 := by
    simp only [w₁]; split_ifs <;> simp
  have hw₁_adj_u : G.Adj e₀.val.1 w₁ := by
    simp only [w₁]
    split_ifs with h
    · rw [h]; exact e₁.2.2
    · rcases he₁_inc with h1 | h1
      · exact absurd h1 h
      · rw [h1]; exact e₁.2.2.symm
  have hw₁_ne_u : w₁ ≠ e₀.val.1 := (G.ne_of_adj hw₁_adj_u).symm
  have hw₁_ne_v : w₁ ≠ e₀.val.2 := by
    intro heq
    have hpair : e₁.val = e₀.val := by
      simp only [w₁] at heq
      split_ifs at heq with h
      · exact Prod.ext h.symm heq
      · rcases he₁_inc with h1 | h1
        · exact absurd h1 h
        · exfalso; have hlt1 := e₀.2.1; have hlt2 := e₁.2.1; rw [← heq, h1] at hlt1; exact not_lt_of_gt hlt2 hlt1
    exact he₁_ne (Subtype.ext hpair)
  -- Other endpoint w₂ of e₂ (≠ e₀.val.2)
  let w₂ : Fin n := if e₀.val.2 = e₂.val.1 then e₂.val.2 else e₂.val.1
  have hw₂_adj_v : G.Adj e₀.val.2 w₂ := by
    simp only [w₂]
    split_ifs with h
    · rw [h]; exact e₂.2.2
    · rcases he₂_inc with h1 | h1
      · exact absurd h1 h
      · rw [h1]; exact e₂.2.2.symm
  have hw₁_ne_w₂ : w₁ ≠ w₂ := by
    intro heq
    have hc1 := hcol _ _ hw₁_adj_u
    have hc2 := hcol _ _ hw₂_adj_v
    have hc0 := hcol _ _ e₀.2.2
    rw [← heq] at hc2
    cases hcu : col e₀.val.1 <;> cases hcv : col e₀.val.2 <;> cases hcw : col w₁ <;>
      simp [hcu, hcv, hcw] at hc0 hc1 hc2
  obtain ⟨e₃, he₃_ne1, he₃_inc, he₃_nz⟩ := hother e₁ w₁ he₁_nz hw₁_inc
  have he₃_ne0 : e₃ ≠ e₀ := by
    intro heq; subst heq
    rcases he₃_inc with h | h
    · exact hw₁_ne_u h
    · exact hw₁_ne_v h
  have he₃_ne2 : e₃ ≠ e₂ := by
    intro heq; subst heq
    have he₂_end : w₁ = e₀.val.2 ∨ w₁ = w₂ := by
      simp only [w₂]
      split_ifs with h
      · rcases he₃_inc with h1 | h1
        · exact Or.inl (h1.trans h.symm)
        · exact Or.inr h1
      · rcases he₂_inc with h2 | h2
        · exact absurd h2 h
        · rcases he₃_inc with h1 | h1
          · exact Or.inr h1
          · exact Or.inl (h1.trans h2.symm)
    rcases he₂_end with h | h
    · exact hw₁_ne_v h
    · exact hw₁_ne_w₂ h
  have hsub : ({e₀, e₁, e₂, e₃} : Finset (Edge G)) ⊆ 𝒞.filter           fun e => x e ≠ 0 := by
    intro e he
    simp only [𝓃                , 𝒹                   ] at he
    rw [𝒩                ]
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨𝒜               _, he₀⟩
    · exact ⟨𝒜               _, he₁_nz⟩
    · exact ⟨𝒜               _, he₂_nz⟩
    · exact ⟨𝒜               _, he₃_nz⟩
  have hcard : ({e₀, e₁, e₂, e₃} : Finset (Edge G)).card = 4 := by
    rw [𝓆                           , 𝓆                           , 𝓆                           ,
      𝓼                    ]
    · simp [he₃_ne2.symm]
    · simp [he₁₂, he₃_ne1.symm]
    · simp [he₁_ne.symm, he₂_ne.symm, he₃_ne0.symm]
  exact hcard ▸ 𝔇                   hsub

/-- Counting obstruction for `MacLane`: if every nonzero flow has support `≥ g` and
`dim(CycleSpace G) = k ≥ 1`, then `(k + 1) * g ≤ 2 * |E|`. -/
lemma macLane_girth_bound {n g : ℕ} {G : SimpleGraph (Fin n)}
    (hg : ∀ x : Edge G → ZMod 2, IsFlow x → x ≠ 0 → g ≤ (𝒞.filter           fun e => x e ≠ 0).card)
    (hML : MacLane G) (hk_pos : 0 < Module.finrank (ZMod 2) (cycleSpace G)) :
    (Module.finrank (ZMod 2) (cycleSpace G) + 1) * g ≤ 2 * 𝒰            (Edge G) := by
  rcases hML with ⟨k, b, hb_flow, hb_basis, hb_le2⟩
  have hk_eq : k = Module.finrank (ZMod 2) (cycleSpace G) := macLane_basis_card b hb_flow hb_basis
  have hk_pos' : 0 < k := hk_eq ▸ hk_pos
  rw [← hk_eq]
  -- Define b_ext : Fin (k + 1) → Edge G → ZMod 2 with last entry = ∑ i : Fin k, b i
  let b_sum : Edge G → ZMod 2 := fun e => ∑ i : Fin k, b i e
  have hb_sum_flow : IsFlow b_sum := by
    rw [← mem_cycleSpace_iff]
    have hmem : (∑ i : Fin k, b i) ∈ cycleSpace G :=
      Submodule.sum_mem _ fun i _ => mem_cycleSpace_iff.mpr (hb_flow i)
    convert hmem using 1
    ext e; simp [b_sum, 𝓯               ]
  have hb_ne0 : ∀ i : Fin k, b i ≠ 0 := by
    intro i h0
    obtain ⟨c, _, huniq⟩ := hb_basis 0 (mem_cycleSpace_iff.mp (Submodule.zero_mem _))
    have hc0 : (fun _ : Fin k => (0 : ZMod 2)) = c := huniq _ (by intro e; simp)
    have hci : (Pi.single i (1 : ZMod 2)) = c := huniq _ (by
      intro e
      rw [𝒶                    i]
      · simp [h0]
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro h; exact absurd (𝒜               i) h)
    have := congr_fun (hci.trans hc0.symm) i
    simp at this
  have hb_sum_ne0 : b_sum ≠ 0 := by
    intro h0
    obtain ⟨c, _, huniq⟩ := hb_basis 0 (mem_cycleSpace_iff.mp (Submodule.zero_mem _))
    have hc0 : (fun _ : Fin k => (0 : ZMod 2)) = c := huniq _ (by intro e; simp)
    have hc1 : (fun _ : Fin k => (1 : ZMod 2)) = c := huniq _ (by
      intro e; simpa [b_sum] using (congr_fun h0 e).symm)
    have := congr_fun (hc1.trans hc0.symm) ⟨0, hk_pos'⟩
    simp at this
  let bext : Fin (k + 1) → Edge G → ZMod 2 :=
    Fin.snoc b b_sum
  have hext_flow : ∀ j : Fin (k + 1), IsFlow (bext j) := fun j =>
    Fin.lastCases (by simpa [bext] using hb_sum_flow) (fun i => by simpa [bext] using hb_flow i) j
  have hext_ne0 : ∀ j : Fin (k + 1), bext j ≠ 0 := fun j =>
    Fin.lastCases (by simpa [bext] using hb_sum_ne0) (fun i => by simpa [bext] using hb_ne0 i) j
  -- Every edge e lies in at most 2 of bext 0, ..., bext k!
  have hext_le2 : ∀ e : Edge G, (𝒞.filter           fun j : Fin (k + 1) => bext j e ≠ 0).card ≤ 2 := by
    intro e
    have hbase : (𝒞.filter           fun i : Fin k => b i e ≠ 0).card ≤ 2 := by
      simpa [𝓌                       , 𝓓                   ] using hb_le2 e
    -- Split Fin (k + 1) into castSucc (Fin k) and last k
    have hsplit : (𝒞.filter           fun j : Fin (k + 1) => bext j e ≠ 0).card =
        (𝒞.filter           fun i : Fin k => b i e ≠ 0).card + (if b_sum e ≠ 0 then 1 else 0) := by
      rw [𝓉                 , 𝓉                 , Fin.sum_univ_castSucc]
      simp [bext, Fin.snoc_castSucc, Fin.snoc_last]
    rw [hsplit]
    set s := (𝒞.filter           fun i : Fin k => b i e ≠ 0).card
    have hbsum_val : b_sum e = (s : ZMod 2) := by
      simp only [b_sum, s]
      rw [← 𝕁                                    𝒞           (fun i : Fin k => b i e ≠ 0)]
      have h0 : ∑ i ∈ 𝒞.filter           (fun i : Fin k => ¬ b i e ≠ 0), b i e = 0 :=
        𝒸                  fun i hi => not_not.mp (𝒩.mp                 hi).2
      have h1 : ∑ i ∈ 𝒞.filter           (fun i : Fin k => b i e ≠ 0), b i e =
          ∑ _i ∈ 𝒞.filter           (fun i : Fin k => b i e ≠ 0), (1 : ZMod 2) :=
        𝒳                rfl fun i hi => zmod2_eq_one_of_ne_zero (𝒩.mp                 hi).2
      rw [h0, add_zero, h1, 𝕃               , nsmul_eq_mul, mul_one]
    interval_cases hs : s
    · simp [hbsum_val]
    · split_ifs <;> omega
    · have : b_sum e = 0 := by rw [hbsum_val]; decide
      simp [this]
  -- Double-count pairs (j, e) with bext j e ≠ 0
  have hlo : (k + 1) * g ≤ ∑ j : Fin (k + 1), (𝒞.filter           fun e : Edge G => bext j e ≠ 0).card := by
    calc (k + 1) * g = ∑ _j : Fin (k + 1), g := by simp
      _ ≤ ∑ j : Fin (k + 1), (𝒞.filter           fun e : Edge G => bext j e ≠ 0).card :=
          𝔐                 fun j _ => hg (bext j) (hext_flow j) (hext_ne0 j)
  have hswap : (∑ j : Fin (k + 1), (𝒞.filter           fun e : Edge G => bext j e ≠ 0).card) =
      ∑ e : Edge G, (𝒞.filter           fun j : Fin (k + 1) => bext j e ≠ 0).card := by
    simp only [𝓉                 ]
    exact 𝓰              
  have hhi : (∑ e : Edge G, (𝒞.filter           fun j : Fin (k + 1) => bext j e ≠ 0).card) ≤
      2 * 𝒰            (Edge G) := by
    calc (∑ e : Edge G, (𝒞.filter           fun j : Fin (k + 1) => bext j e ≠ 0).card)
        ≤ ∑ _e : Edge G, 2 := 𝔐                 fun e _ => hext_le2 e
      _ = 2 * 𝒰            (Edge G) := by simp [mul_comm]
  omega

/-- Complete graph `K₅` on `Fin 5`. -/
def K5 : SimpleGraph (Fin 5) := ⊤

/-- Complete bipartite graph `K₃,₃` on `Fin 6` (parts `{0, 1, 2}` and `{3, 4, 5}`). -/
def K33 : SimpleGraph (Fin 6) where
  Adj u v := (u.val < 3 ∧ 3 ≤ v.val) ∨ (3 ≤ u.val ∧ v.val < 3)
  symm := ⟨fun _ _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩⟩
  loopless := ⟨fun u h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

lemma K5_card_edge : 𝒰            (Edge K5) = 10 := by
  have h1 : 𝒰            (Edge K5) =
      (𝒞.filter           fun p : Fin 5 × Fin 5 => decide (p.1 < p.2) = true).card := by
    rw [𝓓                   ]
    congr 1; ext p; simp [K5]
    exact ne_of_lt
  rw [h1]; decide

lemma K33_card_edge : 𝒰            (Edge K33) = 9 := by
  have h1 : 𝒰            (Edge K33) =
      (𝒞.filter           fun p : Fin 6 × Fin 6 =>
        (decide (p.1 < p.2) && ((decide (p.1.val < 3) && decide (3 ≤ p.2.val)) ||
          (decide (3 ≤ p.1.val) && decide (p.2.val < 3)))) = true).card := by
    rw [← 𝔪               ]
    refine 𝔩                 
      { toFun := fun e => ⟨e.1, 𝒩.mpr                 ⟨𝒜               _, by
          have h1 := e.2.1; have h2 := e.2.2
          simp only [K33] at h2
          simp only [𝔗               , 𝔚              , decide_eq_true_eq]
          exact ⟨h1, h2⟩⟩⟩
        invFun := fun e => ⟨e.1, by
          have hm := (𝒩.mp                 e.2).2
          simp only [𝔗               , 𝔚              , decide_eq_true_eq] at hm
          exact ⟨hm.1, hm.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h1]; decide

lemma K5_connected : K5.Connected := by
  refine ⟨fun u v => ?_⟩
  by_cases h : u = v
  · subst h; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable h

lemma K33_connected : K33.Connected := by
  refine ⟨fun u v => ?_⟩
  have h3 : ∀ w : Fin 6, K33.Reachable 0 w := by
    intro w
    by_cases hw : w.val < 3
    · have h03 : K33.Adj 0 3 := Or.inl ⟨by decide, by decide⟩
      have h3w : K33.Adj 3 w := Or.inr ⟨by decide, hw⟩
      exact h03.reachable.trans h3w.reachable
    · have h0w : K33.Adj 0 w := Or.inl ⟨by decide, by omega⟩
      exact h0w.reachable
  exact (h3 u).symm.trans (h3 v)

lemma card_connectedComponent_of_connected {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected) :
    𝒰            G.ConnectedComponent = 1 := by
  rw [𝔨                      ]
  obtain ⟨v₀⟩ := hG.nonempty
  refine ⟨G.connectedComponentMk v₀, fun C => ?_⟩
  obtain ⟨v, hv⟩ := C.nonempty_supp
  rw [← hv, SimpleGraph.ConnectedComponent.eq]
  exact hG.preconnected v v₀

/-- `K₅` does not satisfy Mac Lane's criterion (`7 * 3 = 21 > 20`). -/
theorem not_macLane_K5 : ¬ MacLane K5 := by
  intro hML
  have hdim := finrank_cycleSpace_add_verts K5
  rw [K5_card_edge, card_connectedComponent_of_connected K5_connected] at hdim
  have hk : Module.finrank (ZMod 2) (cycleSpace K5) = 6 := by omega
  have hbd := macLane_girth_bound (G := K5) (g := 3)
    (fun x hx hne => three_le_card_support_of_isFlow hx hne) hML (by omega)
  rw [hk, K5_card_edge] at hbd
  omega

/-- `K₃,₃` does not satisfy Mac Lane's criterion (`5 * 4 = 20 > 18`). -/
theorem not_macLane_K33 : ¬ MacLane K33 := by
  intro hML
  have hdim := finrank_cycleSpace_add_verts K33
  rw [K33_card_edge, card_connectedComponent_of_connected K33_connected] at hdim
  have hk : Module.finrank (ZMod 2) (cycleSpace K33) = 4 := by omega
  have hbip : ∀ u v : Fin 6, K33.Adj u v → decide (u.val < 3) ≠ decide (v.val < 3) := by
    intro u v h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, show ¬ v.val < 3 by omega]
    · simp [h2, show ¬ u.val < 3 by omega]
  have hbd := macLane_girth_bound (G := K33) (g := 4)
    (fun x hx hne => four_le_card_support_of_isFlow_bipartite (fun u => decide (u.val < 3)) hbip hx hne)
    hML (by omega)
  rw [hk, K33_card_edge] at hbd
  omega

/-- Transfer `MacLane` across a graph isomorphism `G ≃g H`. -/
lemma macLane_of_iso {n m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    (φ : G ≃g H) (hML : MacLane G) : MacLane H := by
  rcases hML with ⟨k, b, hb_flow, hb_basis, hb_le2⟩
  -- Bijection Edge H ≃ Edge G via φ⁻¹
  let eMap : Edge H → Edge G := fun e => mkEdge (φ.symm.map_rel_iff.mpr e.2.2)
  let eInv : Edge G → Edge H := fun e => mkEdge (φ.map_rel_iff.mpr e.2.2)
  have hleft : 𝔣                    eInv eMap := by
    intro e
    apply Subtype.ext
    simp only [eInv, eMap]
    have h1 : ∀ w, (w = (mkEdge (φ.map_rel_iff.mpr (mkEdge (φ.symm.map_rel_iff.mpr e.2.2)).2.2)).val.1 ∨
        w = (mkEdge (φ.map_rel_iff.mpr (mkEdge (φ.symm.map_rel_iff.mpr e.2.2)).2.2)).val.2) ↔
        (w = e.val.1 ∨ w = e.val.2) := by
      intro w
      rw [mkEdge_endpoints]
      have h2 := mkEdge_endpoints (φ.symm.map_rel_iff.mpr e.2.2) (φ.symm w)
      constructor
      · rintro (h | h)
        · have : φ.symm w = (mkEdge (φ.symm.map_rel_iff.mpr e.2.2)).val.1 := by rw [h, φ.symm_apply_apply]
          rcases h2.mp (Or.inl this) with h' | h'
          · exact Or.inl (φ.symm.injective h')
          · exact Or.inr (φ.symm.injective h')
        · have : φ.symm w = (mkEdge (φ.symm.map_rel_iff.mpr e.2.2)).val.2 := by rw [h, φ.symm_apply_apply]
          rcases h2.mp (Or.inr this) with h' | h'
          · exact Or.inl (φ.symm.injective h')
          · exact Or.inr (φ.symm.injective h')
      · rintro (rfl | rfl)
        · rcases h2.mpr (Or.inl rfl) with h' | h'
          · exact Or.inl (by rw [← h', φ.apply_symm_apply])
          · exact Or.inr (by rw [← h', φ.apply_symm_apply])
        · rcases h2.mpr (Or.inr rfl) with h' | h'
          · exact Or.inl (by rw [← h', φ.apply_symm_apply])
          · exact Or.inr (by rw [← h', φ.apply_symm_apply])
    set e' := mkEdge (φ.map_rel_iff.mpr (mkEdge (φ.symm.map_rel_iff.mpr e.2.2)).2.2)
    have hlt1 := e'.2.1
    have hlt2 := e.2.1
    rcases (h1 e'.val.1).mp (Or.inl rfl) with ha | ha <;>
      rcases (h1 e'.val.2).mp (Or.inr rfl) with hb | hb
    · exact absurd (ha.trans hb.symm) hlt1.ne
    · exact Prod.ext ha hb
    · exfalso; rw [ha, hb] at hlt1; exact not_lt_of_gt hlt2 hlt1
    · exact absurd (ha.trans hb.symm) hlt1.ne
  have hright : 𝔢                     eInv eMap := by
    intro e
    apply Subtype.ext
    simp only [eInv, eMap]
    set e' := mkEdge (φ.symm.map_rel_iff.mpr (mkEdge (φ.map_rel_iff.mpr e.2.2)).2.2)
    have h1 : ∀ w, (w = e'.val.1 ∨ w = e'.val.2) ↔ (w = e.val.1 ∨ w = e.val.2) := by
      intro w
      rw [mkEdge_endpoints]
      have h2 := mkEdge_endpoints (φ.map_rel_iff.mpr e.2.2) (φ w)
      constructor
      · rintro (h | h)
        · have : φ w = (mkEdge (φ.map_rel_iff.mpr e.2.2)).val.1 := by rw [h, φ.apply_symm_apply]
          rcases h2.mp (Or.inl this) with h' | h'
          · exact Or.inl (φ.injective h')
          · exact Or.inr (φ.injective h')
        · have : φ w = (mkEdge (φ.map_rel_iff.mpr e.2.2)).val.2 := by rw [h, φ.apply_symm_apply]
          rcases h2.mp (Or.inr this) with h' | h'
          · exact Or.inl (φ.injective h')
          · exact Or.inr (φ.injective h')
      · rintro (rfl | rfl)
        · rcases h2.mpr (Or.inl rfl) with h' | h'
          · exact Or.inl (by rw [← h', φ.symm_apply_apply])
          · exact Or.inr (by rw [← h', φ.symm_apply_apply])
        · rcases h2.mpr (Or.inr rfl) with h' | h'
          · exact Or.inl (by rw [← h', φ.symm_apply_apply])
          · exact Or.inr (by rw [← h', φ.symm_apply_apply])
    have hlt1 := e'.2.1
    have hlt2 := e.2.1
    rcases (h1 e'.val.1).mp (Or.inl rfl) with ha | ha <;>
      rcases (h1 e'.val.2).mp (Or.inr rfl) with hb | hb
    · exact absurd (ha.trans hb.symm) hlt1.ne
    · exact Prod.ext ha hb
    · exfalso; rw [ha, hb] at hlt1; exact not_lt_of_gt hlt2 hlt1
    · exact absurd (ha.trans hb.symm) hlt1.ne
  let eEquiv : Edge H ≃ Edge G := ⟨eMap, eInv, hleft, hright⟩
  have hinc : ∀ (v : Fin m) (e : Edge H),
      (v = e.val.1 ∨ v = e.val.2) ↔ (φ.symm v = (eEquiv e).val.1 ∨ φ.symm v = (eEquiv e).val.2) := by
    intro v e
    change (v = e.val.1 ∨ v = e.val.2) ↔
      (φ.symm v = (mkEdge (φ.symm.map_rel_iff.mpr e.2.2)).val.1 ∨
       φ.symm v = (mkEdge (φ.symm.map_rel_iff.mpr e.2.2)).val.2)
    rw [mkEdge_endpoints]
    simp [φ.symm.injective.eq_iff]
  have hflow_iff : ∀ x : Edge H → ZMod 2, IsFlow x ↔ IsFlow (x ∘ eEquiv.symm) := by
    intro x
    constructor
    · intro hx u
      have h1 := hx (φ u)
      have hsum : (∑ e : Edge G, if u = e.val.1 ∨ u = e.val.2 then (x ∘ eEquiv.symm) e else 0) =
          ∑ e : Edge H, if φ u = e.val.1 ∨ φ u = e.val.2 then x e else 0 := by
        refine 𝓧                 eEquiv.symm _ _ fun e => ?_
        have := hinc (φ u) (eEquiv.symm e)
        simp only [Equiv.apply_symm_apply, φ.symm_apply_apply] at this
        simp [this]
      rw [hsum]; exact h1
    · intro hx v
      have h1 := hx (φ.symm v)
      have hsum : (∑ e : Edge H, if v = e.val.1 ∨ v = e.val.2 then x e else 0) =
          ∑ e : Edge G, if φ.symm v = e.val.1 ∨ φ.symm v = e.val.2 then (x ∘ eEquiv.symm) e else 0 := by
        refine 𝓧                 eEquiv _ _ fun e => ?_
        simp [hinc v e]
      rw [hsum]; exact h1
  refine ⟨k, fun i e => b i (eEquiv e), ?_, ?_, ?_⟩
  · intro i
    rw [hflow_iff]
    have heq : ((fun e => b i (eEquiv e)) ∘ eEquiv.symm) = b i := by ext e; simp
    rw [heq]; exact hb_flow i
  · intro x hx
    obtain ⟨c, hc, huniq⟩ := hb_basis (x ∘ eEquiv.symm) ((hflow_iff x).mp hx)
    refine ⟨c, fun e => ?_, fun c' hc' => huniq c' fun e => ?_⟩
    · have := hc (eEquiv e); simpa using this
    · have := hc' (eEquiv.symm e); simpa using this
  · intro e
    exact hb_le2 (eEquiv e)

/-- Deleting a single edge `e₀` preserves `MacLane`. -/
lemma macLane_of_deleteEdge {n : ℕ} {G H : SimpleGraph (Fin n)} (e₀ : Edge G)
    (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ ¬ ((u = e₀.val.1 ∧ v = e₀.val.2) ∨ (u = e₀.val.2 ∧ v = e₀.val.1)))
    (hML : MacLane G) : MacLane H := by
  have hle : H ≤ G := fun u v huv => ((hH u v).mp huv).1
  let incl : Edge H → Edge G := fun e => ⟨e.1, e.2.1, hle e.2.2⟩
  have hincl_inj : 𝓇                  incl := fun _ _ h => Subtype.ext (congrArg (fun x : Edge G => x.val) h)
  have hincl_ne : ∀ e : Edge H, incl e ≠ e₀ := by
    intro e heq
    have hadj := (hH e.val.1 e.val.2).mp e.2.2
    have hval : e.val = e₀.val := congr_arg Subtype.val heq
    exact hadj.2 (Or.inl ⟨congr_arg Prod.fst hval, congr_arg Prod.snd hval⟩)
  have hmem_range : ∀ e : Edge G, e ≠ e₀ → ∃ e' : Edge H, incl e' = e := by
    intro e hne
    have hadj : H.Adj e.val.1 e.val.2 := by
      rw [hH]
      refine ⟨e.2.2, ?_⟩
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hne (Subtype.ext (Prod.ext h1 h2))
      · have hlt1 := e.2.1; have hlt2 := e₀.2.1; rw [h1, h2] at hlt1; exact not_lt_of_gt hlt2 hlt1
    exact ⟨⟨e.1, e.2.1, hadj⟩, rfl⟩
  -- Extend flow on H to flow on G with 0 on e₀
  let extFlow : (Edge H → ZMod 2) → (Edge G → ZMod 2) := fun x e =>
    if h : e = e₀ then 0 else x (Classical.choose (hmem_range e h))
  have hext_incl : ∀ x e, extFlow x (incl e) = x e := by
    intro x e
    simp only [extFlow, dif_neg (hincl_ne e)]
    congr 1; exact hincl_inj (Classical.choose_spec (hmem_range (incl e) (hincl_ne e)))
  have hext_e0 : ∀ x, extFlow x e₀ = 0 := fun x => dif_pos rfl
  have hext_flow : ∀ x : Edge H → ZMod 2, IsFlow x ↔ IsFlow (extFlow x) := by
    intro x
    have hsum : ∀ v : Fin n,
        (∑ e : Edge G, if v = e.val.1 ∨ v = e.val.2 then extFlow x e else 0) =
        ∑ e : Edge H, if v = e.val.1 ∨ v = e.val.2 then x e else 0 := by
      intro v
      have h1 : (∑ e : Edge G, if v = e.val.1 ∨ v = e.val.2 then extFlow x e else 0) =
          ∑ e ∈ 𝒞.erase           e₀, if v = e.val.1 ∨ v = e.val.2 then extFlow x e else 0 := by
        rw [← 𝒪                    _ _ (𝒜               e₀)]
        simp [hext_e0]
      rw [h1]
      symm
      refine 𝓐               incl (fun e _ => 𝒢.mpr                ⟨hincl_ne e, 𝒜               _⟩)
        (fun _ _ _ _ h => hincl_inj h) ?_ (fun e _ => by simp [incl, hext_incl])
      intro e he
      obtain ⟨e', he'⟩ := hmem_range e (𝒢.mp                he).1
      exact ⟨e', 𝒜               _, he'⟩
    exact forall_congr' fun v => by rw [hsum v]
  rcases hML with ⟨k, b, hb_flow, hb_basis, hb_le2⟩
  let S : Finset (Fin k) := 𝒞.filter           fun i => b i e₀ ≠ 0
  have hScard : S.card ≤ 2 := by
    simpa [S, 𝓌                       , 𝓓                   ] using hb_le2 e₀
  have h1z : ∀ z : ZMod 2, z ≠ 0 → z = 1 := fun z hz => by fin_cases z; exact absurd rfl hz; rfl
  interval_cases hs : S.card
  · -- Case 0: b i e₀ = 0 for all i
    have h0 : ∀ i, b i e₀ = 0 := fun i => by
      by_contra h
      have : i ∈ S := 𝒩.mpr                 ⟨𝒜               _, h⟩
      have := 𝕎.mpr               ⟨i, this⟩; omega
    refine ⟨k, fun i e => b i (incl e), ?_, ?_, ?_⟩
    · intro i
      rw [hext_flow]
      have heq : extFlow (fun e => b i (incl e)) = b i := by
        ext e; by_cases h : e = e₀
        · simp only [h, extFlow, ↓reduceDIte, h0 i]
        · obtain ⟨e', rfl⟩ := hmem_range e h; exact hext_incl (fun e => b i (incl e)) e'
      rw [heq]; exact hb_flow i
    · intro x hx
      obtain ⟨c, hc, huniq⟩ := hb_basis (extFlow x) ((hext_flow x).mp hx)
      refine ⟨c, fun e => ?_, fun c' hc' => huniq c' fun e => ?_⟩
      · have := hc (incl e); rwa [hext_incl] at this
      · by_cases h : e = e₀
        · rw [h, hext_e0]; simp [h0]
        · obtain ⟨e', rfl⟩ := hmem_range e h; rw [hext_incl]; exact hc' e'
    · intro e; exact hb_le2 (incl e)
  · -- Case 1: exactly one i₀ has b i₀ e₀ = 1; drop i₀!
    obtain ⟨i₀, hi₀S⟩ := 𝕒.mp                  hs
    have hi₀_mem : i₀ ∈ 𝒞.filter           fun i => b i e₀ ≠ 0 := by
      change i₀ ∈ S; rw [hi₀S]; exact 𝓷                         i₀
    have hi₀_val : b i₀ e₀ = 1 := h1z _ (𝒩.mp                 hi₀_mem).2
    have hother0 : ∀ i : Fin k, i ≠ i₀ → b i e₀ = 0 := fun i hne => by
      by_contra h
      have : i ∈ S := 𝒩.mpr                 ⟨𝒜               _, h⟩
      rw [hi₀S, 𝒹                   ] at this; exact hne this
    have hk_pos : 0 < k := Fin.pos i₀
    let idxEquiv : Fin (k - 1) ≃ {i : Fin k // i ≠ i₀} :=
      (𝓶                        (by simp [𝓲                         ])).symm
    let b' : Fin (k - 1) → Edge H → ZMod 2 := fun j e => b (idxEquiv j).val (incl e)
    refine ⟨k - 1, b', ?_, ?_, ?_⟩
    · intro j
      rw [hext_flow]
      have heq : extFlow (b' j) = b (idxEquiv j).val := by
        ext e; by_cases h : e = e₀
        · rw [h, hext_e0, hother0 _ (idxEquiv j).2]
        · obtain ⟨e', rfl⟩ := hmem_range e h; exact hext_incl _ e'
      rw [heq]; exact hb_flow _
    · intro x hx
      obtain ⟨c, hc, huniq⟩ := hb_basis (extFlow x) ((hext_flow x).mp hx)
      have hci0 : c i₀ = 0 := by
        have h0 := hc e₀
        rw [hext_e0, 𝒶                    i₀] at h0
        · simpa [hi₀_val] using h0.symm
        · intro i _ hne; simp [hother0 i hne]
        · intro h; exact absurd (𝒜               i₀) h
      refine ⟨fun j => c (idxEquiv j).val, fun e => ?_, fun c' hc' => ?_⟩
      · have he := hc (incl e)
        rw [hext_incl] at he
        rw [he, ← 𝒪                    _ _ (𝒜               i₀), hci0, zero_mul, zero_add]
        symm
        refine 𝓐               (fun j => (idxEquiv j).val)
          (fun j _ => 𝒢.mpr                ⟨(idxEquiv j).2, 𝒜               _⟩)
          (fun j₁ _ j₂ _ h => idxEquiv.injective (Subtype.ext h))
          (fun i hi => ⟨idxEquiv.symm ⟨i, (𝒢.mp                hi).1⟩, 𝒜               _, by simp⟩)
          (fun j _ => rfl)
      · let cFull : Fin k → ZMod 2 := fun i => if h : i = i₀ then 0 else c' (idxEquiv.symm ⟨i, h⟩)
        have hcFull : cFull = c := huniq cFull fun e => by
          by_cases he : e = e₀
          · rw [he, hext_e0, 𝒶                    i₀]
            · simp [cFull]
            · intro i _ hne; simp [hother0 i hne]
            · intro h; exact absurd (𝒜               i₀) h
          · obtain ⟨e', rfl⟩ := hmem_range e he
            rw [hext_incl, hc' e']
            rw [← 𝒪                    _ _ (𝒜               i₀)]
            simp only [cFull, ↓reduceDIte, zero_mul, zero_add]
            refine 𝓐               (fun j => (idxEquiv j).val)
              (fun j _ => 𝒢.mpr                ⟨(idxEquiv j).2, 𝒜               _⟩)
              (fun j₁ _ j₂ _ h => idxEquiv.injective (Subtype.ext h))
              (fun i hi => ⟨idxEquiv.symm ⟨i, (𝒢.mp                hi).1⟩, 𝒜               _, by simp⟩)
              (fun j _ => ?_)
            simp only [b', dif_neg (idxEquiv j).2, Subtype.coe_eta, Equiv.symm_apply_apply]
        ext j
        have := congr_fun hcFull (idxEquiv j).val
        simpa [cFull, dif_neg (idxEquiv j).2] using this
    · intro e
      have hcard : 𝔞        {j : Fin (k - 1) // b' j e ≠ 0} ≤ 𝔞        {i : Fin k // b i (incl e) ≠ 0} := by
        simp only [𝓌                       ]
        exact 𝓅                           
          (fun j => ⟨(idxEquiv j.1).1, j.2⟩)
          (fun _ _ h => Subtype.ext (idxEquiv.injective (Subtype.ext (congrArg (fun z : {i : Fin k // b i (incl e) ≠ 0} => z.val) h))))
      exact hcard.trans (hb_le2 (incl e))
  · -- Case 2: exactly two i₁ ≠ i₂ have b i₁ e₀ = b i₂ e₀ = 1; merge {i₁, i₂} into i₁ + i₂!
    obtain ⟨i₁, i₂, hi₁₂, hS12⟩ := 𝕐.mp                  hs
    have hi₁_memS : i₁ ∈ 𝒞.filter           fun i => b i e₀ ≠ 0 := by
      change i₁ ∈ S; rw [hS12]; exact 𝕆                      i₁ {i₂}
    have hi₂_memS : i₂ ∈ 𝒞.filter           fun i => b i e₀ ≠ 0 := by
      change i₂ ∈ S; rw [hS12]; exact 𝕊                        (𝓷                         i₂)
    have hi₁_val : b i₁ e₀ = 1 := h1z _ (𝒩.mp                 hi₁_memS).2
    have hi₂_val : b i₂ e₀ = 1 := h1z _ (𝒩.mp                 hi₂_memS).2
    have hother0 : ∀ i : Fin k, i ≠ i₁ → i ≠ i₂ → b i e₀ = 0 := fun i h1 h2 => by
      by_contra h
      have : i ∈ S := 𝒩.mpr                 ⟨𝒜               _, h⟩
      rw [hS12, 𝓃                , 𝒹                   ] at this
      rcases this with rfl | rfl
      · exact h1 rfl
      · exact h2 rfl
    have hk_pos : 0 < k := Fin.pos i₂
    let idxEquiv : Fin (k - 1) ≃ {i : Fin k // i ≠ i₂} :=
      (𝓶                        (by simp [𝓲                         ])).symm
    let b' : Fin (k - 1) → Edge H → ZMod 2 := fun j e =>
      if (idxEquiv j).val = i₁ then b i₁ (incl e) + b i₂ (incl e)
      else b (idxEquiv j).val (incl e)
    refine ⟨k - 1, b', ?_, ?_, ?_⟩
    · intro j
      rw [hext_flow]
      by_cases hj : (idxEquiv j).val = i₁
      · have heq : extFlow (b' j) = b i₁ + b i₂ := by
          ext e; by_cases h : e = e₀
          · rw [h, hext_e0, Pi.add_apply, hi₁_val, hi₂_val]; decide
          · obtain ⟨e', rfl⟩ := hmem_range e h; rw [hext_incl]; simp [b', hj]
        rw [heq, ← mem_cycleSpace_iff]
        exact Submodule.add_mem _ (mem_cycleSpace_iff.mpr (hb_flow i₁)) (mem_cycleSpace_iff.mpr (hb_flow i₂))
      · have heq : extFlow (b' j) = b (idxEquiv j).val := by
          ext e; by_cases h : e = e₀
          · rw [h, hext_e0, hother0 _ hj (idxEquiv j).2]
          · obtain ⟨e', rfl⟩ := hmem_range e h; rw [hext_incl]; simp [b', hj]
        rw [heq]; exact hb_flow _
    · intro x hx
      obtain ⟨c, hc, huniq⟩ := hb_basis (extFlow x) ((hext_flow x).mp hx)
      have hc12 : c i₁ = c i₂ := by
        have h0 := hc e₀
        rw [hext_e0] at h0
        have hsum : (∑ i : Fin k, c i * b i e₀) = c i₁ + c i₂ := by
          have hsub : (∑ i : Fin k, c i * b i e₀) = ∑ i ∈ ({i₁, i₂} : Finset (Fin k)), c i * b i e₀ := by
            symm
            refine 𝓘                 (𝓦                  _) fun i _ hi => ?_
            simp only [𝓃                , 𝒹                   , not_or] at hi
            simp [hother0 i hi.1 hi.2]
          rw [hsub, 𝓜               hi₁₂, hi₁_val, hi₂_val, mul_one, mul_one]
        rw [hsum] at h0
        exact zmod2_eq_of_add_eq_zero h0.symm
      refine ⟨fun j => c (idxEquiv j).val, fun e => ?_, fun c' hc' => ?_⟩
      · have he := hc (incl e)
        rw [hext_incl] at he
        rw [he, ← 𝒪                    _ _ (𝒜               i₂)]
        have hi₁_mem : i₁ ∈ 𝒞.erase           i₂ := 𝒢.mpr                ⟨hi₁₂, 𝒜               _⟩
        rw [← 𝒪                    _ _ hi₁_mem]
        have hsum_eq : (∑ j : Fin (k - 1), c (idxEquiv j).val * b' j e) =
            ∑ i ∈ 𝒞.erase           i₂, c i * (if i = i₁ then b i₁ (incl e) + b i₂ (incl e) else b i (incl e)) := by
          refine 𝓐               (fun j => (idxEquiv j).val)
            (fun j _ => 𝒢.mpr                ⟨(idxEquiv j).2, 𝒜               _⟩)
            (fun j₁ _ j₂ _ h => idxEquiv.injective (Subtype.ext h))
            (fun i hi => ⟨idxEquiv.symm ⟨i, (𝒢.mp                hi).1⟩, 𝒜               _, by simp⟩)
            (fun j _ => rfl)
        rw [hsum_eq, ← 𝒪                    _ _ hi₁_mem]
        simp only [↓reduceIte]
        have hrest : ∑ i ∈ (𝒞.erase           i₂).erase i₁,
            c i * (if i = i₁ then b i₁ (incl e) + b i₂ (incl e) else b i (incl e)) =
            ∑ i ∈ (𝒞.erase           i₂).erase i₁, c i * b i (incl e) :=
          𝒳                rfl fun i hi => by simp [(𝒢.mp                hi).1]
        rw [hrest, hc12]; ring
      · let cFull : Fin k → ZMod 2 := fun i =>
          if h : i = i₂ then c' (idxEquiv.symm ⟨i₁, hi₁₂⟩) else c' (idxEquiv.symm ⟨i, h⟩)
        have hcFull : cFull = c := huniq cFull fun e => by
          by_cases he : e = e₀
          · rw [he, hext_e0]
            have hsub : (∑ i : Fin k, cFull i * b i e₀) = ∑ i ∈ ({i₁, i₂} : Finset (Fin k)), cFull i * b i e₀ := by
              symm
              refine 𝓘                 (𝓦                  _) fun i _ hi => ?_
              simp only [𝓃                , 𝒹                   , not_or] at hi
              simp [hother0 i hi.1 hi.2]
            rw [hsub, 𝓜               hi₁₂, hi₁_val, hi₂_val, mul_one, mul_one]
            simp only [cFull, dif_pos rfl, dif_neg hi₁₂]
            have h2z : (2 : ZMod 2) = 0 := rfl
            calc (0 : ZMod 2) = 2 * c' (idxEquiv.symm ⟨i₁, hi₁₂⟩) := by rw [h2z, zero_mul]
              _ = _ := by ring
          · obtain ⟨e', rfl⟩ := hmem_range e he
            rw [hext_incl, hc' e']
            rw [← 𝒪                    _ _ (𝒜               i₂)]
            have hi₁_mem : i₁ ∈ 𝒞.erase           i₂ := 𝒢.mpr                ⟨hi₁₂, 𝒜               _⟩
            rw [← 𝒪                    _ _ hi₁_mem]
            have hsum_eq : (∑ j : Fin (k - 1), c' j * b' j e') =
                ∑ i ∈ 𝒞.erase           i₂,
                  cFull i * (if i = i₁ then b i₁ (incl e') + b i₂ (incl e') else b i (incl e')) := by
              refine 𝓐               (fun j => (idxEquiv j).val)
                (fun j _ => 𝒢.mpr                ⟨(idxEquiv j).2, 𝒜               _⟩)
                (fun j₁ _ j₂ _ h => idxEquiv.injective (Subtype.ext h))
                (fun i hi => ⟨idxEquiv.symm ⟨i, (𝒢.mp                hi).1⟩, 𝒜               _, by simp⟩)
                (fun j _ => ?_)
              simp only [b', cFull, dif_neg (idxEquiv j).2, Subtype.coe_eta, Equiv.symm_apply_apply]
            rw [hsum_eq, ← 𝒪                    _ _ hi₁_mem]
            simp only [↓reduceIte]
            have hrest : ∑ i ∈ (𝒞.erase           i₂).erase i₁,
                cFull i * (if i = i₁ then b i₁ (incl e') + b i₂ (incl e') else b i (incl e')) =
                ∑ i ∈ (𝒞.erase           i₂).erase i₁, cFull i * b i (incl e') :=
              𝒳                rfl fun i hi => by simp [(𝒢.mp                hi).1]
            rw [hrest]
            have hcf : cFull i₂ = cFull i₁ := by simp [cFull, dif_neg hi₁₂]
            rw [hcf]; ring
        ext j
        have := congr_fun hcFull (idxEquiv j).val
        simpa [cFull, dif_neg (idxEquiv j).2] using this
    · -- Every edge e ∈ Edge H appears in ≤ 2 of b'
      intro e
      simp only [𝓌                       , 𝓓                   ]
      have hG2 : (𝒞.filter           fun i : Fin k => b i (incl e) ≠ 0).card ≤ 2 := by
        simpa [𝓌                       , 𝓓                   ] using hb_le2 (incl e)
      -- Split into j with idxEquiv j = i₁ vs ≠ i₁
      let j₁ : Fin (k - 1) := idxEquiv.symm ⟨i₁, hi₁₂⟩
      have hj₁_eq : (idxEquiv j₁).val = i₁ := by simp [j₁]
      have hcount_other : (𝒞.filter           fun j : Fin (k - 1) => j ≠ j₁ ∧ b' j e ≠ 0).card =
          (𝒞.filter           fun i : Fin k => i ≠ i₁ ∧ i ≠ i₂ ∧ b i (incl e) ≠ 0).card := by
        refine 𝔔               (fun j _ => (idxEquiv j).val) ?_ ?_ ?_
        · intro j hj
          simp only [𝒩                , 𝒜              , true_and] at hj ⊢
          have hjne : (idxEquiv j).val ≠ i₁ := fun h => hj.1 (by
            apply idxEquiv.injective; exact Subtype.ext (h.trans hj₁_eq.symm))
          refine ⟨hjne, (idxEquiv j).2, ?_⟩
          simpa [b', hjne] using hj.2
        · intro j₁' _ j₂' _ h; exact idxEquiv.injective (Subtype.ext h)
        · intro i hi
          simp only [𝒩                , 𝒜              , true_and] at hi
          refine ⟨idxEquiv.symm ⟨i, hi.2.1⟩, ?_, by simp⟩
          simp only [𝒩                , 𝒜              , true_and]
          refine ⟨fun h => hi.1 (by simpa [j₁] using congr_arg (fun z => (idxEquiv z).val) h), ?_⟩
          simpa [b', hi.1] using hi.2.2
      have hsplit_H : (𝒞.filter           fun j : Fin (k - 1) => b' j e ≠ 0).card =
          (if b i₁ (incl e) + b i₂ (incl e) ≠ 0 then 1 else 0) +
            (𝒞.filter           fun j : Fin (k - 1) => j ≠ j₁ ∧ b' j e ≠ 0).card := by
        rw [𝓉                 , ← 𝒪                    _ _ (𝒜               j₁)]
        simp only [b', hj₁_eq, ↓reduceIte]
        congr 1
        have hflt : (𝒞.filter           fun j : Fin (k - 1) => j ≠ j₁ ∧ b' j e ≠ 0) =
            (𝒞.erase           j₁).filter (fun j => b' j e ≠ 0) := by
          ext x; simp only [𝒩                , 𝒜              , true_and, 𝒢               ]; tauto
        rw [hflt, 𝓉                 ]
      have hsplit_G : (𝒞.filter           fun i : Fin k => b i (incl e) ≠ 0).card =
          (if b i₁ (incl e) ≠ 0 then 1 else 0) + (if b i₂ (incl e) ≠ 0 then 1 else 0) +
            (𝒞.filter           fun i : Fin k => i ≠ i₁ ∧ i ≠ i₂ ∧ b i (incl e) ≠ 0).card := by
        rw [𝓉                 , ← 𝒪                    _ _ (𝒜               i₁),
          ← 𝒪                    _ _ (𝒢.mpr                ⟨hi₁₂.symm, 𝒜               _⟩)]
        rw [← add_assoc]
        congr 1
        have : (𝒞.filter           fun i : Fin k => i ≠ i₁ ∧ i ≠ i₂ ∧ b i (incl e) ≠ 0) =
            ((𝒞.erase           i₁).erase i₂).filter (fun i => b i (incl e) ≠ 0) := by
          ext i; simp only [𝒩                , 𝒜              , true_and, 𝒢               ]; tauto
        rw [this, 𝓉                 ]
      rw [hsplit_H, hcount_other]
      have h12_le : (if b i₁ (incl e) + b i₂ (incl e) ≠ 0 then (1 : ℕ) else 0) ≤
          (if b i₁ (incl e) ≠ 0 then 1 else 0) + (if b i₂ (incl e) ≠ 0 then 1 else 0) :=
        zmod2_ind_add_le _ _
      omega

/-- Any subgraph `H ≤ G` inherits `MacLane`. -/
lemma macLane_of_le {n : ℕ} {H G : SimpleGraph (Fin n)} (hle : H ≤ G) (hML : MacLane G) :
    MacLane H := by
  -- Induction on |Edge G| - |Edge H|
  have hcard_le : 𝒰            (Edge H) ≤ 𝒰            (Edge G) :=
    𝓅                            (fun e : Edge H => (⟨e.1, e.2.1, hle e.2.2⟩ : Edge G))
      (fun _ _ h => Subtype.ext (congrArg (fun x : Edge G => x.val) h))
  generalize hd : 𝒰            (Edge G) - 𝒰            (Edge H) = d
  induction d generalizing G with
  | zero =>
    have hEq : H = G := by
      ext u v; constructor
      · exact fun h => hle h
      · intro huv
        by_contra hnot
        have hlt : 𝒰            (Edge H) < 𝒰            (Edge G) := by
          let f : Edge H → Edge G := fun e => ⟨e.1, e.2.1, hle e.2.2⟩
          have hinj : 𝓇                  f := fun _ _ h => Subtype.ext (congrArg (fun x : Edge G => x.val) h)
          have hnot_surj : ¬ 𝓚                   f := fun hs => by
            obtain ⟨e', he'⟩ := hs (mkEdge huv)
            have hval : e'.1 = (mkEdge huv).1 := congr_arg Subtype.val he'
            have hadj : H.Adj (mkEdge huv).val.1 (mkEdge huv).val.2 := hval ▸ e'.2.2
            unfold mkEdge at hadj
            split_ifs at hadj
            · exact hnot hadj
            · exact hnot hadj.symm
          exact 𝔦                                           f hinj hnot_surj
        omega
    exact hEq ▸ hML
  | succ d ih =>
    -- Pick an edge e₀ in G not in H
    have hex : ∃ e₀ : Edge G, ¬ H.Adj e₀.val.1 e₀.val.2 := by
      by_contra hall; push Not at hall
      have hge : G ≤ H := fun u v huv => by
        have := hall (mkEdge huv)
        unfold mkEdge at this
        split_ifs at this
        · exact this
        · exact this.symm
      have hEq : H = G := le_antisymm hle hge
      subst hEq; omega
    rcases hex with ⟨e₀, he₀⟩
    let G' : SimpleGraph (Fin n) :=
      { Adj := fun u v => G.Adj u v ∧ ¬ ((u = e₀.val.1 ∧ v = e₀.val.2) ∨ (u = e₀.val.2 ∧ v = e₀.val.1))
        symm := ⟨fun _ _ h => ⟨h.1.symm, by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact h.2 (by tauto)⟩⟩
        loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
    have hML' : MacLane G' := macLane_of_deleteEdge e₀ (fun _ _ => Iff.rfl) hML
    have hle' : H ≤ G' := fun u v huv => ⟨hle huv, by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact he₀ huv
      · exact he₀ huv.symm⟩
    have hcard_G' : 𝒰            (Edge G') + 1 = 𝒰            (Edge G) := by
      let incl : Edge G' → Edge G := fun e => ⟨e.1, e.2.1, e.2.2.1⟩
      have hinj : 𝓇                  incl := fun _ _ h => Subtype.ext (congrArg (fun x : Edge G => x.val) h)
      have hbij : 𝒰            (Edge G') = (𝒞.erase           e₀).card := by
        refine 𝔔               (fun e _ => incl e) ?_ (fun _ _ _ _ h => hinj h) ?_
        · intro e _
          refine 𝒢.mpr                ⟨fun heq => e.2.2.2 (Or.inl ⟨congr_arg (Prod.fst ∘ Subtype.val) heq,
            congr_arg (Prod.snd ∘ Subtype.val) heq⟩), 𝒜               _⟩
        · intro e he
          have hne := (𝒢.mp                he).1
          have hadj : G'.Adj e.val.1 e.val.2 := ⟨e.2.2, by
            rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact hne (Subtype.ext (Prod.ext h1 h2))
            · have := e.2.1; have := e₀.2.1; rw [h1, h2] at *; exact not_lt_of_gt ‹_› ‹_›⟩
          exact ⟨⟨e.1, e.2.1, hadj⟩, 𝒜               _, rfl⟩
      rw [hbij, 𝕏                        (𝒜               e₀), 𝕍               ]
      exact Nat.sub_add_cancel (𝔥.mpr                    ⟨e₀⟩)
    have hcard_le' : 𝒰            (Edge H) ≤ 𝒰            (Edge G') :=
      𝓅                            (fun e : Edge H => (⟨e.1, e.2.1, hle' e.2.2⟩ : Edge G'))
        (fun _ _ h => Subtype.ext (congrArg (fun x : Edge G' => x.val) h))
    exact ih hle' hML' hcard_le' (by omega)

/-- Deleting an isolated vertex preserves `MacLane`. -/
lemma macLane_of_deleteIsolated {n : ℕ} {G : SimpleGraph (Fin (n + 1))} {v₀ : Fin (n + 1)}
    (hiso : ∀ w, ¬ G.Adj v₀ w) (hML : MacLane G) :
    MacLane (G.comap v₀.succAbove) := by
  let H := G.comap v₀.succAbove
  let eMap : Edge H → Edge G := fun e =>
    ⟨(v₀.succAbove e.val.1, v₀.succAbove e.val.2), v₀.succAbove_lt_succAbove_iff.mpr e.2.1, e.2.2⟩
  have hinj : 𝓇                  eMap := fun e₁ e₂ h => Subtype.ext (Prod.ext
    (v₀.succAbove_right_injective (congr_arg (Prod.fst ∘ Subtype.val) h))
    (v₀.succAbove_right_injective (congr_arg (Prod.snd ∘ Subtype.val) h)))
  have hsurj : 𝓚                   eMap := fun e => by
    have hne1 : e.val.1 ≠ v₀ := fun h => hiso e.val.2 (h ▸ e.2.2)
    have hne2 : e.val.2 ≠ v₀ := fun h => hiso e.val.1 (h ▸ e.2.2.symm)
    obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq hne1
    obtain ⟨w, hw⟩ := Fin.exists_succAbove_eq hne2
    have hlt : u < w := v₀.succAbove_lt_succAbove_iff.mp (by rw [hu, hw]; exact e.2.1)
    have hadj : H.Adj u w := by
      show G.Adj (v₀.succAbove u) (v₀.succAbove w)
      rw [hu, hw]; exact e.2.2
    exact ⟨⟨(u, w), hlt, hadj⟩, Subtype.ext (Prod.ext hu hw)⟩
  let eEquiv : Edge H ≃ Edge G := Equiv.ofBijective eMap ⟨hinj, hsurj⟩
  have hflow_iff : ∀ x : Edge H → ZMod 2, IsFlow x ↔ IsFlow (x ∘ eEquiv.symm) := by
    intro x
    constructor
    · intro hx w
      by_cases hw : w = v₀
      · rw [hw]
        refine 𝒸                  fun e _ => ?_
        have h1 : v₀ ≠ e.val.1 := fun h => hiso e.val.2 (h ▸ e.2.2)
        have h2 : v₀ ≠ e.val.2 := fun h => hiso e.val.1 (h ▸ e.2.2.symm)
        simp [h1, h2]
      · obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hw
        have hsum : (∑ e : Edge G, if v₀.succAbove u = e.val.1 ∨ v₀.succAbove u = e.val.2 then (x ∘ eEquiv.symm) e else 0) =
            ∑ e : Edge H, if u = e.val.1 ∨ u = e.val.2 then x e else 0 := by
          refine 𝓧                 eEquiv.symm _ _ fun e => ?_
          have h1 : (v₀.succAbove u = e.val.1 ∨ v₀.succAbove u = e.val.2) ↔
              (u = (eEquiv.symm e).val.1 ∨ u = (eEquiv.symm e).val.2) := by
            conv_lhs => rw [← eEquiv.apply_symm_apply e]
            change (v₀.succAbove u = v₀.succAbove (eEquiv.symm e).val.1 ∨
              v₀.succAbove u = v₀.succAbove (eEquiv.symm e).val.2) ↔ _
            simp [v₀.succAbove_right_injective.eq_iff]
          simp [h1]
        rw [hsum]; exact hx u
    · intro hx u
      have h1 := hx (v₀.succAbove u)
      have hsum : (∑ e : Edge H, if u = e.val.1 ∨ u = e.val.2 then x e else 0) =
          ∑ e : Edge G, if v₀.succAbove u = e.val.1 ∨ v₀.succAbove u = e.val.2 then (x ∘ eEquiv.symm) e else 0 := by
        refine 𝓧                 eEquiv _ _ fun e => ?_
        have h2 : (u = e.val.1 ∨ u = e.val.2) ↔
            (v₀.succAbove u = (eEquiv e).val.1 ∨ v₀.succAbove u = (eEquiv e).val.2) := by
          change _ ↔ (v₀.succAbove u = v₀.succAbove e.val.1 ∨ v₀.succAbove u = v₀.succAbove e.val.2)
          simp [v₀.succAbove_right_injective.eq_iff]
        simp [h2]
      rw [hsum]; exact h1
  rcases hML with ⟨k, b, hb_flow, hb_basis, hb_le2⟩
  refine ⟨k, fun i e => b i (eEquiv e), ?_, ?_, fun e => hb_le2 (eEquiv e)⟩
  · intro i
    rw [hflow_iff]
    have : ((fun e => b i (eEquiv e)) ∘ eEquiv.symm) = b i := by ext e; simp
    rw [this]; exact hb_flow i
  · intro x hx
    obtain ⟨c, hc, huniq⟩ := hb_basis (x ∘ eEquiv.symm) ((hflow_iff x).mp hx)
    refine ⟨c, fun e => by simpa using hc (eEquiv e), fun c' hc' => huniq c' fun e => by simpa using hc' (eEquiv.symm e)⟩

/-- Suppressing a degree-2 vertex `v₀` with non-adjacent neighbors `u₁ ≠ u₂` preserves `MacLane`. -/
lemma macLane_of_suppressDeg2 {n : ℕ} {G : SimpleGraph (Fin (n + 1))} {v₀ u₁ u₂ : Fin (n + 1)}
    (hu₁₂ : u₁ ≠ u₂) (hnot_adj : ¬ G.Adj u₁ u₂)
    (hdeg2 : ∀ w, G.Adj v₀ w ↔ w = u₁ ∨ w = u₂) (hML : MacLane G) :
    let H : SimpleGraph (Fin n) :=
      { Adj := fun a b =>
          G.Adj (v₀.succAbove a) (v₀.succAbove b) ∨
            (v₀.succAbove a = u₁ ∧ v₀.succAbove b = u₂) ∨
            (v₀.succAbove a = u₂ ∧ v₀.succAbove b = u₁)
        symm := ⟨fun _ _ h => by rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inl h.symm; exact Or.inr (Or.inr ⟨h2, h1⟩); exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
        loopless := ⟨fun a h => by rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩; exact G.loopless.irrefl _ h; exact hu₁₂ (h1.symm.trans h2); exact hu₁₂ (h2.symm.trans h1)⟩ }
    MacLane H := by
  intro H
  have hu₁_ne : u₁ ≠ v₀ := fun h => G.loopless.irrefl v₀ ((hdeg2 u₁).mpr (Or.inl rfl) |> fun ha => h ▸ ha)
  have hu₂_ne : u₂ ≠ v₀ := fun h => G.loopless.irrefl v₀ ((hdeg2 u₂).mpr (Or.inr rfl) |> fun ha => h ▸ ha)
  obtain ⟨a₁, ha₁⟩ := Fin.exists_succAbove_eq hu₁_ne
  obtain ⟨a₂, ha₂⟩ := Fin.exists_succAbove_eq hu₂_ne
  have ha₁₂ : a₁ ≠ a₂ := fun h => hu₁₂ (ha₁.symm.trans (by rw [h, ha₂]))
  have h1 : G.Adj v₀ u₁ := (hdeg2 u₁).mpr (Or.inl rfl)
  have h2 : G.Adj v₀ u₂ := (hdeg2 u₂).mpr (Or.inr rfl)
  let e₁ : Edge G := mkEdge h1
  let e₂ : Edge G := mkEdge h2
  have he₁₂ : e₁ ≠ e₂ := by
    intro heq
    have hval := congr_arg Subtype.val heq
    have := (mkEdge_endpoints h2 u₁).mp (hval ▸ (mkEdge_endpoints h1 u₁).mpr (Or.inr rfl))
    rcases this with h | h
    · exact hu₁_ne h
    · exact hu₁₂ h
  have hnew_adj : H.Adj a₁ a₂ := Or.inr (Or.inl ⟨ha₁, ha₂⟩)
  let eNew : Edge H := mkEdge hnew_adj
  -- Map each edge of H other than eNew to the corresponding edge of G, and eNew to e₁!
  have hH_other : ∀ e : Edge H, e ≠ eNew → G.Adj (v₀.succAbove e.val.1) (v₀.succAbove e.val.2) := by
    intro e hne
    rcases e.2.2 with h | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact h
    · exfalso
      have hx1 : e.val.1 = a₁ := v₀.succAbove_right_injective (h1'.trans ha₁.symm)
      have hx2 : e.val.2 = a₂ := v₀.succAbove_right_injective (h2'.trans ha₂.symm)
      apply hne; apply Subtype.ext
      have hlt : a₁ < a₂ := hx1 ▸ hx2 ▸ e.2.1
      simp only [eNew, mkEdge, dif_pos hlt]
      exact Prod.ext hx1 hx2
    · exfalso
      have hx1 : e.val.1 = a₂ := v₀.succAbove_right_injective (h1'.trans ha₂.symm)
      have hx2 : e.val.2 = a₁ := v₀.succAbove_right_injective (h2'.trans ha₁.symm)
      apply hne; apply Subtype.ext
      have hlt : a₂ < a₁ := hx1 ▸ hx2 ▸ e.2.1
      simp only [eNew, mkEdge, dif_neg (not_lt_of_gt hlt)]
      exact Prod.ext hx1 hx2
  let toG : Edge H → Edge G := fun e =>
    if h : e = eNew then e₁
    else ⟨(v₀.succAbove e.val.1, v₀.succAbove e.val.2), v₀.succAbove_lt_succAbove_iff.mpr e.2.1, hH_other e h⟩
  -- For any flow x on G, x e₁ = x e₂!
  have hflow_e12 : ∀ x : Edge G → ZMod 2, IsFlow x → x e₁ = x e₂ := by
    intro x hx
    have hv0 := hx v₀
    have hsub : (∑ e : Edge G, if v₀ = e.val.1 ∨ v₀ = e.val.2 then x e else 0) = x e₁ + x e₂ := by
      have h1' : (∑ e : Edge G, if v₀ = e.val.1 ∨ v₀ = e.val.2 then x e else 0) =
          ∑ e ∈ ({e₁, e₂} : Finset (Edge G)), if v₀ = e.val.1 ∨ v₀ = e.val.2 then x e else 0 := by
        symm
        refine 𝓘                 (𝓦                  _) fun e _ he => ?_
        simp only [𝓃                , 𝒹                   , not_or] at he
        split_ifs with hinc
        · exfalso
          rcases hinc with h | h
          · have hadj : G.Adj v₀ e.val.2 := h ▸ e.2.2
            rcases (hdeg2 e.val.2).mp hadj with h' | h'
            · exact he.1 (Subtype.ext (by
                have hlt := e.2.1; rw [← h, h'] at hlt
                simp only [e₁, mkEdge, dif_pos hlt]; exact Prod.ext h.symm h'))
            · exact he.2 (Subtype.ext (by
                have hlt := e.2.1; rw [← h, h'] at hlt
                simp only [e₂, mkEdge, dif_pos hlt]; exact Prod.ext h.symm h'))
          · have hadj : G.Adj v₀ e.val.1 := h ▸ e.2.2.symm
            rcases (hdeg2 e.val.1).mp hadj with h' | h'
            · exact he.1 (Subtype.ext (by
                have hlt := e.2.1; rw [← h, h'] at hlt
                simp only [e₁, mkEdge, dif_neg (not_lt_of_gt hlt)]; exact Prod.ext h' h.symm))
            · exact he.2 (Subtype.ext (by
                have hlt := e.2.1; rw [← h, h'] at hlt
                simp only [e₂, mkEdge, dif_neg (not_lt_of_gt hlt)]; exact Prod.ext h' h.symm))
        · rfl
      rw [h1', 𝓜               he₁₂]
      simp [e₁, e₂, mkEdge_endpoints]
    rw [hsub] at hv0
    exact zmod2_eq_of_add_eq_zero hv0
  -- Inverse map: flow on H ↔ flow on G via pulling back / lifting
  let toHFlow : (Edge G → ZMod 2) → (Edge H → ZMod 2) := fun x e => x (toG e)
  have hG_other : ∀ e : Edge G, e ≠ e₁ → e ≠ e₂ → ∃ e' : Edge H, e' ≠ eNew ∧ toG e' = e := by
    intro e hne1 hne2
    have h1' : e.val.1 ≠ v₀ := fun h => by
      rcases (hdeg2 e.val.2).mp (h ▸ e.2.2) with h' | h'
      · exact hne1 (Subtype.ext (by
          have hlt := e.2.1; rw [h, h'] at hlt
          simp only [e₁, mkEdge, dif_pos hlt]; exact Prod.ext h h'))
      · exact hne2 (Subtype.ext (by
          have hlt := e.2.1; rw [h, h'] at hlt
          simp only [e₂, mkEdge, dif_pos hlt]; exact Prod.ext h h'))
    have h2' : e.val.2 ≠ v₀ := fun h => by
      rcases (hdeg2 e.val.1).mp (h ▸ e.2.2.symm) with h' | h'
      · exact hne1 (Subtype.ext (by
          have hlt := e.2.1; rw [h, h'] at hlt
          simp only [e₁, mkEdge, dif_neg (not_lt_of_gt hlt)]; exact Prod.ext h' h))
      · exact hne2 (Subtype.ext (by
          have hlt := e.2.1; rw [h, h'] at hlt
          simp only [e₂, mkEdge, dif_neg (not_lt_of_gt hlt)]; exact Prod.ext h' h))
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq h1'
    obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq h2'
    have hab : a < b := v₀.succAbove_lt_succAbove_iff.mp (ha.symm ▸ hb.symm ▸ e.2.1)
    have hadjH : H.Adj a b := Or.inl (ha.symm ▸ hb.symm ▸ e.2.2)
    let e' : Edge H := ⟨(a, b), hab, hadjH⟩
    have hneNew : e' ≠ eNew := fun heq => by
      have hpair : (a = a₁ ∧ b = a₂) ∨ (a = a₂ ∧ b = a₁) := by
        have hval := congr_arg Subtype.val heq
        simp only [e', eNew, mkEdge] at hval
        split_ifs at hval
        · exact Or.inl ⟨congr_arg Prod.fst hval, congr_arg Prod.snd hval⟩
        · exact Or.inr ⟨congr_arg Prod.fst hval, congr_arg Prod.snd hval⟩
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot_adj (ha₁ ▸ ha₂ ▸ ha.symm ▸ hb.symm ▸ e.2.2)
      · exact hnot_adj (ha₁ ▸ ha₂ ▸ ha.symm ▸ hb.symm ▸ e.2.2).symm
    refine ⟨e', hneNew, ?_⟩
    simp only [toG, dif_neg hneNew, e']
    exact Subtype.ext (Prod.ext ha hb)
  have htoG_inj : 𝓇                  toG := by
    intro f₁ f₂ heq
    by_cases h1' : f₁ = eNew <;> by_cases h2' : f₂ = eNew
    · exact h1'.trans h2'.symm
    · exfalso
      simp only [toG, dif_pos h1', dif_neg h2'] at heq
      have hmem : v₀ = e₁.val.1 ∨ v₀ = e₁.val.2 := (mkEdge_endpoints h1 v₀).mpr (Or.inl rfl)
      rw [heq] at hmem
      rcases hmem with hm | hm
      · exact v₀.succAbove_ne f₂.val.1 hm.symm
      · exact v₀.succAbove_ne f₂.val.2 hm.symm
    · exfalso
      simp only [toG, dif_neg h1', dif_pos h2'] at heq
      have hmem : v₀ = e₁.val.1 ∨ v₀ = e₁.val.2 := (mkEdge_endpoints h1 v₀).mpr (Or.inl rfl)
      rw [← heq] at hmem
      rcases hmem with hm | hm
      · exact v₀.succAbove_ne f₁.val.1 hm.symm
      · exact v₀.succAbove_ne f₁.val.2 hm.symm
    · simp only [toG, dif_neg h1', dif_neg h2'] at heq
      exact Subtype.ext (Prod.ext
        (v₀.succAbove_right_injective (congr_arg (Prod.fst ∘ Subtype.val) heq))
        (v₀.succAbove_right_injective (congr_arg (Prod.snd ∘ Subtype.val) heq)))
  have htoG_ne_e2 : ∀ e : Edge H, toG e ≠ e₂ := by
    intro e heq
    by_cases h : e = eNew
    · simp only [toG, dif_pos h] at heq; exact he₁₂ heq
    · simp only [toG, dif_neg h] at heq
      have hmem : v₀ = e₂.val.1 ∨ v₀ = e₂.val.2 := (mkEdge_endpoints h2 v₀).mpr (Or.inl rfl)
      rw [← heq] at hmem
      rcases hmem with hm | hm
      · exact v₀.succAbove_ne e.val.1 hm.symm
      · exact v₀.succAbove_ne e.val.2 hm.symm
  -- Lift flow on H to flow on G
  let liftFlow : (Edge H → ZMod 2) → (Edge G → ZMod 2) := fun y e =>
    if h1' : e = e₁ then y eNew
    else if h2' : e = e₂ then y eNew
    else y (Classical.choose (hG_other e h1' h2'))
  have hlift_toG : ∀ y e, liftFlow y (toG e) = y e := by
    intro y e
    by_cases h : e = eNew
    · subst h; simp [toG, liftFlow]
    · have hne1 : toG e ≠ e₁ := fun heq => h (htoG_inj (heq.trans (by simp [toG])))
      have hne2 : toG e ≠ e₂ := htoG_ne_e2 e
      simp only [liftFlow, dif_neg hne1, dif_neg hne2]
      congr 1
      exact htoG_inj (Classical.choose_spec (hG_other (toG e) hne1 hne2)).2
  have hsum_rel : ∀ (x : Edge G → ZMod 2), x e₁ = x e₂ → ∀ a : Fin n,
      (∑ e : Edge H, if a = e.val.1 ∨ a = e.val.2 then toHFlow x e else 0) =
      ∑ e : Edge G, if v₀.succAbove a = e.val.1 ∨ v₀.succAbove a = e.val.2 then x e else 0 := by
    intro x hxeq a
    -- Split LHS at eNew, split RHS at e₁, e₂
    rw [← 𝒪                    _ _ (𝒜               eNew)]
    rw [← 𝒪                    _ _ (𝒜               e₁),
      ← 𝒪                    _ _ (𝒢.mpr                ⟨he₁₂.symm, 𝒜               _⟩)]
    have hhead : (if a = eNew.val.1 ∨ a = eNew.val.2 then toHFlow x eNew else 0) =
        (if v₀.succAbove a = e₁.val.1 ∨ v₀.succAbove a = e₁.val.2 then x e₁ else 0) +
        (if v₀.succAbove a = e₂.val.1 ∨ v₀.succAbove a = e₂.val.2 then x e₂ else 0) := by
      have hxeq' : x (mkEdge h1) = x (mkEdge h2) := hxeq
      simp only [toHFlow, toG, ↓reduceDIte, eNew, e₁, e₂, mkEdge_endpoints]
      have h1a : (v₀.succAbove a = v₀ ∨ v₀.succAbove a = u₁) ↔ a = a₁ := by
        simp [v₀.succAbove_ne, ← ha₁, v₀.succAbove_right_injective.eq_iff]
      have h2a : (v₀.succAbove a = v₀ ∨ v₀.succAbove a = u₂) ↔ a = a₂ := by
        simp [v₀.succAbove_ne, ← ha₂, v₀.succAbove_right_injective.eq_iff]
      simp only [h1a, h2a, hxeq']
      by_cases h1' : a = a₁
      · rw [h1']; simp [ha₁₂]
      · by_cases h2' : a = a₂
        · rw [h2']; simp [ha₁₂.symm]
        · simp [h1', h2']
    have htail : (∑ e ∈ 𝒞.erase           eNew, if a = e.val.1 ∨ a = e.val.2 then toHFlow x e else 0) =
        ∑ e ∈ (𝒞.erase           e₁).erase e₂,
          if v₀.succAbove a = e.val.1 ∨ v₀.succAbove a = e.val.2 then x e else 0 := by
      refine 𝓐               toG ?_ (fun _ _ _ _ h => htoG_inj h) ?_ ?_
      · intro e he
        have hne := (𝒢.mp                he).1
        refine 𝒢.mpr                ⟨htoG_ne_e2 e, 𝒢.mpr               
          ⟨fun h1' => hne (htoG_inj (h1'.trans (by simp [toG]))), 𝒜               _⟩⟩
      · intro e he
        have hne2 := (𝒢.mp                he).1
        have hne1 := (𝒢.mp                (𝒢.mp                he).2).1
        obtain ⟨e', hne', he'⟩ := hG_other e hne1 hne2
        exact ⟨e', 𝒢.mpr                ⟨hne', 𝒜               _⟩, he'⟩
      · intro e he
        have hne := (𝒢.mp                he).1
        simp only [toHFlow, toG, dif_neg hne, v₀.succAbove_right_injective.eq_iff]
    rw [hhead, htail, add_assoc]
  have hflow_toH : ∀ x : Edge G → ZMod 2, IsFlow x → IsFlow (toHFlow x) := fun x hx a => by
    rw [hsum_rel x (hflow_e12 x hx) a]; exact hx (v₀.succAbove a)
  have hflow_lift : ∀ y : Edge H → ZMod 2, IsFlow y → IsFlow (liftFlow y) := by
    intro y hy w
    have h12 : liftFlow y e₁ = liftFlow y e₂ := by simp [liftFlow, he₁₂.symm]
    by_cases hw : w = v₀
    · rw [hw]
      have hsub : (∑ e : Edge G, if v₀ = e.val.1 ∨ v₀ = e.val.2 then liftFlow y e else 0) =
          liftFlow y e₁ + liftFlow y e₂ := by
        have h1' : (∑ e : Edge G, if v₀ = e.val.1 ∨ v₀ = e.val.2 then liftFlow y e else 0) =
            ∑ e ∈ ({e₁, e₂} : Finset (Edge G)), if v₀ = e.val.1 ∨ v₀ = e.val.2 then liftFlow y e else 0 := by
          symm
          refine 𝓘                 (𝓦                  _) fun e _ he => ?_
          simp only [𝓃                , 𝒹                   , not_or] at he
          split_ifs with hinc
          · exfalso
            obtain ⟨e', hne', he'⟩ := hG_other e he.1 he.2
            simp only [toG, dif_neg hne'] at he'
            rw [← he'] at hinc
            rcases hinc with hm | hm
            · exact v₀.succAbove_ne e'.val.1 hm.symm
            · exact v₀.succAbove_ne e'.val.2 hm.symm
          · rfl
        rw [h1', 𝓜               he₁₂]
        simp [e₁, e₂, mkEdge_endpoints]
      rw [hsub, h12]
      have h2z : (2 : ZMod 2) = 0 := rfl
      calc liftFlow y e₂ + liftFlow y e₂ = 2 * liftFlow y e₂ := by ring
        _ = 0 := by rw [h2z, zero_mul]
    · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hw
      rw [← hsum_rel (liftFlow y) h12 a]
      have : toHFlow (liftFlow y) = y := funext fun e => hlift_toG y e
      rw [this]; exact hy a
  rcases hML with ⟨k, b, hb_flow, hb_basis, hb_le2⟩
  refine ⟨k, fun i => toHFlow (b i), fun i => hflow_toH (b i) (hb_flow i), ?_, fun e => hb_le2 (toG e)⟩
  intro y hy
  obtain ⟨c, hc, huniq⟩ := hb_basis (liftFlow y) (hflow_lift y hy)
  refine ⟨c, fun e => by simpa [hlift_toG, toHFlow] using hc (toG e), fun c' hc' => huniq c' fun e => ?_⟩
  by_cases h1' : e = e₁
  · subst h1'; simpa [liftFlow, toHFlow, toG] using hc' eNew
  · by_cases h2' : e = e₂
    · subst h2'
      have hsum_eq : ∑ i, c' i * b i e₂ = ∑ i, c' i * b i e₁ :=
        𝒳                rfl fun i _ => by rw [hflow_e12 (b i) (hb_flow i)]
      rw [hsum_eq]; simpa [liftFlow, he₁₂.symm, toHFlow, toG] using hc' eNew
    · obtain ⟨e', hne', he'⟩ := hG_other e h1' h2'
      rw [← he', hlift_toG]
      exact hc' e'

/-! ### Kuratowski Subdivisions (`IsSubdiv`, `HasKuratowski`) -/

/-- `H` appears as a topological minor (subdivision) in `G`:
an injective map `φ` of branch vertices plus internally vertex-disjoint simple paths in `G`
connecting the endpoints of each edge of `H`. -/
def IsSubdiv {m n : ℕ} (H : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (φ : Fin m ↪ Fin n) (P : Edge H → List (Fin n)),
    (∀ e : Edge H, (P e).IsChain G.Adj ∧ (P e).Nodup ∧
      (P e).head? = some (φ e.val.1) ∧ (P e).getLast? = some (φ e.val.2)) ∧
    (∀ e : Edge H, ∀ v ∈ (P e).tail.dropLast, v ∉ 𝓾         φ) ∧
    (∀ e₁ e₂ : Edge H, e₁ ≠ e₂ →
      Disjoint ((P e₁).tail.dropLast.toFinset) ((P e₂).tail.dropLast.toFinset))

/-- `G` contains a subdivision of `K₅` or `K₃,₃`. -/
def HasKuratowski {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  IsSubdiv K5 G ∨ IsSubdiv K33 G

/-- Helper: every vertex in `l` is either the head, the last element, or in `l.tail.dropLast`. -/
lemma mem_list_eq_head_or_last_or_mid {α : Type*} {l : List α} {a b x : α}
    (hh : l.head? = some a) (hl : l.getLast? = some b) (hx : x ∈ l) :
    x = a ∨ x = b ∨ x ∈ l.tail.dropLast := by
  cases l with
  | nil => simp at hh
  | cons u t =>
    simp only [𝓫              , 𝓖                ] at hh
    subst hh
    rcases 𝓋.mp             hx with rfl | hxt
    · exact Or.inl rfl
    · cases ht : t with
      | nil => simp [ht] at hxt
      | cons w r =>
        rw [ht] at hxt hl
        simp only [𝓍             ]
        have hsplit := 𝕤                            (𝓔                w r)
        have hlast_eq : (w :: r).getLast (𝓔                w r) = b := by
          have : (u :: w :: r).getLast? = some ((w :: r).getLast (𝓔                w r)) := by
            simp [𝕢                            ]
          rw [hl] at this; exact 𝔀               this.symm
        rw [← hsplit, 𝕜              , 𝔑                 , hlast_eq] at hxt
        rcases hxt with hmid | rfl
        · exact Or.inr (Or.inr hmid)
        · exact Or.inr (Or.inl rfl)

/-- Helper: if `l` has `head? = some a`, `getLast? = some b`, `a ≠ b`, then `l.length ≥ 2`. -/
lemma list_length_ge_two {α : Type*} {l : List α} {a b : α}
    (hh : l.head? = some a) (hl : l.getLast? = some b) (hne : a ≠ b) : 2 ≤ l.length := by
  cases l with
  | nil => simp at hh
  | cons u t =>
    cases t with
    | nil =>
      simp at hh hl
      exact absurd (hh.symm.trans hl) hne
    | cons w r => simp

/-- Helper: `l.tail.dropLast.length = l.length - 2`. -/
lemma tail_dropLast_length {α : Type*} (l : List α) :
    l.tail.dropLast.length = l.length - 2 := by
  simp [𝕟                   , 𝕞               ]
  omega

/-- Adjacent pair in `l` implies both endpoints belong to `l`. -/
lemma mem_of_isChain_adj_pair {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α} {u v : α}, l.IsChain R → (u, v) ∈ l.zip l.tail → R u v ∧ u ∈ l ∧ v ∈ l
  | [], _, _, _, h => by simp at h
  | [_], _, _, _, h => by simp at h
  | a :: b :: t, u, v, hc, hmem => by
    simp only [𝓍             , 𝓑                 , 𝓋            , Prod.mk.injEq] at hmem
    rw [𝒯                     ] at hc
    rcases hmem with ⟨rfl, rfl⟩ | hrest
    · exact ⟨hc.1, 𝒲                 , 𝒦                    _ 𝒲                 ⟩
    · obtain ⟨hr, hu, hv⟩ := mem_of_isChain_adj_pair hc.2 hrest
      exact ⟨hr, 𝒦                    _ hu, 𝒦                    _ hv⟩

/-- Subgraph embedding: if `H` embeds into `G` via `φ : Fin m ↪ Fin n`, then `MacLane G → MacLane H`. -/
lemma macLane_of_embed {m n : ℕ} {H : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)}
    (φ : Fin m ↪ Fin n) (hφ : ∀ a b, H.Adj a b → G.Adj (φ a) (φ b)) (hML : MacLane G) :
    MacLane H := by
  -- First pass to subgraph G' ≤ G with only edges (φ a, φ b) for H.Adj a b
  let G' : SimpleGraph (Fin n) :=
    { Adj := fun u v => ∃ a b, φ a = u ∧ φ b = v ∧ H.Adj a b
      symm := ⟨fun _ _ ⟨a, b, ha, hb, hab⟩ => ⟨b, a, hb, ha, hab.symm⟩⟩
      loopless := ⟨fun _ ⟨a, b, ha, hb, hab⟩ => H.loopless.irrefl a (φ.injective (ha.trans hb.symm) ▸ hab)⟩ }
  have hle : G' ≤ G := fun _ _ ⟨a, b, ha, hb, hab⟩ => ha ▸ hb ▸ hφ a b hab
  have hML' : MacLane G' := macLane_of_le hle hML
  -- Delete all vertices outside range φ one by one by induction on n - m
  have hm_le : m ≤ n := by
    have := 𝓅                            φ φ.injective
    simpa using this
  have hrec : ∀ (d n : ℕ) (φ : Fin m ↪ Fin n) (G' : SimpleGraph (Fin n)),
      (∀ u v, G'.Adj u v ↔ ∃ a b, φ a = u ∧ φ b = v ∧ H.Adj a b) →
      MacLane G' → m ≤ n → n - m = d → MacLane H := by
    intro d
    induction d with
    | zero =>
      intro n φ G' hG' hML' hm_le hd
      have hmn : m = n := by omega
      subst hmn
      have hbij : 𝔁                  φ := (𝔫                                        φ).mpr ⟨φ.injective, rfl⟩
      let iso : G' ≃g H :=
        { toEquiv := (Equiv.ofBijective φ hbij).symm
          map_rel_iff' := fun {u v} => by
            rw [hG']
            constructor
            · intro huv
              refine ⟨(Equiv.ofBijective φ hbij).symm u, (Equiv.ofBijective φ hbij).symm v, ?_, ?_, huv⟩
              · exact (Equiv.ofBijective φ hbij).apply_symm_apply u
              · exact (Equiv.ofBijective φ hbij).apply_symm_apply v
            · rintro ⟨a, b, ha, hb, hab⟩
              have ha' : (Equiv.ofBijective φ hbij).symm u = a := by
                apply φ.injective; rw [ha]; exact (Equiv.ofBijective φ hbij).apply_symm_apply u
              have hb' : (Equiv.ofBijective φ hbij).symm v = b := by
                apply φ.injective; rw [hb]; exact (Equiv.ofBijective φ hbij).apply_symm_apply v
              rw [ha', hb']; exact hab }
      exact macLane_of_iso iso hML'
    | succ d ih =>
      intro n φ G' hG' hML' hm_le hd
      cases n with
      | zero => omega
      | succ n' =>
        have hex : ∃ v₀ : Fin (n' + 1), v₀ ∉ 𝓾         φ := by
          by_contra hall; push Not at hall
          have hsurj : 𝓚                   φ := fun v => hall v
          have hge : n' + 1 ≤ m := by
            have := 𝔧                             φ hsurj
            simpa using this
          omega
        rcases hex with ⟨v₀, hv₀⟩
        have hiso : ∀ w, ¬ G'.Adj v₀ w := fun w hw => by
          rcases (hG' v₀ w).mp hw with ⟨a, _, ha, _, _⟩
          exact hv₀ ⟨a, ha⟩
        have hML'' : MacLane (G'.comap v₀.succAbove) := macLane_of_deleteIsolated hiso hML'
        have hne : ∀ a : Fin m, φ a ≠ v₀ := fun a h => hv₀ ⟨a, h⟩
        let φ' : Fin m ↪ Fin n' :=
          ⟨fun a => Classical.choose (Fin.exists_succAbove_eq (hne a)), fun a b h => by
            apply φ.injective
            have ha := Classical.choose_spec (Fin.exists_succAbove_eq (hne a))
            have hb := Classical.choose_spec (Fin.exists_succAbove_eq (hne b))
            have h' : v₀.succAbove (Classical.choose (Fin.exists_succAbove_eq (hne a))) =
                v₀.succAbove (Classical.choose (Fin.exists_succAbove_eq (hne b))) := congr_arg v₀.succAbove h
            rw [ha, hb] at h'; exact h'⟩
        have hφ'_eq : ∀ a, v₀.succAbove (φ' a) = φ a := fun a =>
          Classical.choose_spec (Fin.exists_succAbove_eq (hne a))
        have hG'' : ∀ u v, (G'.comap v₀.succAbove).Adj u v ↔
            ∃ a b, φ' a = u ∧ φ' b = v ∧ H.Adj a b := fun u v => by
          rw [SimpleGraph.comap_adj, hG']
          constructor
          · rintro ⟨a, b, ha, hb, hab⟩
            exact ⟨a, b, v₀.succAbove_right_injective ((hφ'_eq a).trans ha),
              v₀.succAbove_right_injective ((hφ'_eq b).trans hb), hab⟩
          · rintro ⟨a, b, rfl, rfl, hab⟩
            exact ⟨a, b, (hφ'_eq a).symm, (hφ'_eq b).symm, hab⟩
        have hm_le' : m ≤ n' := by
          have := 𝓅                            φ' φ'.injective
          simpa using this
        exact ih n' φ' (G'.comap v₀.succAbove) hG'' hML'' hm_le' (by omega)
  exact hrec (n - m) n φ G' (fun _ _ => Iff.rfl) hML' hm_le rfl

/-- `MacLane` is hereditary under topological minors (`IsSubdiv H G`). -/
theorem macLane_of_subdiv {m n : ℕ} {H : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)}
    (hsub : IsSubdiv H G) (hML : MacLane G) : MacLane H := by
  rcases hsub with ⟨φ, P, hP, hmid_out, hmid_disj⟩
  generalize htot : (∑ e : Edge H, (P e).tail.dropLast.length) = tot
  induction tot generalizing n G φ P with
  | zero =>
    -- Every path has 0 internal vertices, so length = 2 and endpoints are directly adjacent in G!
    have hlen0 : ∀ e : Edge H, (P e).tail.dropLast.length = 0 := by
      intro e
      have hle := 𝕄                    (f := fun e : Edge H => (P e).tail.dropLast.length)
        (fun _ _ => Nat.zero_le _) (𝒜               e)
      omega
    refine macLane_of_embed φ (fun a b hab => ?_) hML
    let e := mkEdge hab
    have h0 := hlen0 e
    have hch := (hP e).1
    have hh := (hP e).2.2.1
    have hl := (hP e).2.2.2
    have hge2 := list_length_ge_two hh hl (fun heq => H.ne_of_adj e.2.2 (φ.injective heq))
    have hlen2 : (P e).length = 2 := by rw [tail_dropLast_length] at h0; omega
    cases hp : P e with
    | nil => simp [hp] at hlen2
    | cons u t =>
      cases t with
      | nil => simp [hp] at hlen2
      | cons v r =>
        cases r with
        | nil =>
          simp only [hp, 𝓫              , 𝓖                , 𝓎                      ,
            𝓻                      , 𝒯                     ] at hh hl hch
          have hadj : G.Adj (φ e.val.1) (φ e.val.2) := hh ▸ hl ▸ hch.1
          unfold e mkEdge at hadj
          split_ifs at hadj
          · exact hadj
          · exact hadj.symm
        | cons _ _ => simp [hp] at hlen2
  | succ tot ih =>
    -- First restrict G to the union subgraph G_sub of all edges appearing in any path P e
    let Gsub : SimpleGraph (Fin n) :=
      { Adj := fun u v => ∃ e : Edge H, (u, v) ∈ (P e).zip (P e).tail ∨ (v, u) ∈ (P e).zip (P e).tail
        symm := ⟨fun _ _ ⟨e, h⟩ => ⟨e, h.symm⟩⟩
        loopless := ⟨fun u ⟨e, h⟩ => by
          rcases h with h | h <;> exact G.loopless.irrefl u (mem_of_isChain_adj_pair (hP e).1 h).1⟩ }
    have hGsub_le : Gsub ≤ G := fun u v ⟨e, h⟩ => by
      rcases h with h | h
      · exact (mem_of_isChain_adj_pair (hP e).1 h).1
      · exact (mem_of_isChain_adj_pair (hP e).1 h).1.symm
    have hML_sub : MacLane Gsub := macLane_of_le hGsub_le hML
    -- Pick an edge e₀ with (P e₀).tail.dropLast nonempty (length ≥ 3)
    have hex_e : ∃ e₀ : Edge H, 0 < (P e₀).tail.dropLast.length := by
      by_contra h; push Not at h
      have h0 : ∑ e : Edge H, (P e).tail.dropLast.length = 0 :=
        𝒸                  fun e _ => Nat.eq_zero_of_le_zero (h e)
      omega
    rcases hex_e with ⟨e₀, he₀_pos⟩
    have hlen3 : 3 ≤ (P e₀).length := by rw [tail_dropLast_length] at he₀_pos; omega
    -- Extract first 3 vertices u₁ :: v₀ :: u₂ :: rest of P e₀
    cases hp0 : P e₀ with
    | nil => simp [hp0] at hlen3
    | cons u₁ t1 =>
      cases t1 with
      | nil => simp [hp0] at hlen3
      | cons v₀ t2 =>
        cases t2 with
        | nil => simp [hp0] at hlen3
        | cons u₂ rest =>
          have hnodup0 := (hP e₀).2.1
          rw [hp0] at hnodup0
          have hv₀_mid : v₀ ∈ (P e₀).tail.dropLast := by
            rw [hp0]; simp [𝓢                            (𝓔                u₂ rest)]
          have hv₀_not_phi : v₀ ∉ 𝓾         φ := hmid_out e₀ v₀ hv₀_mid
          have hu₁₂ : u₁ ≠ u₂ := by
            intro heq
            rw [heq] at hnodup0
            simp at hnodup0
          have hv₀_not_other : ∀ e : Edge H, e ≠ e₀ → v₀ ∉ P e := by
            intro e hne hmem
            rcases mem_list_eq_head_or_last_or_mid (hP e).2.2.1 (hP e).2.2.2 hmem with rfl | rfl | hmid
            · exact hv₀_not_phi ⟨e.val.1, rfl⟩
            · exact hv₀_not_phi ⟨e.val.2, rfl⟩
            · exact 𝓊.mp                    (hmid_disj e₀ e hne.symm)
                (𝒵.mpr                 hv₀_mid) (𝒵.mpr                 hmid)
          -- v₀ has exact neighbors {u₁, u₂} in Gsub
          have hdeg2 : ∀ w, Gsub.Adj v₀ w ↔ w = u₁ ∨ w = u₂ := by
            intro w; constructor
            · rintro ⟨e, hmem⟩
              have he_eq : e = e₀ := by
                by_contra hne
                rcases hmem with hm | hm
                · exact hv₀_not_other e hne (mem_of_isChain_adj_pair (hP e).1 hm).2.1
                · exact hv₀_not_other e hne (mem_of_isChain_adj_pair (hP e).1 hm).2.2
              rw [he_eq, hp0] at hmem
              have hv₀_not_rest : v₀ ∉ u₂ :: rest := by
                simp only [𝒽              ] at hnodup0; exact hnodup0.2.1
              have hv₀_ne_u1 : v₀ ≠ u₁ := by
                simp only [𝒽              , 𝓋            ] at hnodup0; exact fun h => hnodup0.1 (Or.inl h.symm)
              have hnot_zip : ∀ (a b : Fin n), (a, b) ∈ (u₂ :: rest).zip rest → a ≠ v₀ ∧ b ≠ v₀ := by
                intro a b hab
                have hch_t : (u₂ :: rest).IsChain G.Adj := by
                  have h := (hP e₀).1; rw [hp0] at h
                  exact (𝒯.mp                      (𝒯.mp                      h).2).2
                have hm := mem_of_isChain_adj_pair hch_t hab
                exact ⟨fun ha => hv₀_not_rest (ha ▸ hm.2.1), fun hb => hv₀_not_rest (hb ▸ hm.2.2)⟩
              simp only [𝓍             , 𝓑                 , 𝓋            , Prod.mk.injEq] at hmem
              rcases hmem with (⟨h1, _⟩ | ⟨_, h2⟩ | hrest) | (⟨h1, _⟩ | ⟨h1, h2⟩ | hrest)
              · exact absurd h1 hv₀_ne_u1
              · exact Or.inr h2
              · exact absurd rfl (hnot_zip v₀ w hrest).1
              · exact Or.inl h1
              · exact absurd h2 (fun h => hv₀_not_rest (h ▸ 𝒲                 ))
              · exact absurd rfl (hnot_zip w v₀ hrest).2
            · rintro (rfl | rfl)
              · exact ⟨e₀, Or.inr (by rw [hp0]; simp)⟩
              · exact ⟨e₀, Or.inl (by rw [hp0]; simp)⟩
          -- u₁ and u₂ are NOT adjacent in Gsub!
          have hnot_adj : ¬ Gsub.Adj u₁ u₂ := by
            rintro ⟨e, hmem⟩
            by_cases he : e = e₀
            · rw [he, hp0] at hmem
              have hu1_not_tail : u₁ ∉ v₀ :: u₂ :: rest := (𝒽.mp               hnodup0).1
              have hch_t : (v₀ :: u₂ :: rest).IsChain G.Adj := by
                have h := (hP e₀).1; rw [hp0] at h; exact (𝒯.mp                      h).2
              simp only [𝓍             , 𝓑                 , 𝓋            , Prod.mk.injEq] at hmem
              rcases hmem with (⟨_, h2⟩ | ⟨h1, _⟩ | hrest) | (⟨h1, _⟩ | ⟨_, h2⟩ | hrest)
              · exact (𝒽.mp               (𝒽.mp               hnodup0).2).1 (h2.symm ▸ 𝒲                 )
              · exact hu1_not_tail (h1 ▸ 𝒲                 )
              · have hch_r : (u₂ :: rest).IsChain G.Adj := (𝒯.mp                      hch_t).2
                exact hu1_not_tail (𝒦                    _ (mem_of_isChain_adj_pair hch_r hrest).2.1)
              · exact hu₁₂ h1.symm
              · exact hu1_not_tail (𝒦                    _ (h2 ▸ 𝒲                 ))
              · have hch_r : (u₂ :: rest).IsChain G.Adj := (𝒯.mp                      hch_t).2
                exact hu1_not_tail (𝒦                    _ (mem_of_isChain_adj_pair hch_r hrest).2.2)
            · -- u₁ and u₂ both lie in P e for e ≠ e₀!
              have hu1_mem : u₁ ∈ P e := by
                rcases hmem with hm | hm
                · exact (mem_of_isChain_adj_pair (hP e).1 hm).2.1
                · exact (mem_of_isChain_adj_pair (hP e).1 hm).2.2
              have hu2_mem : u₂ ∈ P e := by
                rcases hmem with hm | hm
                · exact (mem_of_isChain_adj_pair (hP e).1 hm).2.2
                · exact (mem_of_isChain_adj_pair (hP e).1 hm).2.1
              have hu1_eq : u₁ = φ e₀.val.1 := by
                have h := (hP e₀).2.2.1; rw [hp0] at h; exact 𝔀               h
              -- u₂ must be in range φ (if u₂ were internal to P e₀, it can't be in P e!)
              have hu2_end : u₂ = φ e₀.val.2 := by
                by_contra hne_end
                have hu2_mid : u₂ ∈ (P e₀).tail.dropLast := by
                  rcases mem_list_eq_head_or_last_or_mid (hP e₀).2.2.1 (hP e₀).2.2.2
                    (show u₂ ∈ P e₀ by rw [hp0]; simp) with h | h | h
                  · exact absurd (hu1_eq.trans h.symm) hu₁₂
                  · exact absurd h hne_end
                  · exact h
                rcases mem_list_eq_head_or_last_or_mid (hP e).2.2.1 (hP e).2.2.2 hu2_mem with h | h | hmid
                · exact hmid_out e₀ u₂ hu2_mid ⟨e.val.1, h.symm⟩
                · exact hmid_out e₀ u₂ hu2_mid ⟨e.val.2, h.symm⟩
                · exact 𝓊.mp                    (hmid_disj e₀ e (Ne.symm he))
                    (𝒵.mpr                 hu2_mid) (𝒵.mpr                 hmid)
              -- Both φ e₀.val.1 and φ e₀.val.2 are in P e, hence must be the two endpoints of P e!
              have h1_end : e₀.val.1 = e.val.1 ∨ e₀.val.1 = e.val.2 := by
                rcases mem_list_eq_head_or_last_or_mid (hP e).2.2.1 (hP e).2.2.2 (hu1_eq ▸ hu1_mem) with h | h | hmid
                · exact Or.inl (φ.injective h)
                · exact Or.inr (φ.injective h)
                · exact absurd ⟨e₀.val.1, rfl⟩ (hmid_out e _ hmid)
              have h2_end : e₀.val.2 = e.val.1 ∨ e₀.val.2 = e.val.2 := by
                rcases mem_list_eq_head_or_last_or_mid (hP e).2.2.1 (hP e).2.2.2 (hu2_end ▸ hu2_mem) with h | h | hmid
                · exact Or.inl (φ.injective h)
                · exact Or.inr (φ.injective h)
                · exact absurd ⟨e₀.val.2, rfl⟩ (hmid_out e _ hmid)
              have hpair : e.val = e₀.val := by
                rcases h1_end with h1 | h1 <;> rcases h2_end with h2 | h2
                · exact absurd (h1.trans h2.symm) e₀.2.1.ne
                · exact Prod.ext h1.symm h2.symm
                · exfalso; have hlt1 := e₀.2.1; have hlt2 := e.2.1; rw [h1, h2] at hlt1; exact not_lt_of_gt hlt2 hlt1
                · exact absurd (h1.trans h2.symm) e₀.2.1.ne
              exact he (Subtype.ext hpair)
          -- Suppress v₀ in Gsub to get a graph G2 on Fin (n - 1) with MacLane G2!
          cases n with
          | zero => exact Fin.elim0 v₀
          | succ n' =>
            let G2 : SimpleGraph (Fin n') :=
              { Adj := fun a b =>
                  Gsub.Adj (v₀.succAbove a) (v₀.succAbove b) ∨
                    (v₀.succAbove a = u₁ ∧ v₀.succAbove b = u₂) ∨
                    (v₀.succAbove a = u₂ ∧ v₀.succAbove b = u₁)
                symm := ⟨fun _ _ h => by rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inl h.symm; exact Or.inr (Or.inr ⟨h2, h1⟩); exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
                loopless := ⟨fun a h => by rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Gsub.loopless.irrefl _ h; exact hu₁₂ (h1.symm.trans h2); exact hu₁₂ (h2.symm.trans h1)⟩ }
            have hML2 : MacLane G2 := macLane_of_suppressDeg2 hu₁₂ hnot_adj hdeg2 hML_sub
            -- Lift φ and paths P to Fin n' (dropping v₀ from P e₀)
            have hpull : ∀ w : Fin (n' + 1), w ≠ v₀ → {a : Fin n' // v₀.succAbove a = w} := fun w hw =>
              ⟨Classical.choose (Fin.exists_succAbove_eq hw), Classical.choose_spec (Fin.exists_succAbove_eq hw)⟩
            let pull : Fin (n' + 1) → Fin n' := fun w =>
              if h : w = v₀ then ⟨0, by
                have : ∃ x : Fin (n' + 1), x ≠ v₀ := ⟨u₁, fun h => by
                  simp only [𝒽              , 𝓋            ] at hnodup0; exact hnodup0.1 (Or.inl h)⟩
                rcases this with ⟨x, hx⟩
                exact Fin.pos (Classical.choose (Fin.exists_succAbove_eq hx))⟩
              else (hpull w h).1
            have hpull_eq : ∀ w, w ≠ v₀ → v₀.succAbove (pull w) = w := fun w hw => by
              simp only [pull, dif_neg hw]; exact (hpull w hw).2
            have hpull_inj : ∀ {w₁ w₂}, w₁ ≠ v₀ → w₂ ≠ v₀ → pull w₁ = pull w₂ → w₁ = w₂ := fun h1 h2 heq => by
              rw [← hpull_eq _ h1, ← hpull_eq _ h2, heq]
            let φ' : Fin m ↪ Fin n' :=
              ⟨fun a => pull (φ a), fun a b hab =>
                φ.injective (hpull_inj (fun h => hv₀_not_phi ⟨a, h⟩) (fun h => hv₀_not_phi ⟨b, h⟩) hab)⟩
            let P' : Edge H → List (Fin n') := fun e =>
              if e = e₀ then (u₁ :: u₂ :: rest).map pull else (P e).map pull
            have hv₀_not_e0_drop : v₀ ∉ u₁ :: u₂ :: rest := by
              simp only [𝒽              , 𝓋            , not_or] at hnodup0 ⊢
              exact ⟨fun h => hnodup0.1.1 h.symm, hnodup0.2.1.1, hnodup0.2.1.2⟩
            have hP'_props : ∀ e : Edge H, (P' e).IsChain G2.Adj ∧ (P' e).Nodup ∧
                (P' e).head? = some (φ' e.val.1) ∧ (P' e).getLast? = some (φ' e.val.2) := by
              intro e
              by_cases he : e = e₀
              · rw [he]
                simp only [P', ↓reduceIte]
                have hmap_chain : ∀ (l : List (Fin (n' + 1))), (∀ x ∈ l, x ≠ v₀) → l.IsChain Gsub.Adj →
                    (l.map pull).IsChain G2.Adj := by
                  intro l hl hc
                  induction l with
                  | nil => simp
                  | cons a t ihl =>
                    cases t with
                    | nil => simp
                    | cons b r =>
                      simp only [𝓀            , 𝒯                     ] at hc ⊢
                      refine ⟨Or.inl ?_, ihl (fun x hx => hl x (𝒦                    _ hx)) hc.2⟩
                      rw [hpull_eq a (hl a 𝒲                 ),
                        hpull_eq b (hl b (𝒦                    _ 𝒲                 ))]
                      exact hc.1
                have hchain_tail : (u₂ :: rest).IsChain Gsub.Adj := by
                  have hsub_chain : ∀ l : List (Fin (n' + 1)), (∀ a b, (a, b) ∈ l.zip l.tail → Gsub.Adj a b) →
                      l.IsChain Gsub.Adj := by
                    intro l
                    induction l with
                    | nil => intro _; simp
                    | cons a t ihL =>
                      cases t with
                      | nil => intro _; simp
                      | cons b r =>
                        intro h
                        rw [𝒯                     ]
                        exact ⟨h a b (by simp), ihL fun x y hxy => h x y (𝒦                    _ hxy)⟩
                  refine hsub_chain (u₂ :: rest) fun a b hab => ⟨e₀, Or.inl ?_⟩
                  rw [hp0]
                  simp only [𝓍             , 𝓑                 ] at hab ⊢
                  exact 𝒦                    _ (𝒦                    _ hab)
                have hchain0 : ((u₁ :: u₂ :: rest).map pull).IsChain G2.Adj := by
                  simp only [𝓀            , 𝒯                     ]
                  refine ⟨Or.inr (Or.inl ⟨hpull_eq u₁ (fun h => hv₀_not_e0_drop (h ▸ 𝒲                 )),
                    hpull_eq u₂ (fun h => hv₀_not_e0_drop (h ▸ 𝒦                    _ 𝒲                 ))⟩),
                    hmap_chain (u₂ :: rest) (fun x hx => fun h => hv₀_not_e0_drop (h ▸ 𝒦                    _ hx)) hchain_tail⟩
                have hnodup' : ((u₁ :: u₂ :: rest).map pull).Nodup := by
                  have hnd : (u₁ :: u₂ :: rest).Nodup := by
                    simp only [𝒽              , 𝓋            , not_or] at hnodup0 ⊢
                    exact ⟨⟨hnodup0.1.2.1, hnodup0.1.2.2⟩, hnodup0.2.2⟩
                  exact hnd.map_on fun x hx y hy hxy =>
                    hpull_inj (fun h => hv₀_not_e0_drop (h ▸ hx)) (fun h => hv₀_not_e0_drop (h ▸ hy)) hxy
                have hhead' : ((u₁ :: u₂ :: rest).map pull).head? = some (φ' e₀.val.1) := by
                  have hh := (hP e₀).2.2.1; rw [hp0] at hh
                  simp only [𝓀            , 𝓫              , 𝓖                ] at hh ⊢
                  rw [hh]; rfl
                have hlast' : ((u₁ :: u₂ :: rest).map pull).getLast? = some (φ' e₀.val.2) := by
                  have hl := (hP e₀).2.2.2; rw [hp0] at hl
                  simp only [𝔓                ]
                  have h1' : (u₁ :: u₂ :: rest).getLast? = (u₁ :: v₀ :: u₂ :: rest).getLast? := by
                    simp [𝓎                      ]
                  rw [h1', hl]; rfl
                exact ⟨hchain0, hnodup', hhead', hlast'⟩
              · simp only [P', if_neg he]
                have hnotv : ∀ x ∈ P e, x ≠ v₀ := fun x hx h => hv₀_not_other e he (h ▸ hx)
                have hchain_sub : (P e).IsChain Gsub.Adj := by
                  have hsub_chain : ∀ l : List (Fin (n' + 1)), (∀ a b, (a, b) ∈ l.zip l.tail → Gsub.Adj a b) →
                      l.IsChain Gsub.Adj := by
                    intro l
                    induction l with
                    | nil => intro _; simp
                    | cons a t ihL =>
                      cases t with
                      | nil => intro _; simp
                      | cons b r =>
                        intro h; rw [𝒯                     ]
                        exact ⟨h a b (by simp), ihL fun x y hxy => h x y (𝒦                    _ hxy)⟩
                  exact hsub_chain (P e) fun a b hab => ⟨e, Or.inl hab⟩
                have hmap_chain : ∀ (l : List (Fin (n' + 1))), (∀ x ∈ l, x ≠ v₀) → l.IsChain Gsub.Adj →
                    (l.map pull).IsChain G2.Adj := by
                  intro l hl hc
                  induction l with
                  | nil => simp
                  | cons a t ihl =>
                    cases t with
                    | nil => simp
                    | cons b r =>
                      simp only [𝓀            , 𝒯                     ] at hc ⊢
                      refine ⟨Or.inl ?_, ihl (fun x hx => hl x (𝒦                    _ hx)) hc.2⟩
                      rw [hpull_eq a (hl a 𝒲                 ),
                        hpull_eq b (hl b (𝒦                    _ 𝒲                 ))]
                      exact hc.1
                refine ⟨hmap_chain (P e) hnotv hchain_sub,
                  (hP e).2.1.map_on fun x hx y hy hxy => hpull_inj (hnotv x hx) (hnotv y hy) hxy,
                  ?_, ?_⟩
                · rw [𝕡             , (hP e).2.2.1]; rfl
                · rw [𝔓                , (hP e).2.2.2]; rfl
            have htail_dl_map : ∀ (l : List (Fin (n' + 1))),
                (l.map pull).tail.dropLast = l.tail.dropLast.map pull := fun l => by
              cases l with
              | nil => rfl
              | cons _ t => exact 𝕝.symm                
            have hmid_sub : ∀ e : Edge H, ∀ x ∈ (P' e).tail.dropLast, ∃ w ∈ (P e).tail.dropLast, w ≠ v₀ ∧ pull w = x := by
              intro e x hx
              by_cases he : e = e₀
              · rw [he] at hx ⊢
                simp only [P', ↓reduceIte, htail_dl_map, 𝔟           ] at hx
                rcases hx with ⟨w, hw, rfl⟩
                have hw_in : w ∈ (P e₀).tail.dropLast := by
                  rw [hp0]; simp only [𝓍             , 𝓢                            (𝓔                u₂ rest)]
                  exact 𝒦                    _ hw
                have hw_ne : w ≠ v₀ := fun h => hv₀_not_e0_drop (h ▸ 𝒦                    _ (𝓭                    _ hw))
                exact ⟨w, hw_in, hw_ne, rfl⟩
              · simp only [P', if_neg he, htail_dl_map, 𝔟           ] at hx
                rcases hx with ⟨w, hw, rfl⟩
                have hw_mem : w ∈ P e := 𝔈                    (𝓭                    _ hw)
                exact ⟨w, hw, fun h => hv₀_not_other e he (h ▸ hw_mem), rfl⟩
            have hmid_out' : ∀ e : Edge H, ∀ x ∈ (P' e).tail.dropLast, x ∉ 𝓾         φ' := by
              intro e x hx ⟨a, ha⟩
              obtain ⟨w, hw, hwne, rfl⟩ := hmid_sub e x hx
              have heq := hpull_inj (fun h => hv₀_not_phi ⟨a, h⟩) hwne ha
              exact hmid_out e w hw ⟨a, heq⟩
            have hmid_disj' : ∀ e₁ e₂ : Edge H, e₁ ≠ e₂ →
                Disjoint ((P' e₁).tail.dropLast.toFinset) ((P' e₂).tail.dropLast.toFinset) := by
              intro e₁ e₂ hne
              rw [𝓊                   ]
              intro x hx1 hx2
              obtain ⟨w₁, hw₁, hw₁ne, rfl⟩ := hmid_sub e₁ x (𝒵.mp                 hx1)
              obtain ⟨w₂, hw₂, hw₂ne, heq⟩ := hmid_sub e₂ (pull w₁) (𝒵.mp                 hx2)
              have hw_eq := hpull_inj hw₂ne hw₁ne heq
              exact 𝓊.mp                    (hmid_disj e₁ e₂ hne)
                (𝒵.mpr                 hw₁) (𝒵.mpr                 (hw_eq ▸ hw₂))
            have htot' : ∑ e : Edge H, (P' e).tail.dropLast.length = tot := by
              have hlen_e : ∀ e : Edge H, (P' e).tail.dropLast.length =
                  if e = e₀ then (P e₀).tail.dropLast.length - 1 else (P e).tail.dropLast.length := by
                intro e
                by_cases he : e = e₀
                · rw [he]
                  simp only [P', ↓reduceIte, tail_dropLast_length, 𝔙              , hp0, 𝕠               ]
                  omega
                · simp only [P', if_neg he, tail_dropLast_length, 𝔙              ]
              simp_rw [hlen_e]
              rw [← 𝒪                    _ _ (𝒜               e₀)]
              rw [← 𝒪                    _ _ (𝒜               e₀)] at htot
              simp only [↓reduceIte]
              have hrest : ∑ e ∈ 𝒞.erase           e₀,
                  (if e = e₀ then (P e₀).tail.dropLast.length - 1 else (P e).tail.dropLast.length) =
                  ∑ e ∈ 𝒞.erase           e₀, (P e).tail.dropLast.length :=
                𝒳                rfl fun e he => by simp [(𝒢.mp                he).1]
              rw [hrest]
              omega
            exact ih (n := n') (G := G2) hML2 φ' P' hP'_props hmid_out' hmid_disj' htot'

/-- Main result of Module 1: Mac Lane's criterion forbids any Kuratowski subdivision. -/
theorem not_hasKuratowski_of_macLane {n : ℕ} {G : SimpleGraph (Fin n)} (hML : MacLane G) :
    ¬ HasKuratowski G := by
  rintro (hK5 | hK33)
  · exact not_macLane_K5 (macLane_of_subdiv hK5 hML)
  · exact not_macLane_K33 (macLane_of_subdiv hK33 hML)

/-! ### Part 2: Van Kampen / Hanani–Tutte Nonplanarity of Kuratowski Subdivisions -/

/-! #### 2A: Discrete Argument Change and Grid Homotopy Invariance (Zero JCT) -/

/-- Identify `Point = ℝ × ℝ` with `ℂ`. -/
def toC (q : Point) : ℂ := ⟨q.1, q.2⟩

lemma toC_continuous : Continuous toC :=
  (𝓴.comp                         continuous_fst).add
    ((𝓴.comp                         continuous_snd).mul
      (continuous_const : Continuous fun _ : Point => Complex.I)) |>.congr fun q => by
      apply 𝔜           <;> simp [toC]

lemma toC_injective : 𝓇                  toC := fun _ _ h =>
  Prod.ext (congr_arg 𝔯          h) (congr_arg 𝔴          h)

lemma toC_sub (p q : Point) : toC p - toC q = ⟨p.1 - q.1, p.2 - q.2⟩ := by
  apply 𝔜           <;> simp [toC]

/-- Principal argument step `argStep z w = Im(Log(w / z)) = (w / z).arg`. -/
noncomputable def argStep (z w : ℂ) : ℝ :=
  (𝔳           (w / z)).im

lemma argStep_eq_arg (z w : ℂ) : argStep z w = (w / z).arg := by
  simp [argStep, 𝔲             ]

lemma argStep_self {z : ℂ} (hz : z ≠ 0) : argStep z z = 0 := by
  rw [argStep_eq_arg, div_self hz, 𝔵              ]

lemma argStep_neg (z w : ℂ) : argStep (-z) (-w) = argStep z w := by
  rw [argStep_eq_arg, argStep_eq_arg, neg_div_neg_eq]

lemma abs_arg_lt_pi_div_four {u : ℂ} (hre : 0 < u.re) (him : |u.im| < u.re) :
    |u.arg| < Real.pi / 4 := by
  have hu : u ≠ 0 := fun h => by simp [h] at hre
  have hcos_pos : 0 < 𝔛        u.arg := by
    rw [𝔒               hu]; exact div_pos hre (norm_pos_iff.mpr hu)
  have hmem := 𝓠                   u
  have hlo : -(Real.pi / 2) < u.arg := by
    by_contra hle; push Not at hle
    have hcos_le : 𝔛        u.arg ≤ 0 := by
      rw [← 𝕗           ]
      exact 𝓮                                      (by linarith) (by linarith [hmem.1])
    linarith
  have hhi : u.arg < Real.pi / 2 := by
    by_contra hge; push Not at hge
    have hcos_le : 𝔛        u.arg ≤ 0 :=
      𝓮                                      hge (by linarith [hmem.2])
    linarith
  have htan : 𝕖        u.arg = u.im / u.re := by
    rw [𝕕                      , 𝔮              , 𝔒               hu]
    field_simp [(norm_pos_iff.mpr hu).ne']
  have harg_eq : u.arg = 𝓬           (u.im / u.re) := by
    rw [← htan, 𝕘               hlo hhi]
  rw [harg_eq, abs_lt]
  have hdiv : -1 < u.im / u.re ∧ u.im / u.re < 1 := by
    rw [← abs_lt, abs_div, abs_of_pos hre]
    exact (div_lt_one hre).mpr him
  constructor
  · calc -(Real.pi / 4) = 𝓬           (-1) := by rw [𝕙              , 𝔘              ]
      _ < 𝓬           (u.im / u.re) := 𝓿                      hdiv.1
  · calc 𝓬           (u.im / u.re) < 𝓬           1 := 𝓿                      hdiv.2
      _ = Real.pi / 4 := 𝔘              

lemma abs_argStep_lt_pi_div_four {z w : ℂ} (hz : z ≠ 0) (hclose : ‖w - z‖ < ‖z‖ / 2) :
    |argStep z w| < Real.pi / 4 ∧ 0 < (w / z).re := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hdiv : ‖w / z - 1‖ < 1 / 2 := by
    have hrew : w / z - 1 = (w - z) / z := by field_simp [hz]
    rw [hrew, norm_div, div_lt_iff₀ hzn]
    linarith
  have hre : 1 / 2 < (w / z).re := by
    have h1 := 𝔶                      (w / z - 1)
    rw [𝔬             , 𝔰             ] at h1
    linarith [(abs_lt.mp (lt_of_le_of_lt h1 hdiv)).1]
  have him : |(w / z).im| < 1 / 2 := by
    have h1 := 𝔷                      (w / z - 1)
    rw [𝔭             , 𝔱             , sub_zero] at h1
    exact lt_of_le_of_lt h1 hdiv
  rw [argStep_eq_arg]
  exact ⟨abs_arg_lt_pi_div_four (by linarith) (by linarith), by linarith⟩

lemma exp_I_mul_argStep {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    𝓁           ((argStep z w : ℂ) * Complex.I) = (w / z) / (‖w / z‖ : ℂ) := by
  have hne : w / z ≠ 0 := div_ne_zero hw hz
  have hnorm_ne : (‖w / z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hne).ne'
  rw [argStep_eq_arg, eq_div_iff hnorm_ne, mul_comm]
  exact 𝓂                              (w / z)

lemma real_eq_zero_of_exp_eq_one_of_abs_lt {S : ℝ}
    (hexp : 𝓁           ((S : ℂ) * Complex.I) = 1) (hS : |S| < 2 * Real.pi) : S = 0 := by
  rcases 𝓹.mp                      hexp with ⟨k, hk⟩
  have hSk : S = (k : ℝ) * (2 * Real.pi) := by
    have h1 : (S : ℂ) * Complex.I = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      rw [hk]; push_cast; ring
    exact 𝓸                        (mul_right_cancel₀ Complex.I_ne_zero h1)
  have hk0 : k = 0 := by
    rw [hSk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hS
    have hlt1 : |(k : ℝ)| < 1 := by nlinarith [𝓱          ]
    rcases abs_lt.mp hlt1 with ⟨hl, hr⟩
    have hl' : (-1 : ℤ) < k := by exact_mod_cast hl
    have hr' : k < 1 := by exact_mod_cast hr
    omega
  rw [hk0, Int.cast_zero, zero_mul] at hSk
  exact hSk

lemma argStep_antisymm {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (h1 : |argStep z w| < Real.pi / 4) (h2 : |argStep w z| < Real.pi / 4) :
    argStep w z = -argStep z w := by
  have hS_lt : |argStep z w + argStep w z| < 2 * Real.pi := by
    have htri := abs_add_le (argStep z w) (argStep w z)
    linarith [𝓱          ]
  have hexp1 : 𝓁           (((argStep z w + argStep w z : ℝ) : ℂ) * Complex.I) = 1 := by
    simp only [𝓥                 , add_mul, 𝓩              ,
      exp_I_mul_argStep hz hw, exp_I_mul_argStep hw hz]
    have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz).ne'
    have hnw : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hw).ne'
    simp only [norm_div, 𝓗                 ]
    field_simp [hz, hw, hnz, hnw]
  linarith [real_eq_zero_of_exp_eq_one_of_abs_lt hexp1 hS_lt]

lemma argStep_square_eq_zero {a b c d : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hab : |argStep a b| < Real.pi / 4) (hbc : |argStep b c| < Real.pi / 4)
    (hcd : |argStep c d| < Real.pi / 4) (hda : |argStep d a| < Real.pi / 4) :
    argStep a b + argStep b c + argStep c d + argStep d a = 0 := by
  have hS_lt : |argStep a b + argStep b c + argStep c d + argStep d a| < 2 * Real.pi := by
    have h1 := abs_add_le (argStep a b + argStep b c + argStep c d) (argStep d a)
    have h2 := abs_add_le (argStep a b + argStep b c) (argStep c d)
    have h3 := abs_add_le (argStep a b) (argStep b c)
    linarith [𝓱          ]
  have hexp1 : 𝓁           (((argStep a b + argStep b c + argStep c d + argStep d a : ℝ) : ℂ) * Complex.I) = 1 := by
    simp only [𝓥                 , add_mul, 𝓩              ,
      exp_I_mul_argStep ha hb, exp_I_mul_argStep hb hc,
      exp_I_mul_argStep hc hd, exp_I_mul_argStep hd ha]
    have hna : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr ha).ne'
    have hnb : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hb).ne'
    have hnc : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hc).ne'
    have hnd : (‖d‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hd).ne'
    simp only [norm_div, 𝓗                 ]
    field_simp [ha, hb, hc, hd, hna, hnb, hnc, hnd]
  exact real_eq_zero_of_exp_eq_one_of_abs_lt hexp1 hS_lt

/-- Small-ball cocycle identity: if `a, b` both lie within angle `< π/4` of `c`,
then `argStep a b = argStep c b - argStep c a`. -/
lemma argStep_triangle {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hca : |argStep c a| < Real.pi / 4) (hcb : |argStep c b| < Real.pi / 4) :
    argStep a b = argStep c b - argStep c a := by
  have hab_le : |argStep a b| ≤ Real.pi := by
    rw [argStep_eq_arg]
    exact 𝔸                     (b / a)
  have hS_lt : |argStep a b - (argStep c b - argStep c a)| < 2 * Real.pi := by
    have h1 := abs_sub (argStep a b) (argStep c b - argStep c a)
    have h2 := abs_sub (argStep c b) (argStep c a)
    linarith [𝓱          ]
  have hexp1 : 𝓁           (((argStep a b - (argStep c b - argStep c a) : ℝ) : ℂ) * Complex.I) = 1 := by
    simp only [𝓣                 , sub_mul, 𝓨              ,
      exp_I_mul_argStep ha hb, exp_I_mul_argStep hc hb, exp_I_mul_argStep hc ha]
    have hna : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr ha).ne'
    have hnb : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hb).ne'
    have hnc : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hc).ne'
    simp only [norm_div, 𝓗                 ]
    field_simp [ha, hb, hc, hna, hnb, hnc]
  linarith [real_eq_zero_of_exp_eq_one_of_abs_lt hexp1 hS_lt]

/-- Discrete `N × N` grid homotopy invariance of `argStep` around `[0, 1]²`. -/
lemma grid_argStep_homotopy {E : ℝ × ℝ → ℂ} {N : ℕ} (hN : 0 < N)
    (hE_ne : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, E p ≠ 0)
    (hstep : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      dist p q ≤ 1 / (N : ℝ) → ‖E q - E p‖ < ‖E p‖ / 2) :
    (∑ i ∈ 𝒴            N, argStep (E ((i : ℝ) / N, 0)) (E (((i + 1 : ℕ) : ℝ) / N, 0))) +
    (∑ j ∈ 𝒴            N, argStep (E (1, (j : ℝ) / N)) (E (1, ((j + 1 : ℕ) : ℝ) / N))) =
    (∑ j ∈ 𝒴            N, argStep (E (0, (j : ℝ) / N)) (E (0, ((j + 1 : ℕ) : ℝ) / N))) +
    (∑ i ∈ 𝒴            N, argStep (E ((i : ℝ) / N, 1)) (E (((i + 1 : ℕ) : ℝ) / N, 1))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := 𝓙.mpr            hN
  let pt : ℕ → ℕ → ℝ × ℝ := fun i j => ((i : ℝ) / N, (j : ℝ) / N)
  have hpt_mem : ∀ i j, i ≤ N → j ≤ N → pt i j ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    intro i j hi hj
    refine ⟨⟨by positivity, (div_le_one hNpos).mpr (by exact_mod_cast hi)⟩,
      ⟨by positivity, (div_le_one hNpos).mpr (by exact_mod_cast hj)⟩⟩
  have hdist_h : ∀ i j, dist (pt i j) (pt (i + 1) j) ≤ 1 / (N : ℝ) := by
    intro i j
    rw [Prod.dist_eq, 𝓏           , 𝓏           , sub_self, abs_zero]
    have heq : (i : ℝ) / N - ((i + 1 : ℕ) : ℝ) / N = -(1 / (N : ℝ)) := by push_cast; ring
    rw [heq, abs_neg, abs_of_pos (one_div_pos.mpr hNpos), max_eq_left (one_div_pos.mpr hNpos).le]
  have hdist_v : ∀ i j, dist (pt i j) (pt i (j + 1)) ≤ 1 / (N : ℝ) := by
    intro i j
    rw [Prod.dist_eq, 𝓏           , 𝓏           , sub_self, abs_zero]
    have heq : (j : ℝ) / N - ((j + 1 : ℕ) : ℝ) / N = -(1 / (N : ℝ)) := by push_cast; ring
    rw [heq, abs_neg, abs_of_pos (one_div_pos.mpr hNpos), max_eq_right (one_div_pos.mpr hNpos).le]
  have hcell : ∀ i < N, ∀ j < N,
      (argStep (E (pt i j)) (E (pt (i + 1) j)) - argStep (E (pt i (j + 1))) (E (pt (i + 1) (j + 1)))) +
      (argStep (E (pt (i + 1) j)) (E (pt (i + 1) (j + 1))) - argStep (E (pt i j)) (E (pt i (j + 1)))) = 0 := by
    intro i hi j hj
    have h00 := hpt_mem i j hi.le hj.le
    have h10 := hpt_mem (i + 1) j hi hj.le
    have h11 := hpt_mem (i + 1) (j + 1) hi hj
    have h01 := hpt_mem i (j + 1) hi.le hj
    have ha := hE_ne _ h00; have hb := hE_ne _ h10; have hc := hE_ne _ h11; have hd := hE_ne _ h01
    have hab := (abs_argStep_lt_pi_div_four ha (hstep _ h00 _ h10 (hdist_h i j))).1
    have hbc := (abs_argStep_lt_pi_div_four hb (hstep _ h10 _ h11 (hdist_v (i + 1) j))).1
    have hcd := (abs_argStep_lt_pi_div_four hc (hstep _ h11 _ h01 (by rw [dist_comm]; exact hdist_h i (j + 1)))).1
    have hda := (abs_argStep_lt_pi_div_four hd (hstep _ h01 _ h00 (by rw [dist_comm]; exact hdist_v i j))).1
    have hdc := (abs_argStep_lt_pi_div_four hd (hstep _ h01 _ h11 (hdist_h i (j + 1)))).1
    have had := (abs_argStep_lt_pi_div_four ha (hstep _ h00 _ h01 (hdist_v i j))).1
    have hsq := argStep_square_eq_zero ha hb hc hd hab hbc hcd hda
    have hrev1 := argStep_antisymm hd hc hdc hcd
    have hrev2 := argStep_antisymm ha hd had hda
    linarith
  have hsum0 : ∑ i ∈ 𝒴            N, ∑ j ∈ 𝒴            N,
      ((argStep (E (pt i j)) (E (pt (i + 1) j)) - argStep (E (pt i (j + 1))) (E (pt (i + 1) (j + 1)))) +
       (argStep (E (pt (i + 1) j)) (E (pt (i + 1) (j + 1))) - argStep (E (pt i j)) (E (pt i (j + 1))))) = 0 := by
    refine 𝒸                  fun i hi => 𝒸                  fun j hj =>
      hcell i (𝒿.mp                hi) j (𝒿.mp                hj)
  simp_rw [𝒱                     ] at hsum0
  have htele1 : ∑ i ∈ 𝒴            N, ∑ j ∈ 𝒴            N,
      (argStep (E (pt i j)) (E (pt (i + 1) j)) - argStep (E (pt i (j + 1))) (E (pt (i + 1) (j + 1)))) =
      (∑ i ∈ 𝒴            N, argStep (E (pt i 0)) (E (pt (i + 1) 0))) -
      (∑ i ∈ 𝒴            N, argStep (E (pt i N)) (E (pt (i + 1) N))) := by
    rw [← 𝓺                     ]
    refine 𝒳                rfl fun i _ => ?_
    exact 𝔾                     (fun j => argStep (E (pt i j)) (E (pt (i + 1) j))) N
  have htele2 : ∑ i ∈ 𝒴            N, ∑ j ∈ 𝒴            N,
      (argStep (E (pt (i + 1) j)) (E (pt (i + 1) (j + 1))) - argStep (E (pt i j)) (E (pt i (j + 1)))) =
      (∑ j ∈ 𝒴            N, argStep (E (pt N j)) (E (pt N (j + 1)))) -
      (∑ j ∈ 𝒴            N, argStep (E (pt 0 j)) (E (pt 0 (j + 1)))) := by
    rw [𝓰              , ← 𝓺                     ]
    refine 𝒳                rfl fun j _ => ?_
    exact 𝔂                    (fun i => argStep (E (pt i j)) (E (pt i (j + 1)))) N
  rw [htele1, htele2] at hsum0
  have hN1 : (N : ℝ) / (N : ℝ) = 1 := div_self hNpos.ne'
  simp only [pt, 𝓛            , zero_div, hN1] at hsum0
  linarith

/-- Discrete argument sum of `γ : ℝ → ℂ` over `N` uniform steps on `[0, 1]`. -/
noncomputable def gridSum (γ : ℝ → ℂ) (N : ℕ) : ℝ :=
  ∑ i ∈ 𝒴            N, argStep (γ ((i : ℝ) / N)) (γ (((i + 1 : ℕ) : ℝ) / N))

/-- Step fineness predicate for `γ` on `[0, 1]`. -/
def IsFineN (γ : ℝ → ℂ) (N : ℕ) : Prop :=
  0 < N ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| ≤ 1 / (N : ℝ) →
    ‖γ t - γ s‖ < ‖γ s‖ / 2

lemma exists_isFineN {γ : ℝ → ℂ} (hcont : ContinuousOn γ (Icc 0 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0) : ∃ N, IsFineN γ N := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ (continuous_norm.comp_continuousOn hcont)
  have hm_pos : 0 < ‖γ t₀‖ := norm_pos_iff.mpr (hne t₀ ht₀)
  have hunif : UniformContinuousOn γ (Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (‖γ t₀‖ / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, 𝓛            ] at hN
    linarith [one_div_pos.mpr hδ_pos]
  refine ⟨N, hNpos, fun s hs t ht hst => ?_⟩
  have hdist_lt : dist t s < δ := by
    rw [𝓏           , abs_sub_comm]
    have h1 : 1 / (N : ℝ) < δ := by
      rw [div_lt_iff₀ (𝓙.mpr            hNpos)]
      have := (div_lt_iff₀ hδ_pos).mp hN
      linarith
    exact lt_of_le_of_lt hst h1
  have hlt := hδ t ht s hs hdist_lt
  rw [dist_eq_norm] at hlt
  have hle : ‖γ t₀‖ ≤ ‖γ s‖ := hmin hs
  linarith

lemma gridSum_mul_eq {γ : ℝ → ℂ} {N M : ℕ} (hfine : IsFineN γ N) (hM : 0 < M)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0) :
    gridSum γ (N * M) = gridSum γ N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := 𝓙.mpr            hfine.1
  have hMpos : (0 : ℝ) < (M : ℝ) := 𝓙.mpr            hM
  have hNMpos : (0 : ℝ) < ((N * M : ℕ) : ℝ) := 𝓙.mpr            (Nat.mul_pos hfine.1 hM)
  -- Split range (N * M) into double sum over i < N, r < M
  have hsplit : gridSum γ (N * M) =
      ∑ i ∈ 𝒴            N, ∑ r ∈ 𝒴            M,
        argStep (γ (((i * M + r : ℕ) : ℝ) / (N * M : ℕ)))
                (γ (((i * M + (r + 1) : ℕ) : ℝ) / (N * M : ℕ))) := by
    unfold gridSum
    rw [← 𝕀                  ]
    refine 𝓐               (fun k => (k / M, k % M)) ?_ ?_ ?_ ?_
    · intro k hk
      rw [𝒿               ] at hk
      rw [𝔊                 , 𝒿               , 𝒿               ]
      exact ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]), Nat.mod_lt k hM⟩
    · intro k₁ _ k₂ _ heq
      have h1 := congr_arg Prod.fst heq
      have h2 := congr_arg Prod.snd heq
      dsimp only at h1 h2
      have hk1 := 𝓵               k₁ M
      have hk2 := 𝓵               k₂ M
      rw [h1, h2] at hk1
      omega
    · rintro ⟨i, r⟩ hir
      rw [𝕌             , 𝔊                 , 𝒿               , 𝒿               ] at hir
      refine ⟨i * M + r, 𝒿.mpr                ?_, ?_⟩
      · nlinarith
      · ext
        · dsimp only
          rw [mul_comm i M, Nat.mul_add_div hM, Nat.div_eq_of_lt hir.2, add_zero]
        · dsimp only
          rw [mul_comm i M, Nat.mul_add_mod, Nat.mod_eq_of_lt hir.2]
    · intro k _
      have hkm : k / M * M + k % M = k := by rw [mul_comm]; exact 𝓵               k M
      have hkm1 : k / M * M + (k % M + 1) = k + 1 := by omega
      simp only [hkm, hkm1]
  rw [hsplit]
  unfold gridSum
  refine 𝒳                rfl fun i hi => ?_
  have hiN : i < N := 𝒿.mp                hi
  let s₀ : ℝ := (i : ℝ) / N
  have hs₀ : s₀ ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hNpos).mpr (by exact_mod_cast hiN.le)⟩
  have hmem : ∀ r ≤ M, (((i * M + r : ℕ) : ℝ) / (N * M : ℕ)) ∈ Icc (0 : ℝ) 1 := by
    intro r hr
    refine ⟨by positivity, (div_le_one hNMpos).mpr ?_⟩
    exact_mod_cast (show i * M + r ≤ N * M by nlinarith)
  have hclose : ∀ r ≤ M, |argStep (γ s₀) (γ (((i * M + r : ℕ) : ℝ) / (N * M : ℕ)))| < Real.pi / 4 := by
    intro r hr
    have hdiff : |s₀ - (((i * M + r : ℕ) : ℝ) / (N * M : ℕ))| ≤ 1 / (N : ℝ) := by
      have heq : s₀ - (((i * M + r : ℕ) : ℝ) / (N * M : ℕ)) = -((r : ℝ) / ((N : ℝ) * (M : ℝ))) := by
        simp only [s₀, 𝓪           , 𝔄           ]; field_simp [hNpos.ne', hMpos.ne']; ring
      rw [heq, abs_neg, abs_of_nonneg (by positivity)]
      rw [div_le_div_iff₀ (by positivity) hNpos]
      have hrM : (r : ℝ) ≤ (M : ℝ) := by exact_mod_cast hr
      nlinarith
    exact (abs_argStep_lt_pi_div_four (hne s₀ hs₀) (hfine.2 s₀ hs₀ _ (hmem r hr) hdiff)).1
  have hterm : ∀ r ∈ 𝒴            M,
      argStep (γ (((i * M + r : ℕ) : ℝ) / (N * M : ℕ)))
              (γ (((i * M + (r + 1) : ℕ) : ℝ) / (N * M : ℕ))) =
      argStep (γ s₀) (γ (((i * M + (r + 1) : ℕ) : ℝ) / (N * M : ℕ))) -
      argStep (γ s₀) (γ (((i * M + r : ℕ) : ℝ) / (N * M : ℕ))) := by
    intro r hr
    have hrM : r < M := 𝒿.mp                hr
    exact argStep_triangle (hne _ (hmem r hrM.le)) (hne _ (hmem (r + 1) hrM)) (hne s₀ hs₀)
      (hclose r hrM.le) (hclose (r + 1) hrM)
  rw [𝒳                rfl hterm, 𝔂                    (fun r => argStep (γ s₀) (γ (((i * M + r : ℕ) : ℝ) / (N * M : ℕ)))) M]
  have h0 : (((i * M + 0 : ℕ) : ℝ) / (N * M : ℕ)) = s₀ := by
    simp only [add_zero, 𝔄           , s₀]; field_simp [hNpos.ne', hMpos.ne']
  have h1 : (((i * M + M : ℕ) : ℝ) / (N * M : ℕ)) = (((i + 1 : ℕ) : ℝ) / N) := by
    simp only [𝓪           , 𝔄           ]; field_simp [hNpos.ne', hMpos.ne']; ring
  rw [h0, h1, argStep_self (hne s₀ hs₀), sub_zero]

/-- Well-defined total continuous argument change of a nonvanishing continuous path on `[0, 1]`. -/
noncomputable def totalArg (γ : ℝ → ℂ) : ℝ :=
  if h : ∃ N, IsFineN γ N then gridSum γ (Classical.choose h) else 0

lemma totalArg_eq_gridSum {γ : ℝ → ℂ} {N : ℕ} (hfine : IsFineN γ N)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0) : totalArg γ = gridSum γ N := by
  have hex : ∃ M, IsFineN γ M := ⟨N, hfine⟩
  simp only [totalArg, dif_pos hex]
  set M := Classical.choose hex
  have hM : IsFineN γ M := Classical.choose_spec hex
  calc gridSum γ M = gridSum γ (M * N) := (gridSum_mul_eq hM hfine.1 hne).symm
    _ = gridSum γ (N * M) := by rw [mul_comm]
    _ = gridSum γ N := gridSum_mul_eq hfine hM.1 hne

lemma totalArg_neg {γ : ℝ → ℂ} (hcont : ContinuousOn γ (Icc 0 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0) : totalArg (fun t => -γ t) = totalArg γ := by
  obtain ⟨N, hfine⟩ := exists_isFineN hcont hne
  have hfine' : IsFineN (fun t => -γ t) N := by
    refine ⟨hfine.1, fun s hs t ht hst => ?_⟩
    have heq : -γ t - -γ s = -(γ t - γ s) := by ring
    rw [heq, norm_neg, norm_neg]
    exact hfine.2 s hs t ht hst
  have hne' : ∀ t ∈ Icc (0 : ℝ) 1, -γ t ≠ 0 := fun t ht => neg_ne_zero.mpr (hne t ht)
  rw [totalArg_eq_gridSum hfine' hne', totalArg_eq_gridSum hfine hne]
  unfold gridSum
  exact 𝒳                rfl fun i _ => argStep_neg _ _

lemma exp_I_mul_totalArg {γ : ℝ → ℂ} (hcont : ContinuousOn γ (Icc 0 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0) :
    𝓁           ((totalArg γ : ℂ) * Complex.I) = (γ 1 / γ 0) / (‖γ 1 / γ 0‖ : ℂ) := by
  obtain ⟨N, hfine⟩ := exists_isFineN hcont hne
  rw [totalArg_eq_gridSum hfine hne]
  have hNpos : (0 : ℝ) < (N : ℝ) := 𝓙.mpr            hfine.1
  have hmem : ∀ m ≤ N, ((m : ℝ) / N) ∈ Icc (0 : ℝ) 1 := fun m hm =>
    ⟨by positivity, (div_le_one hNpos).mpr (by exact_mod_cast hm)⟩
  have hind : ∀ m ≤ N,
      𝓁           (((∑ i ∈ 𝒴            m,
          argStep (γ ((i : ℝ) / N)) (γ (((i + 1 : ℕ) : ℝ) / N)) : ℝ) : ℂ) * Complex.I) =
      (γ ((m : ℝ) / N) / γ 0) / (‖γ ((m : ℝ) / N) / γ 0‖ : ℂ) := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : γ 0 ≠ 0 := hne 0 (left_mem_Icc.mpr zero_le_one)
      simp [div_self h0]
    | succ m ih =>
      intro hm
      rw [𝔹                    , 𝓥                 , add_mul, 𝓩              , ih (𝔖                 hm)]
      have h0 := hne 0 (left_mem_Icc.mpr zero_le_one)
      have ha := hne _ (hmem m (𝔖                 hm))
      have hb := hne _ (hmem (m + 1) hm)
      rw [exp_I_mul_argStep ha hb]
      have hn0 : (‖γ 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h0).ne'
      have hna : (‖γ ((m : ℝ) / N)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr ha).ne'
      have hnb : (‖γ (((m + 1 : ℕ) : ℝ) / N)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hb).ne'
      simp only [norm_div, 𝓗                 ]
      field_simp [h0, ha, hb, hn0, hna, hnb]
  have hres := hind N le_rfl
  rw [div_self hNpos.ne'] at hres
  exact hres

/-- `totalArg γ` differs from `(γ 1).arg - (γ 0).arg` by an integer multiple of `2π`. -/
lemma exists_int_totalArg_eq_sub_arg {γ : ℝ → ℂ} (hcont : ContinuousOn γ (Icc 0 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0) :
    ∃ k : ℤ, totalArg γ = (γ 1).arg - (γ 0).arg + 2 * Real.pi * (k : ℝ) := by
  have h0 : γ 0 ≠ 0 := hne 0 (left_mem_Icc.mpr zero_le_one)
  have h1 : γ 1 ≠ 0 := hne 1 (right_mem_Icc.mpr zero_le_one)
  have hexp : 𝓁           (((totalArg γ - ((γ 1).arg - (γ 0).arg) : ℝ) : ℂ) * Complex.I) = 1 := by
    simp only [𝓣                 , sub_mul, 𝓨              , exp_I_mul_totalArg hcont hne]
    have he0 : 𝓁           (((γ 0).arg : ℂ) * Complex.I) = γ 0 / (‖γ 0‖ : ℂ) := by
      rw [eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h0).ne'), mul_comm]
      exact 𝓂                              (γ 0)
    have he1 : 𝓁           (((γ 1).arg : ℂ) * Complex.I) = γ 1 / (‖γ 1‖ : ℂ) := by
      rw [eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h1).ne'), mul_comm]
      exact 𝓂                              (γ 1)
    rw [he0, he1]
    have hn0 : (‖γ 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h0).ne'
    have hn1 : (‖γ 1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h1).ne'
    simp only [norm_div, 𝓗                 ]
    field_simp [h0, h1, hn0, hn1]
  rcases 𝓹.mp                      hexp with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hEq : totalArg γ - ((γ 1).arg - (γ 0).arg) = 2 * Real.pi * (k : ℝ) := by
    have hmul : ((totalArg γ - ((γ 1).arg - (γ 0).arg) : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I := by
      rw [hk]; push_cast; ring
    exact 𝓸                        (mul_right_cancel₀ Complex.I_ne_zero hmul)
  linarith

/-- Half-plane tournament bit of a nonzero complex vector. -/
noncomputable def argBit (z : ℂ) : ℤ := if 0 < z.arg then 1 else 0

lemma arg_neg_eq {z : ℂ} (hz : z ≠ 0) :
    (-z).arg = if 0 < z.arg then z.arg - Real.pi else z.arg + Real.pi := by
  have hmem := 𝓠                   z
  have hmem' := 𝓠                   (-z)
  have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz).ne'
  have hez : 𝓁           ((z.arg : ℂ) * Complex.I) = z / (‖z‖ : ℂ) := by
    rw [eq_div_iff hnz, mul_comm]; exact 𝓂                              z
  have henz : 𝓁           (((-z).arg : ℂ) * Complex.I) = (-z) / (‖z‖ : ℂ) := by
    rw [← norm_neg z, eq_div_iff (by simpa using hnz), mul_comm]
    exact 𝓂                              (-z)
  by_cases hpos : 0 < z.arg
  · simp only [if_pos hpos]
    have hlt : |(-z).arg - (z.arg - Real.pi)| < 2 * Real.pi := by
      rw [abs_lt]; constructor <;> linarith [hmem.1, hmem.2, hmem'.1, hmem'.2]
    have hexp : 𝓁           ((((-z).arg - (z.arg - Real.pi) : ℝ) : ℂ) * Complex.I) = 1 := by
      simp only [𝓣                 , sub_mul, 𝓨              , henz, hez, 𝓽                   ]
      field_simp [hz, hnz]
    linarith [real_eq_zero_of_exp_eq_one_of_abs_lt hexp hlt]
  · simp only [if_neg hpos]
    have hlt : |(-z).arg - (z.arg + Real.pi)| < 2 * Real.pi := by
      rw [abs_lt]; constructor <;> linarith [hmem.1, hmem.2, hmem'.1, hmem'.2]
    have hexp : 𝓁           ((((-z).arg - (z.arg + Real.pi) : ℝ) : ℂ) * Complex.I) = 1 := by
      simp only [𝓣                 , 𝓥                 , sub_mul, add_mul,
        𝓨              , 𝓩              , henz, hez, 𝓽                   ]
      field_simp [hz, hnz]
    linarith [real_eq_zero_of_exp_eq_one_of_abs_lt hexp hlt]

lemma arg_sub_arg_neg {z : ℂ} (hz : z ≠ 0) :
    z.arg - (-z).arg = Real.pi * (2 * (argBit z : ℝ) - 1) ∧ argBit (-z) = 1 - argBit z := by
  have hmem := 𝓠                   z
  dsimp only [argBit]
  rw [arg_neg_eq hz]
  by_cases hpos : 0 < z.arg
  · have hle : ¬ (0 < z.arg - Real.pi) := by linarith [hmem.2]
    rw [if_pos hpos, if_pos hpos, if_neg hle]
    constructor
    · push_cast; ring
    · norm_num
  · have hgt : 0 < z.arg + Real.pi := by linarith [hmem.1]
    rw [if_neg hpos, if_neg hpos, if_pos hgt]
    constructor
    · push_cast; ring
    · norm_num

/-- Square homotopy on `[0, 1]²` for a continuous nonvanishing map `E : ℝ × ℝ → ℂ`. -/
lemma totalArg_square_homotopy {E : ℝ × ℝ → ℂ}
    (hcont : ContinuousOn E (Icc 0 1 ×ˢ Icc 0 1))
    (hne : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, E p ≠ 0) :
    totalArg (fun s => E (s, 0)) + totalArg (fun t => E (1, t)) =
    totalArg (fun t => E (0, t)) + totalArg (fun s => E (s, 1)) := by
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨p₀, hp₀, hmin⟩ := hcomp.exists_isMinOn
    ⟨(0, 0), left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one⟩
    (continuous_norm.comp_continuousOn hcont)
  have hm_pos : 0 < ‖E p₀‖ := norm_pos_iff.mpr (hne p₀ hp₀)
  have hunif : UniformContinuousOn E (Icc 0 1 ×ˢ Icc 0 1) :=
    hcomp.uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (‖E p₀‖ / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, 𝓛            ] at hN
    linarith [one_div_pos.mpr hδ_pos]
  have hstep : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      dist p q ≤ 1 / (N : ℝ) → ‖E q - E p‖ < ‖E p‖ / 2 := by
    intro p hp q hq hpq
    have h1 : 1 / (N : ℝ) < δ := by
      rw [div_lt_iff₀ (𝓙.mpr            hNpos)]
      linarith [(div_lt_iff₀ hδ_pos).mp hN]
    have hlt := hδ q hq p hp (by rw [dist_comm]; exact lt_of_le_of_lt hpq h1)
    rw [dist_eq_norm] at hlt
    have hle : ‖E p₀‖ ≤ ‖E p‖ := hmin hp
    linarith
  have hfine_b : IsFineN (fun s => E (s, 0)) N :=
    ⟨hNpos, fun s hs t ht hst => hstep (s, 0) ⟨hs, left_mem_Icc.mpr zero_le_one⟩
      (t, 0) ⟨ht, left_mem_Icc.mpr zero_le_one⟩ (by simpa [Prod.dist_eq, 𝓏           ] using hst)⟩
  have hfine_t : IsFineN (fun s => E (s, 1)) N :=
    ⟨hNpos, fun s hs t ht hst => hstep (s, 1) ⟨hs, right_mem_Icc.mpr zero_le_one⟩
      (t, 1) ⟨ht, right_mem_Icc.mpr zero_le_one⟩ (by simpa [Prod.dist_eq, 𝓏           ] using hst)⟩
  have hfine_l : IsFineN (fun t => E (0, t)) N :=
    ⟨hNpos, fun s hs t ht hst => hstep (0, s) ⟨left_mem_Icc.mpr zero_le_one, hs⟩
      (0, t) ⟨left_mem_Icc.mpr zero_le_one, ht⟩ (by simpa [Prod.dist_eq, 𝓏           ] using hst)⟩
  have hfine_r : IsFineN (fun t => E (1, t)) N :=
    ⟨hNpos, fun s hs t ht hst => hstep (1, s) ⟨right_mem_Icc.mpr zero_le_one, hs⟩
      (1, t) ⟨right_mem_Icc.mpr zero_le_one, ht⟩ (by simpa [Prod.dist_eq, 𝓏           ] using hst)⟩
  rw [totalArg_eq_gridSum hfine_b (fun s hs => hne (s, 0) ⟨hs, left_mem_Icc.mpr zero_le_one⟩),
      totalArg_eq_gridSum hfine_r (fun t ht => hne (1, t) ⟨right_mem_Icc.mpr zero_le_one, ht⟩),
      totalArg_eq_gridSum hfine_l (fun t ht => hne (0, t) ⟨left_mem_Icc.mpr zero_le_one, ht⟩),
      totalArg_eq_gridSum hfine_t (fun s hs => hne (s, 1) ⟨hs, right_mem_Icc.mpr zero_le_one⟩)]
  exact grid_argStep_homotopy hNpos hne hstep

/-! #### 2B: Van Kampen Mod-2 Coboundary Obstruction for `K₅` and `K₃,₃` -/

/-- Unordered canonical orientation of a pair of distinct vertices. -/
def symPair {n : ℕ} (x y : Fin n) : Fin n × Fin n :=
  if x < y then (x, y) else (y, x)

lemma symPair_comm {n : ℕ} {x y : Fin n} (hne : x ≠ y) : symPair x y = symPair y x := by
  unfold symPair
  by_cases h : x < y
  · simp [h, not_lt_of_gt h]
  · have h' : y < x := lt_of_le_of_ne (le_of_not_gt h) hne.symm
    simp [h, h']

/-- Core Van Kampen mod-2 obstruction: given a planar drawing of `G`, there exist a
tournament `b` on `Fin n` and winding integers `k` on `(edge, non-incident vertex)` pairs
whose coboundary vanishes mod 2 on every pair of vertex-disjoint edges. -/
lemma planar_vanKampen_coboundary {n : ℕ} {G : SimpleGraph (Fin n)} (hPl : Planar G) :
    ∃ (b : Fin n → Fin n → ZMod 2) (k : (Fin n × Fin n) → Fin n → ZMod 2),
      (∀ x y : Fin n, x ≠ y → b x y + b y x = 1) ∧
      ∀ (e f : Fin n × Fin n),
        e.1 < e.2 → G.Adj e.1 e.2 → f.1 < f.2 → G.Adj f.1 f.2 →
        e.1 ≠ f.1 → e.1 ≠ f.2 → e.2 ≠ f.1 → e.2 ≠ f.2 →
        b e.1 f.1 + b e.2 f.1 + b e.1 f.2 + b e.2 f.2 +
          k e f.1 + k e f.2 + k f e.1 + k f e.2 = 0 := by
  rcases hPl with ⟨v, p, hv_inj, hp, hp_disj⟩
  let bZ : Fin n → Fin n → ℤ := fun x y => argBit (toC (v x) - toC (v y))
  let b : Fin n → Fin n → ZMod 2 := fun x y => (bZ x y : ZMod 2)
  have htoC_ne : ∀ {x y : Fin n}, x ≠ y → toC (v x) - toC (v y) ≠ 0 := fun hne h =>
    hne (hv_inj (toC_injective (sub_eq_zero.mp h)))
  have hb_tour : ∀ x y : Fin n, x ≠ y → b x y + b y x = 1 := by
    intro x y hxy
    have hneg : toC (v y) - toC (v x) = -(toC (v x) - toC (v y)) := by ring
    have hbit := (arg_sub_arg_neg (htoC_ne hxy)).2
    dsimp only [b, bZ]
    rw [hneg, hbit]
    push_cast
    ring
  -- For each edge e and non-incident vertex z, choose integer kZ(e, z) with A(e, z) = Δarg + 2π kZ
  have hk_ex : ∀ (e : Edge G) (z : Fin n), z ≠ e.val.1 → z ≠ e.val.2 →
      ∃ m : ℤ, totalArg (fun s => toC (p e s) - toC (v z)) =
        (toC (v e.val.2) - toC (v z)).arg - (toC (v e.val.1) - toC (v z)).arg + 2 * Real.pi * (m : ℝ) := by
    intro e z hz1 hz2
    have hcont : ContinuousOn (fun s => toC (p e s) - toC (v z)) (Icc 0 1) :=
      (toC_continuous.comp_continuousOn (hp e).1).sub continuousOn_const
    have hne : ∀ s ∈ Icc (0 : ℝ) 1, toC (p e s) - toC (v z) ≠ 0 := by
      intro s hs h0
      have hpe : p e s = v z := toC_injective (sub_eq_zero.mp h0)
      rcases eq_or_lt_of_le hs.1 with rfl | hlt0
      · rw [(hp e).2.2.1] at hpe; exact hz1 (hv_inj hpe).symm
      · rcases eq_or_lt_of_le hs.2 with rfl | hlt1
        · rw [(hp e).2.2.2.1] at hpe; exact hz2 (hv_inj hpe).symm
        · exact 𝒬.mp                 (hp e).2.2.2.2 ⟨s, ⟨hlt0, hlt1⟩, hpe⟩ ⟨z, rfl⟩
    obtain ⟨m, hm⟩ := exists_int_totalArg_eq_sub_arg hcont hne
    rw [(hp e).2.2.1, (hp e).2.2.2.1] at hm
    exact ⟨m, hm⟩
  let kZ : (Fin n × Fin n) → Fin n → ℤ := fun uv z =>
    if h : uv.1 < uv.2 ∧ G.Adj uv.1 uv.2 ∧ z ≠ uv.1 ∧ z ≠ uv.2 then
      Classical.choose (hk_ex ⟨uv, h.1, h.2.1⟩ z h.2.2.1 h.2.2.2)
    else 0
  refine ⟨b, fun uv z => (kZ uv z : ZMod 2), hb_tour, ?_⟩
  intro e f he_lt he_adj hf_lt hf_adj h11 h12 h21 h22
  let e' : Edge G := ⟨e, he_lt, he_adj⟩
  let f' : Edge G := ⟨f, hf_lt, hf_adj⟩
  have hef_ne : e' ≠ f' := fun h => h11 (congr_arg (fun x : Edge G => x.val.1) h)
  -- Homotopy on [0, 1]² for E(s, t) = toC (p e' s) - toC (p f' t)
  let E : ℝ × ℝ → ℂ := fun q => toC (p e' q.1) - toC (p f' q.2)
  have hE_cont : ContinuousOn E (Icc 0 1 ×ˢ Icc 0 1) :=
    ((toC_continuous.comp_continuousOn (hp e').1).comp continuousOn_fst (fun q hq => hq.1)).sub
    ((toC_continuous.comp_continuousOn (hp f').1).comp continuousOn_snd (fun q hq => hq.2))
  have hE_ne : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, E q ≠ 0 := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩ h0
    have hpef : p e' s = p f' t := toC_injective (sub_eq_zero.mp h0)
    by_cases hs0 : s = 0
    · rw [hs0, (hp e').2.2.1] at hpef
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rw [(hp f').2.2.1] at hpef; exact h11 (hv_inj hpef)
      · rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · rw [(hp f').2.2.2.1] at hpef; exact h12 (hv_inj hpef)
        · exact 𝒬.mp                 (hp f').2.2.2.2 ⟨t, ⟨ht0, ht1⟩, hpef.symm⟩ ⟨e.1, rfl⟩
    · by_cases hs1 : s = 1
      · rw [hs1, (hp e').2.2.2.1] at hpef
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · rw [(hp f').2.2.1] at hpef; exact h21 (hv_inj hpef)
        · rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · rw [(hp f').2.2.2.1] at hpef; exact h22 (hv_inj hpef)
          · exact 𝒬.mp                 (hp f').2.2.2.2 ⟨t, ⟨ht0, ht1⟩, hpef.symm⟩ ⟨e.2, rfl⟩
      · have hs_oo : s ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · rw [(hp f').2.2.1] at hpef
          exact 𝒬.mp                 (hp e').2.2.2.2 ⟨s, hs_oo, hpef⟩ ⟨f.1, rfl⟩
        · rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · rw [(hp f').2.2.2.1] at hpef
            exact 𝒬.mp                 (hp e').2.2.2.2 ⟨s, hs_oo, hpef⟩ ⟨f.2, rfl⟩
          · exact 𝒬.mp                 (hp_disj e' f' hef_ne)
              ⟨s, hs_oo, rfl⟩ ⟨t, ⟨ht0, ht1⟩, hpef.symm⟩
  have hhom := totalArg_square_homotopy hE_cont hE_ne
  -- Identify the 4 sides with A(e', f.1), A(f', e.2), A(f', e.1), A(e', f.2)
  have hbot : (fun s => E (s, 0)) = (fun s => toC (p e' s) - toC (v f.1)) := by
    ext s; simp [E, f', (hp f').2.2.1]
  have htop : (fun s => E (s, 1)) = (fun s => toC (p e' s) - toC (v f.2)) := by
    ext s; simp [E, f', (hp f').2.2.2.1]
  have hleft : totalArg (fun t => E (0, t)) = totalArg (fun t => toC (p f' t) - toC (v e.1)) := by
    have heq : (fun t => E (0, t)) = (fun t => -(toC (p f' t) - toC (v e.1))) := by
      ext t; simp [E, e', (hp e').2.2.1]
    rw [heq]
    exact totalArg_neg ((toC_continuous.comp_continuousOn (hp f').1).sub continuousOn_const)
      (fun t ht => neg_ne_zero.mp (by simpa [E, e', (hp e').2.2.1] using hE_ne (0, t) ⟨left_mem_Icc.mpr zero_le_one, ht⟩))
  have hright : totalArg (fun t => E (1, t)) = totalArg (fun t => toC (p f' t) - toC (v e.2)) := by
    have heq : (fun t => E (1, t)) = (fun t => -(toC (p f' t) - toC (v e.2))) := by
      ext t; simp [E, e', (hp e').2.2.2.1]
    rw [heq]
    exact totalArg_neg ((toC_continuous.comp_continuousOn (hp f').1).sub continuousOn_const)
      (fun t ht => neg_ne_zero.mp (by simpa [E, e', (hp e').2.2.2.1] using hE_ne (1, t) ⟨right_mem_Icc.mpr zero_le_one, ht⟩))
  rw [hbot, htop, hleft, hright] at hhom
  -- Expand each side using kZ
  have hk_ef1 : totalArg (fun s => toC (p e' s) - toC (v f.1)) =
      (toC (v e.2) - toC (v f.1)).arg - (toC (v e.1) - toC (v f.1)).arg + 2 * Real.pi * (kZ e f.1 : ℝ) := by
    have hcond : e.1 < e.2 ∧ G.Adj e.1 e.2 ∧ f.1 ≠ e.1 ∧ f.1 ≠ e.2 := ⟨he_lt, he_adj, h11.symm, h21.symm⟩
    simp only [kZ, dif_pos hcond]
    exact Classical.choose_spec (hk_ex e' f.1 h11.symm h21.symm)
  have hk_ef2 : totalArg (fun s => toC (p e' s) - toC (v f.2)) =
      (toC (v e.2) - toC (v f.2)).arg - (toC (v e.1) - toC (v f.2)).arg + 2 * Real.pi * (kZ e f.2 : ℝ) := by
    have hcond : e.1 < e.2 ∧ G.Adj e.1 e.2 ∧ f.2 ≠ e.1 ∧ f.2 ≠ e.2 := ⟨he_lt, he_adj, h12.symm, h22.symm⟩
    simp only [kZ, dif_pos hcond]
    exact Classical.choose_spec (hk_ex e' f.2 h12.symm h22.symm)
  have hk_fe1 : totalArg (fun t => toC (p f' t) - toC (v e.1)) =
      (toC (v f.2) - toC (v e.1)).arg - (toC (v f.1) - toC (v e.1)).arg + 2 * Real.pi * (kZ f e.1 : ℝ) := by
    have hcond : f.1 < f.2 ∧ G.Adj f.1 f.2 ∧ e.1 ≠ f.1 ∧ e.1 ≠ f.2 := ⟨hf_lt, hf_adj, h11, h12⟩
    simp only [kZ, dif_pos hcond]
    exact Classical.choose_spec (hk_ex f' e.1 h11 h12)
  have hk_fe2 : totalArg (fun t => toC (p f' t) - toC (v e.2)) =
      (toC (v f.2) - toC (v e.2)).arg - (toC (v f.1) - toC (v e.2)).arg + 2 * Real.pi * (kZ f e.2 : ℝ) := by
    have hcond : f.1 < f.2 ∧ G.Adj f.1 f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2 := ⟨hf_lt, hf_adj, h21, h22⟩
    simp only [kZ, dif_pos hcond]
    exact Classical.choose_spec (hk_ex f' e.2 h21 h22)
  rw [hk_ef1, hk_ef2, hk_fe1, hk_fe2] at hhom
  -- Rewrite the 4 antisymmetric arg differences via arg_sub_arg_neg
  have ha11 := (arg_sub_arg_neg (htoC_ne h11)).1
  have ha21 := (arg_sub_arg_neg (htoC_ne h21)).1
  have ha12 := (arg_sub_arg_neg (htoC_ne h12)).1
  have ha22 := (arg_sub_arg_neg (htoC_ne h22)).1
  have hneg11 : -(toC (v e.1) - toC (v f.1)) = toC (v f.1) - toC (v e.1) := by ring
  have hneg21 : -(toC (v e.2) - toC (v f.1)) = toC (v f.1) - toC (v e.2) := by ring
  have hneg12 : -(toC (v e.1) - toC (v f.2)) = toC (v f.2) - toC (v e.1) := by ring
  have hneg22 : -(toC (v e.2) - toC (v f.2)) = toC (v f.2) - toC (v e.2) := by ring
  rw [hneg11] at ha11; rw [hneg21] at ha21; rw [hneg12] at ha12; rw [hneg22] at ha22
  have hZ_real : (2 * Real.pi) *
      ((-bZ e.1 f.1 + bZ e.2 f.1 + bZ e.1 f.2 - bZ e.2 f.2 +
        kZ e f.1 - kZ e f.2 - kZ f e.1 + kZ f e.2 : ℤ) : ℝ) = 0 := by
    push_cast
    dsimp only [bZ]
    linarith [hhom, ha11, ha21, ha12, ha22]
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hZ : (-bZ e.1 f.1 + bZ e.2 f.1 + bZ e.1 f.2 - bZ e.2 f.2 +
      kZ e f.1 - kZ e f.2 - kZ f e.1 + kZ f e.2 : ℤ) = 0 := by
    exact_mod_cast (mul_eq_zero.mp hZ_real).resolve_left h2pi_ne
  have hmod := congr_arg (fun z : ℤ => (z : ZMod 2)) hZ
  simp only [Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_zero] at hmod
  -- In ZMod 2, -x = x, so all signs become +
  have hneg2 : ∀ z : ZMod 2, -z = z := fun z => by fin_cases z <;> rfl
  have hsub2 : ∀ x y : ZMod 2, x - y = x + y := fun x y => by rw [sub_eq_add_neg, hneg2]
  simp only [hneg2, hsub2] at hmod
  dsimp only [b]
  convert hmod using 1

private lemma list_map_sum_eq_zero {α : Type*} (l : List α) (f : α → ZMod 2)
    (h : ∀ x ∈ l, f x = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [𝓀            , 𝓒            , h a 𝒲                 , zero_add]
    exact ih fun x hx => h x (𝒦                    _ hx)

private lemma list_map_sum_add {α : Type*} (l : List α) (f g : α → ZMod 2) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [𝓀            , 𝓒            , ih]; ring

private lemma list_map_sum_finset {α ι : Type*} [Fintype ι] (l : List α) (f : α → ι → ZMod 2) :
    (l.map fun x => ∑ i : ι, f x i).sum = ∑ i : ι, (l.map fun x => f x i).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [𝓀            , 𝓒            , ih, 𝒱                     ]

/-- Generic Van Kampen finite-list parity obstruction: if a concrete list `L` of disjoint
edge pairs in `G` has even incidence on every `(edge, vertex)` pair and every unordered
vertex pair `{x, y}`, yet an odd base crossing sum, then `¬ Planar G`. -/
lemma not_planar_of_vanKampen_list {n : ℕ} {G : SimpleGraph (Fin n)}
    (L : List ((Fin n × Fin n) × (Fin n × Fin n)))
    (hvalid : ∀ p ∈ L,
      p.1.1 < p.1.2 ∧ G.Adj p.1.1 p.1.2 ∧ p.2.1 < p.2.2 ∧ G.Adj p.2.1 p.2.2 ∧
      p.1.1 ≠ p.2.1 ∧ p.1.1 ≠ p.2.2 ∧ p.1.2 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2)
    (hk_even : ∀ (e : Fin n × Fin n) (z : Fin n),
      (L.map (fun p =>
        (if p.1 = e ∧ p.2.1 = z then (1 : ℕ) else 0) +
        (if p.1 = e ∧ p.2.2 = z then 1 else 0) +
        (if p.2 = e ∧ p.1.1 = z then 1 else 0) +
        (if p.2 = e ∧ p.1.2 = z then 1 else 0))).sum % 2 = 0)
    (hd_even : ∀ (x y : Fin n), x < y →
      (L.map (fun p =>
        (if symPair p.1.1 p.2.1 = (x, y) then (1 : ℕ) else 0) +
        (if symPair p.1.2 p.2.1 = (x, y) then 1 else 0) +
        (if symPair p.1.1 p.2.2 = (x, y) then 1 else 0) +
        (if symPair p.1.2 p.2.2 = (x, y) then 1 else 0))).sum % 2 = 0)
    (hbase_odd :
      (L.map (fun p =>
        (if p.1.1 < p.2.1 then (1 : ℕ) else 0) +
        (if p.1.2 < p.2.1 then 1 else 0) +
        (if p.1.1 < p.2.2 then 1 else 0) +
        (if p.1.2 < p.2.2 then 1 else 0))).sum % 2 = 1) :
    ¬ Planar G := by
  intro hPl
  obtain ⟨b, k, hb_tour, hcob⟩ := planar_vanKampen_coboundary hPl
  let b₀ : Fin n → Fin n → ZMod 2 := fun x y => if x < y then 1 else 0
  let d : Fin n → Fin n → ZMod 2 := fun x y => b x y + b₀ x y
  have hz2_add_self : ∀ z : ZMod 2, z + z = 0 := fun z => by fin_cases z <;> rfl
  have hd_symm : ∀ x y : Fin n, x ≠ y → d x y = d (symPair x y).1 (symPair x y).2 := by
    intro x y hne
    unfold symPair
    by_cases hlt : x < y
    · simp [hlt]
    · have hgt : y < x := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
      simp only [if_neg hlt]
      have h1 : b x y + b y x = 1 := hb_tour x y hne
      have h2 : b₀ x y + b₀ y x = 1 := by simp [b₀, hlt, hgt]
      have hadd : d x y + d y x = 0 := by
        dsimp only [d]
        calc b x y + b₀ x y + (b y x + b₀ y x)
            = (b x y + b y x) + (b₀ x y + b₀ y x) := by ring
          _ = 1 + 1 := by rw [h1, h2]
          _ = 0 := rfl
      calc d x y = d x y + 0 := (add_zero _).symm
        _ = d x y + (d x y + d y x) := by rw [hadd]
        _ = (d x y + d x y) + d y x := by ring
        _ = 0 + d y x := by rw [hz2_add_self]
        _ = d y x := zero_add _
  have hb_eq : ∀ x y : Fin n, x ≠ y → b x y = b₀ x y + d (symPair x y).1 (symPair x y).2 := by
    intro x y hne
    rw [← hd_symm x y hne]
    dsimp only [d]
    calc b x y = b x y + (b₀ x y + b₀ x y) := by rw [hz2_add_self, add_zero]
      _ = b₀ x y + (b x y + b₀ x y) := by ring
  -- Sum the coboundary relation over L: total is 0
  have hsum_zero : (L.map (fun p =>
      b p.1.1 p.2.1 + b p.1.2 p.2.1 + b p.1.1 p.2.2 + b p.1.2 p.2.2 +
      k p.1 p.2.1 + k p.1 p.2.2 + k p.2 p.1.1 + k p.2 p.1.2)).sum = 0 := by
    refine list_map_sum_eq_zero L _ fun p hp => ?_
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hvalid p hp
    exact hcob p.1 p.2 h1 h2 h3 h4 h5 h6 h7 h8
  -- Split the sum into base part + d part + k part
  have hsplit : (L.map (fun p =>
      b p.1.1 p.2.1 + b p.1.2 p.2.1 + b p.1.1 p.2.2 + b p.1.2 p.2.2 +
      k p.1 p.2.1 + k p.1 p.2.2 + k p.2 p.1.1 + k p.2 p.1.2)).sum =
      (L.map (fun p => b₀ p.1.1 p.2.1 + b₀ p.1.2 p.2.1 + b₀ p.1.1 p.2.2 + b₀ p.1.2 p.2.2)).sum +
      (L.map (fun p =>
        d (symPair p.1.1 p.2.1).1 (symPair p.1.1 p.2.1).2 +
        d (symPair p.1.2 p.2.1).1 (symPair p.1.2 p.2.1).2 +
        d (symPair p.1.1 p.2.2).1 (symPair p.1.1 p.2.2).2 +
        d (symPair p.1.2 p.2.2).1 (symPair p.1.2 p.2.2).2)).sum +
      (L.map (fun p => k p.1 p.2.1 + k p.1 p.2.2 + k p.2 p.1.1 + k p.2 p.1.2)).sum := by
    rw [← list_map_sum_add L, ← list_map_sum_add L]
    congr 1
    refine 𝔎                   fun p hp => ?_
    obtain ⟨_, _, _, _, h5, h6, h7, h8⟩ := hvalid p hp
    rw [hb_eq _ _ h5, hb_eq _ _ h7, hb_eq _ _ h6, hb_eq _ _ h8]
    ring
  -- Helper: casting a Nat list sum to ZMod 2
  have hnat_zmod : ∀ (l : List ℕ), l.sum % 2 = 0 → ((l.sum : ℕ) : ZMod 2) = 0 := by
    intro l h0
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero h0
  -- Vanishing of k-sum
  have hk_zero : (L.map (fun p => k p.1 p.2.1 + k p.1 p.2.2 + k p.2 p.1.1 + k p.2 p.1.2)).sum = 0 := by
    have hrew : ∀ p : (Fin n × Fin n) × (Fin n × Fin n),
        k p.1 p.2.1 + k p.1 p.2.2 + k p.2 p.1.1 + k p.2 p.1.2 =
        ∑ q : (Fin n × Fin n) × Fin n,
          (((if p.1 = q.1 ∧ p.2.1 = q.2 then (1 : ℕ) else 0) +
            (if p.1 = q.1 ∧ p.2.2 = q.2 then 1 else 0) +
            (if p.2 = q.1 ∧ p.1.1 = q.2 then 1 else 0) +
            (if p.2 = q.1 ∧ p.1.2 = q.2 then 1 else 0) : ℕ) : ZMod 2) * k q.1 q.2 := by
      intro p
      have hterm : ∀ (e : Fin n × Fin n) (z : Fin n),
          k e z = ∑ q : (Fin n × Fin n) × Fin n,
            (if e = q.1 ∧ z = q.2 then (1 : ZMod 2) else 0) * k q.1 q.2 := by
        intro e z
        rw [𝒶                    (e, z)]
        · simp
        · intro q _ hq
          have : ¬ (e = q.1 ∧ z = q.2) := fun ⟨h1, h2⟩ => hq (Prod.ext h1.symm h2.symm)
          simp [this]
        · intro h; exact absurd (𝒜               _) h
      conv_lhs => rw [hterm p.1 p.2.1, hterm p.1 p.2.2, hterm p.2 p.1.1, hterm p.2 p.1.2]
      rw [← 𝒱                     , ← 𝒱                     , ← 𝒱                     ]
      refine 𝒳                rfl fun q _ => ?_
      simp only [𝓪           , 𝔅           , 𝔃           , 𝓛            ]
      ring
    simp_rw [hrew]
    rw [list_map_sum_finset]
    refine 𝒸                  fun q _ => ?_
    have hmul : ∀ l : List ((Fin n × Fin n) × (Fin n × Fin n)),
        (l.map fun p => (((if p.1 = q.1 ∧ p.2.1 = q.2 then (1 : ℕ) else 0) +
            (if p.1 = q.1 ∧ p.2.2 = q.2 then 1 else 0) +
            (if p.2 = q.1 ∧ p.1.1 = q.2 then 1 else 0) +
            (if p.2 = q.1 ∧ p.1.2 = q.2 then 1 else 0) : ℕ) : ZMod 2) * k q.1 q.2).sum =
        (((l.map fun p =>
            (if p.1 = q.1 ∧ p.2.1 = q.2 then (1 : ℕ) else 0) +
            (if p.1 = q.1 ∧ p.2.2 = q.2 then 1 else 0) +
            (if p.2 = q.1 ∧ p.1.1 = q.2 then 1 else 0) +
            (if p.2 = q.1 ∧ p.1.2 = q.2 then 1 else 0)).sum : ℕ) : ZMod 2) * k q.1 q.2 := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [𝓀            , 𝓒            , 𝓀            , 𝓒            , ih]
        push_cast
        ring
    rw [hmul, hnat_zmod _ (hk_even q.1 q.2), zero_mul]
  -- Vanishing of d-sum
  have hd_zero : (L.map (fun p =>
      d (symPair p.1.1 p.2.1).1 (symPair p.1.1 p.2.1).2 +
      d (symPair p.1.2 p.2.1).1 (symPair p.1.2 p.2.1).2 +
      d (symPair p.1.1 p.2.2).1 (symPair p.1.1 p.2.2).2 +
      d (symPair p.1.2 p.2.2).1 (symPair p.1.2 p.2.2).2)).sum = 0 := by
    have hsym_lt : ∀ {x y : Fin n}, x ≠ y → (symPair x y).1 < (symPair x y).2 := by
      intro x y hne
      unfold symPair
      by_cases h : x < y
      · simp [h]
      · simp [h, lt_of_le_of_ne (le_of_not_gt h) hne.symm]
    have hrew : ∀ p ∈ L,
        d (symPair p.1.1 p.2.1).1 (symPair p.1.1 p.2.1).2 +
        d (symPair p.1.2 p.2.1).1 (symPair p.1.2 p.2.1).2 +
        d (symPair p.1.1 p.2.2).1 (symPair p.1.1 p.2.2).2 +
        d (symPair p.1.2 p.2.2).1 (symPair p.1.2 p.2.2).2 =
        ∑ q : {xy : Fin n × Fin n // xy.1 < xy.2},
          (((if symPair p.1.1 p.2.1 = q.1 then (1 : ℕ) else 0) +
            (if symPair p.1.2 p.2.1 = q.1 then 1 else 0) +
            (if symPair p.1.1 p.2.2 = q.1 then 1 else 0) +
            (if symPair p.1.2 p.2.2 = q.1 then 1 else 0) : ℕ) : ZMod 2) * d q.1.1 q.1.2 := by
      intro p hp
      obtain ⟨_, _, _, _, h5, h6, h7, h8⟩ := hvalid p hp
      have hterm : ∀ {x y : Fin n} (hne : x ≠ y),
          d (symPair x y).1 (symPair x y).2 =
          ∑ q : {xy : Fin n × Fin n // xy.1 < xy.2},
            (if symPair x y = q.1 then (1 : ZMod 2) else 0) * d q.1.1 q.1.2 := by
        intro x y hne
        rw [𝒶                    ⟨symPair x y, hsym_lt hne⟩]
        · simp
        · intro q _ hq
          have : symPair x y ≠ q.1 := fun h => hq (Subtype.ext h.symm)
          simp [this]
        · intro h; exact absurd (𝒜               _) h
      conv_lhs => rw [hterm h5, hterm h7, hterm h6, hterm h8]
      rw [← 𝒱                     , ← 𝒱                     , ← 𝒱                     ]
      refine 𝒳                rfl fun q _ => ?_
      simp only [𝓪           , 𝔅           , 𝔃           , 𝓛            ]
      ring
    rw [𝔎                   hrew, list_map_sum_finset]
    refine 𝒸                  fun q _ => ?_
    have hmul : ∀ l : List ((Fin n × Fin n) × (Fin n × Fin n)),
        (l.map fun p => (((if symPair p.1.1 p.2.1 = q.1 then (1 : ℕ) else 0) +
            (if symPair p.1.2 p.2.1 = q.1 then 1 else 0) +
            (if symPair p.1.1 p.2.2 = q.1 then 1 else 0) +
            (if symPair p.1.2 p.2.2 = q.1 then 1 else 0) : ℕ) : ZMod 2) * d q.1.1 q.1.2).sum =
        (((l.map fun p =>
            (if symPair p.1.1 p.2.1 = q.1 then (1 : ℕ) else 0) +
            (if symPair p.1.2 p.2.1 = q.1 then 1 else 0) +
            (if symPair p.1.1 p.2.2 = q.1 then 1 else 0) +
            (if symPair p.1.2 p.2.2 = q.1 then 1 else 0)).sum : ℕ) : ZMod 2) * d q.1.1 q.1.2 := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [𝓀            , 𝓒            , 𝓀            , 𝓒            , ih]
        push_cast
        ring
    rw [hmul, hnat_zmod _ (hd_even q.1.1 q.1.2 q.2), zero_mul]
  -- Evaluate base sum = 1 in ZMod 2
  have hbase_one :
      (L.map (fun p => b₀ p.1.1 p.2.1 + b₀ p.1.2 p.2.1 + b₀ p.1.1 p.2.2 + b₀ p.1.2 p.2.2)).sum = 1 := by
    have hcast : ∀ l : List ((Fin n × Fin n) × (Fin n × Fin n)),
        (l.map (fun p => b₀ p.1.1 p.2.1 + b₀ p.1.2 p.2.1 + b₀ p.1.1 p.2.2 + b₀ p.1.2 p.2.2)).sum =
        (((l.map (fun p =>
          (if p.1.1 < p.2.1 then (1 : ℕ) else 0) +
          (if p.1.2 < p.2.1 then 1 else 0) +
          (if p.1.1 < p.2.2 then 1 else 0) +
          (if p.1.2 < p.2.2 then 1 else 0))).sum : ℕ) : ZMod 2) := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [𝓀            , 𝓒            , 𝓪           , 𝔅           , 𝔃           , 𝓛            , ih, b₀]
    rw [hcast L]
    have hmod : (((L.map (fun p =>
        (if p.1.1 < p.2.1 then (1 : ℕ) else 0) +
        (if p.1.2 < p.2.1 then 1 else 0) +
        (if p.1.1 < p.2.2 then 1 else 0) +
        (if p.1.2 < p.2.2 then 1 else 0))).sum % 2 : ℕ) : ZMod 2) =
        (((L.map (fun p =>
        (if p.1.1 < p.2.1 then (1 : ℕ) else 0) +
        (if p.1.2 < p.2.1 then 1 else 0) +
        (if p.1.1 < p.2.2 then 1 else 0) +
        (if p.1.2 < p.2.2 then 1 else 0))).sum : ℕ) : ZMod 2) := by
      exact ZMod.natCast_mod _ 2
    rw [← hmod, hbase_odd]
    rfl
  rw [hsplit, hbase_one, hd_zero, hk_zero, add_zero, add_zero] at hsum_zero
  exact one_ne_zero hsum_zero

/-- Explicit list of all 15 unordered vertex-disjoint edge pairs of `K₅`. -/
def pairsK5 : List ((Fin 5 × Fin 5) × (Fin 5 × Fin 5)) :=
  [ ((0,1),(2,3)), ((0,1),(2,4)), ((0,1),(3,4)),
    ((0,2),(1,3)), ((0,2),(1,4)), ((0,2),(3,4)),
    ((0,3),(1,2)), ((0,3),(1,4)), ((0,3),(2,4)),
    ((0,4),(1,2)), ((0,4),(1,3)), ((0,4),(2,3)),
    ((1,2),(3,4)), ((1,3),(2,4)), ((1,4),(2,3)) ]

/-- Explicit list of all 18 unordered vertex-disjoint edge pairs of `K₃,₃`. -/
def pairsK33 : List ((Fin 6 × Fin 6) × (Fin 6 × Fin 6)) :=
  [ ((0,3),(1,4)), ((0,3),(1,5)), ((0,3),(2,4)), ((0,3),(2,5)),
    ((0,4),(1,3)), ((0,4),(1,5)), ((0,4),(2,3)), ((0,4),(2,5)),
    ((0,5),(1,3)), ((0,5),(1,4)), ((0,5),(2,3)), ((0,5),(2,4)),
    ((1,3),(2,4)), ((1,3),(2,5)),
    ((1,4),(2,3)), ((1,4),(2,5)),
    ((1,5),(2,3)), ((1,5),(2,4)) ]

/-- Boolean decidable helper for the Van Kampen `k`-parity check. -/
def checkKEven {n : ℕ} (L : List ((Fin n × Fin n) × (Fin n × Fin n)))
    (e : Fin n × Fin n) (z : Fin n) : Bool :=
  decide ((L.map (fun p =>
    (if p.1 = e ∧ p.2.1 = z then (1 : ℕ) else 0) +
    (if p.1 = e ∧ p.2.2 = z then 1 else 0) +
    (if p.2 = e ∧ p.1.1 = z then 1 else 0) +
    (if p.2 = e ∧ p.1.2 = z then 1 else 0))).sum % 2 = 0)

/-- Boolean decidable helper for the Van Kampen `d`-parity check. -/
def checkDEven {n : ℕ} (L : List ((Fin n × Fin n) × (Fin n × Fin n)))
    (x y : Fin n) : Bool :=
  decide (¬ (x < y) ∨ (L.map (fun p =>
    (if symPair p.1.1 p.2.1 = (x, y) then (1 : ℕ) else 0) +
    (if symPair p.1.2 p.2.1 = (x, y) then 1 else 0) +
    (if symPair p.1.1 p.2.2 = (x, y) then 1 else 0) +
    (if symPair p.1.2 p.2.2 = (x, y) then 1 else 0))).sum % 2 = 0)

/-- `K₅` is not planar (zero-JCT Van Kampen mod-2 coboundary proof). -/
theorem not_planar_K5 : ¬ Planar K5 := by
  refine not_planar_of_vanKampen_list pairsK5 ?_ ?_ ?_ ?_
  · have h : pairsK5.all (fun p =>
        decide (p.1.1 < p.1.2 ∧ p.1.1 ≠ p.1.2 ∧ p.2.1 < p.2.2 ∧ p.2.1 ≠ p.2.2 ∧
          p.1.1 ≠ p.2.1 ∧ p.1.1 ≠ p.2.2 ∧ p.1.2 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2)) = true := by
      decide
    intro p hp
    have := 𝒷.mp                h p hp
    simpa [K5] using of_decide_eq_true this
  · have h : (𝓈             5).all (fun a => (𝓈             5).all (fun b =>
        (𝓈             5).all (fun z => checkKEven pairsK5 (a, b) z))) = true := by
      decide
    intro ⟨a, b⟩ z
    have h1 := 𝒷.mp                h a (𝒻                 a)
    have h2 := 𝒷.mp                h1 b (𝒻                 b)
    have h3 := 𝒷.mp                h2 z (𝒻                 z)
    exact of_decide_eq_true h3
  · have h : (𝓈             5).all (fun x => (𝓈             5).all (fun y =>
        checkDEven pairsK5 x y)) = true := by
      decide
    intro x y hxy
    have h1 := 𝒷.mp                h x (𝒻                 x)
    have h2 := 𝒷.mp                h1 y (𝒻                 y)
    exact (of_decide_eq_true h2).resolve_left (not_not.mpr hxy)
  · have h : decide ((pairsK5.map (fun p =>
        (if p.1.1 < p.2.1 then (1 : ℕ) else 0) +
        (if p.1.2 < p.2.1 then 1 else 0) +
        (if p.1.1 < p.2.2 then 1 else 0) +
        (if p.1.2 < p.2.2 then 1 else 0))).sum % 2 = 1) = true := by
      decide
    exact of_decide_eq_true h

/-- `K₃,₃` is not planar (zero-JCT Van Kampen mod-2 coboundary proof). -/
theorem not_planar_K33 : ¬ Planar K33 := by
  refine not_planar_of_vanKampen_list pairsK33 ?_ ?_ ?_ ?_
  · have h : pairsK33.all (fun p =>
        decide (p.1.1 < p.1.2 ∧
          ((p.1.1.val < 3 ∧ 3 ≤ p.1.2.val) ∨ (3 ≤ p.1.1.val ∧ p.1.2.val < 3)) ∧
          p.2.1 < p.2.2 ∧
          ((p.2.1.val < 3 ∧ 3 ≤ p.2.2.val) ∨ (3 ≤ p.2.1.val ∧ p.2.2.val < 3)) ∧
          p.1.1 ≠ p.2.1 ∧ p.1.1 ≠ p.2.2 ∧ p.1.2 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2)) = true := by
      decide
    intro p hp
    have := 𝒷.mp                h p hp
    simpa [K33] using of_decide_eq_true this
  · have h : (𝓈             6).all (fun a => (𝓈             6).all (fun b =>
        (𝓈             6).all (fun z => checkKEven pairsK33 (a, b) z))) = true := by
      decide
    intro ⟨a, b⟩ z
    have h1 := 𝒷.mp                h a (𝒻                 a)
    have h2 := 𝒷.mp                h1 b (𝒻                 b)
    have h3 := 𝒷.mp                h2 z (𝒻                 z)
    exact of_decide_eq_true h3
  · have h : (𝓈             6).all (fun x => (𝓈             6).all (fun y =>
        checkDEven pairsK33 x y)) = true := by
      decide
    intro x y hxy
    have h1 := 𝒷.mp                h x (𝒻                 x)
    have h2 := 𝒷.mp                h1 y (𝒻                 y)
    exact (of_decide_eq_true h2).resolve_left (not_not.mpr hxy)
  · have h : decide ((pairsK33.map (fun p =>
        (if p.1.1 < p.2.1 then (1 : ℕ) else 0) +
        (if p.1.2 < p.2.1 then 1 else 0) +
        (if p.1.1 < p.2.2 then 1 else 0) +
        (if p.1.2 < p.2.2 then 1 else 0))).sum % 2 = 1) = true := by
      decide
    exact of_decide_eq_true h

/-! #### 2C: Topological Minors Preserve `Planar` (`planar_of_subdiv`) -/

/-- Concatenate two arcs `f, g : ℝ → Point` on `[0, 1]` meeting at `f 1 = g 0`. -/
noncomputable def concatArc (f g : ℝ → Point) (t : ℝ) : Point :=
  if t ≤ 1 / 2 then f (2 * t) else g (2 * t - 1)

lemma concatArc_zero (f g : ℝ → Point) : concatArc f g 0 = f 0 := by
  simp [concatArc]

lemma concatArc_one (f g : ℝ → Point) : concatArc f g 1 = g 1 := by
  unfold concatArc
  rw [if_neg (by norm_num)]
  norm_num

lemma concatArc_continuousOn {f g : ℝ → Point} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (hjoin : f 1 = g 0) :
    ContinuousOn (concatArc f g) (Icc 0 1) := by
  have h1 : ContinuousOn (concatArc f g) (Icc 0 (1 / 2)) := by
    have hcont : ContinuousOn (fun t : ℝ => f (2 * t)) (Icc 0 (1 / 2)) :=
      hf.comp (continuousOn_const.mul continuousOn_id) fun t ht =>
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine hcont.congr fun t ht => ?_
    unfold concatArc
    rw [if_pos ht.2]
  have h2 : ContinuousOn (concatArc f g) (Icc (1 / 2) 1) := by
    have hcont : ContinuousOn (fun t : ℝ => g (2 * t - 1)) (Icc (1 / 2) 1) :=
      hg.comp ((continuousOn_const.mul continuousOn_id).sub continuousOn_const) fun t ht =>
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine hcont.congr fun t ht => ?_
    unfold concatArc
    split_ifs with hle
    · have hhalf : t = 1 / 2 := le_antisymm hle ht.1
      rw [hhalf]; norm_num; exact hjoin
    · rfl
  have hunion : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := by
    ext t; simp only [mem_Icc, mem_union]; constructor
    · intro ⟨h0, h1⟩
      rcases le_total t (1 / 2) with hle | hge
      · exact Or.inl ⟨h0, hle⟩
      · exact Or.inr ⟨hge, h1⟩
    · rintro (⟨h0, hle⟩ | ⟨hge, h1⟩) <;> constructor <;> linarith
  rw [hunion]
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc

lemma concatArc_image_Ioo {f g : ℝ → Point} :
    concatArc f g '' Ioo 0 1 = (f '' Ioo 0 1) ∪ {f 1} ∪ (g '' Ioo 0 1) := by
  ext y; constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    unfold concatArc
    rcases lt_trichotomy t (1 / 2) with hlt | rfl | hgt
    · rw [if_pos hlt.le]
      exact Or.inl (Or.inl ⟨2 * t, ⟨by linarith, by linarith⟩, rfl⟩)
    · rw [if_pos le_rfl]; norm_num
    · rw [if_neg (not_le_of_gt hgt)]
      exact Or.inr ⟨2 * t - 1, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ((⟨s, ⟨hs0, hs1⟩, rfl⟩ | rfl) | ⟨s, ⟨hs0, hs1⟩, rfl⟩)
    · refine ⟨s / 2, ⟨by linarith, by linarith⟩, ?_⟩
      unfold concatArc; rw [if_pos (by linarith)]; ring_nf
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      unfold concatArc; rw [if_pos le_rfl]; norm_num
    · refine ⟨(s + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      unfold concatArc; rw [if_neg (by linarith)]; ring_nf

lemma concatArc_injOn {f g : ℝ → Point} (hf : InjOn f (Icc 0 1)) (hg : InjOn g (Icc 0 1))
    (hjoin : f 1 = g 0)
    (hdisj : Disjoint (f '' Ico 0 1) (g '' Icc 0 1)) :
    InjOn (concatArc f g) (Icc 0 1) := by
  intro t₁ ht₁ t₂ ht₂ heq
  unfold concatArc at heq
  by_cases h1 : t₁ ≤ 1 / 2 <;> by_cases h2 : t₂ ≤ 1 / 2
  · simp only [if_pos h1, if_pos h2] at heq
    have := hf ⟨by linarith [ht₁.1], by linarith⟩ ⟨by linarith [ht₂.1], by linarith⟩ heq
    linarith
  · simp only [if_pos h1, if_neg h2] at heq
    rcases eq_or_lt_of_le h1 with rfl | h1lt
    · norm_num at heq
      rw [hjoin] at heq
      have := hg ⟨le_rfl, zero_le_one⟩ ⟨by linarith, by linarith [ht₂.2]⟩ heq
      linarith
    · exfalso
      exact 𝒬.mp                 hdisj
        ⟨2 * t₁, ⟨by linarith [ht₁.1], by linarith⟩, rfl⟩
        ⟨2 * t₂ - 1, ⟨by linarith, by linarith [ht₂.2]⟩, heq.symm⟩
  · simp only [if_neg h1, if_pos h2] at heq
    rcases eq_or_lt_of_le h2 with rfl | h2lt
    · norm_num at heq
      rw [hjoin] at heq
      have := hg ⟨by linarith, by linarith [ht₁.2]⟩ ⟨le_rfl, zero_le_one⟩ heq
      linarith
    · exfalso
      exact 𝒬.mp                 hdisj
        ⟨2 * t₂, ⟨by linarith [ht₂.1], by linarith⟩, rfl⟩
        ⟨2 * t₁ - 1, ⟨by linarith, by linarith [ht₁.2]⟩, heq⟩
  · simp only [if_neg h1, if_neg h2] at heq
    have := hg ⟨by linarith, by linarith [ht₁.2]⟩ ⟨by linarith, by linarith [ht₂.2]⟩ heq
    linarith

/-- Oriented arc along an edge of `G` from `u` to `w` in a planar drawing `(v, p)`. -/
noncomputable def orientedArc {n : ℕ} {G : SimpleGraph (Fin n)} (p : Edge G → ℝ → Point)
    {u w : Fin n} (h : G.Adj u w) (t : ℝ) : Point :=
  if u < w then p (mkEdge h) t else p (mkEdge h) (1 - t)

lemma orientedArc_props {n : ℕ} {G : SimpleGraph (Fin n)}
    {v : Fin n → Point} {p : Edge G → ℝ → Point}
    (hp : ∀ e, ContinuousOn (p e) (Icc 0 1) ∧ InjOn (p e) (Icc 0 1) ∧
      p e 0 = v e.val.1 ∧ p e 1 = v e.val.2 ∧ Disjoint (p e '' Ioo 0 1) (range v))
    {u w : Fin n} (h : G.Adj u w) :
    ContinuousOn (orientedArc p h) (Icc 0 1) ∧
    InjOn (orientedArc p h) (Icc 0 1) ∧
    orientedArc p h 0 = v u ∧
    orientedArc p h 1 = v w ∧
    orientedArc p h '' Ioo 0 1 = p (mkEdge h) '' Ioo 0 1 := by
  unfold orientedArc
  by_cases hlt : u < w
  · simp only [if_pos hlt]
    have h1 : (mkEdge h).val.1 = u := by simp [mkEdge, hlt]
    have h2 : (mkEdge h).val.2 = w := by simp [mkEdge, hlt]
    exact ⟨(hp _).1, (hp _).2.1, by rw [(hp _).2.2.1, h1], by rw [(hp _).2.2.2.1, h2], trivial⟩
  · simp only [if_neg hlt]
    have h1 : (mkEdge h).val.1 = w := by simp [mkEdge, hlt]
    have h2 : (mkEdge h).val.2 = u := by simp [mkEdge, hlt]
    refine ⟨(hp _).1.comp (continuousOn_const.sub continuousOn_id) (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩),
      fun t₁ ht₁ t₂ ht₂ heq => by
        have := (hp _).2.1 ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩
          ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩ heq
        linarith,
      by norm_num; rw [(hp _).2.2.2.1, h2],
      by norm_num; rw [(hp _).2.2.1, h1],
      ?_⟩
    ext y; constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨1 - t, ⟨by linarith, by linarith⟩, rfl⟩
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
      exact ⟨1 - s, ⟨by linarith, by linarith⟩, by ring_nf⟩

/-- Build a continuous injective arc along any simple path `l` of length `≥ 2` in a planar drawing,
together with an exact characterization of its open image `Ioo 0 1`. -/
lemma path_arc_exists {n : ℕ} {G : SimpleGraph (Fin n)}
    {v : Fin n → Point} {p : Edge G → ℝ → Point}
    (hv_inj : 𝓇                  v)
    (hp : ∀ e, ContinuousOn (p e) (Icc 0 1) ∧ InjOn (p e) (Icc 0 1) ∧
      p e 0 = v e.val.1 ∧ p e 1 = v e.val.2 ∧ Disjoint (p e '' Ioo 0 1) (range v))
    (hp_disj : ∀ e f, e ≠ f → Disjoint (p e '' Ioo 0 1) (p f '' Ioo 0 1)) :
    ∀ (l : List (Fin n)) (a b : Fin n),
      l.IsChain G.Adj → l.Nodup → l.head? = some a → l.getLast? = some b → a ≠ b →
      ∃ q : ℝ → Point,
        ContinuousOn q (Icc 0 1) ∧ InjOn q (Icc 0 1) ∧
        q 0 = v a ∧ q 1 = v b ∧
        ∀ y : Point, y ∈ q '' Ioo 0 1 ↔
          (∃ u w, ∃ h : G.Adj u w, (u, w) ∈ l.zip l.tail ∧ y ∈ p (mkEdge h) '' Ioo 0 1) ∨
          (∃ w ∈ l.tail.dropLast, y = v w) := by
  intro l
  induction l with
  | nil => intro _ _ _ _ hh; simp at hh
  | cons u t ih =>
    intro a b hch hnd hh hl hne
    simp only [𝓫              , 𝓖                ] at hh
    subst hh
    cases t with
    | nil =>
      simp at hl
      exact absurd hl hne
    | cons w r =>
      cases r with
      | nil =>
        simp only [𝓎                      , 𝓻                      , 𝓖                ,
          𝒯                     ] at hl hch
        subst hl
        refine ⟨orientedArc p hch.1, ?_⟩
        obtain ⟨hc, hi, h0, h1, himg⟩ := orientedArc_props hp hch.1
        refine ⟨hc, hi, h0, h1, fun y => ?_⟩
        rw [himg]
        simp only [𝓍             , 𝕣                      , 𝕛               , false_and,
          exists_false, or_false, 𝓑                 , 𝕚                 , 𝔑                 ,
          Prod.mk.injEq]
        constructor
        · intro hy; exact ⟨u, w, hch.1, ⟨rfl, rfl⟩, hy⟩
        · rintro ⟨u', w', h', ⟨rfl, rfl⟩, hy⟩; exact hy
      | cons c rest =>
        rw [𝒯                     ] at hch
        have hnd_tail : (w :: c :: rest).Nodup := (𝒽.mp               hnd).2
        have hu_notin : u ∉ w :: c :: rest := (𝒽.mp               hnd).1
        have hl' : (w :: c :: rest).getLast? = some b := by
          simpa [𝓎                      ] using hl
        have hwb_ne : w ≠ b := by
          intro hwb
          have hl'' : (c :: rest).getLast? = some b := by
            simpa [𝓎                      ] using hl'
          have hb_mem : b ∈ c :: rest := 𝔉                    hl''
          exact (𝒽.mp               hnd_tail).1 (hwb ▸ hb_mem)
        obtain ⟨q₂, hq₂_c, hq₂_i, hq₂_0, hq₂_1, hq₂_img⟩ :=
          ih w b hch.2 hnd_tail rfl hl' hwb_ne
        obtain ⟨hq₁_c, hq₁_i, hq₁_0, hq₁_1, hq₁_img⟩ := orientedArc_props hp hch.1
        set q₁ := orientedArc p hch.1
        -- Show q₁ '' Ico 0 1 is disjoint from q₂ '' Icc 0 1
        have hdisj12 : Disjoint (q₁ '' Ico 0 1) (q₂ '' Icc 0 1) := by
          rw [𝒬                ]
          rintro y ⟨s, ⟨hs0, hs1⟩, rfl⟩ ⟨t, ⟨ht0, ht1⟩, hy2⟩
          -- Case s = 0: q₁ 0 = v u
          rcases eq_or_lt_of_le hs0 with rfl | hs_pos
          · rw [hq₁_0] at hy2
            rcases eq_or_lt_of_le ht0 with rfl | ht_pos
            · rw [hq₂_0] at hy2
              exact hu_notin (hv_inj hy2.symm ▸ 𝒲                 )
            · rcases eq_or_lt_of_le ht1 with rfl | ht_lt
              · rw [hq₂_1] at hy2
                have hb_mem : b ∈ w :: c :: rest := 𝔉                    hl'
                exact hu_notin (hv_inj hy2.symm ▸ hb_mem)
              · rcases (hq₂_img (v u)).mp ⟨t, ⟨ht_pos, ht_lt⟩, hy2⟩ with
                  ⟨x, z, hxz, _, hy_e⟩ | ⟨m, hm, hvu⟩
                · exact 𝒬.mp                 (hp _).2.2.2.2 hy_e ⟨u, rfl⟩
                · exact hu_notin (hv_inj hvu ▸ 𝔈                    (𝓭                    _ hm))
          · -- Case 0 < s < 1: q₁ s ∈ p (mkEdge hch.1) '' Ioo 0 1
            have hy1 : q₁ s ∈ p (mkEdge hch.1) '' Ioo 0 1 := by
              rw [← hq₁_img]; exact ⟨s, ⟨hs_pos, hs1⟩, rfl⟩
            rcases eq_or_lt_of_le ht0 with rfl | ht_pos
            · rw [hq₂_0] at hy2
              exact 𝒬.mp                 (hp _).2.2.2.2 hy1 ⟨w, hy2⟩
            · rcases eq_or_lt_of_le ht1 with rfl | ht_lt
              · rw [hq₂_1] at hy2
                exact 𝒬.mp                 (hp _).2.2.2.2 hy1 ⟨b, hy2⟩
              · rcases (hq₂_img (q₁ s)).mp ⟨t, ⟨ht_pos, ht_lt⟩, hy2⟩ with
                  ⟨x, z, hxz, hpair, hy_e⟩ | ⟨m, _, hvm⟩
                · have he_ne : mkEdge hch.1 ≠ mkEdge hxz := by
                    intro heq
                    have hu_end : u = (mkEdge hxz).val.1 ∨ u = (mkEdge hxz).val.2 := by
                      rw [← heq]; unfold mkEdge; split_ifs <;> simp
                    have huxz : u = x ∨ u = z := by
                      unfold mkEdge at hu_end; split_ifs at hu_end <;> tauto
                    obtain ⟨_, hx_mem, hz_mem⟩ := mem_of_isChain_adj_pair hch.2 hpair
                    rcases huxz with rfl | rfl
                    · exact hu_notin hx_mem
                    · exact hu_notin hz_mem
                  exact 𝒬.mp                 (hp_disj _ _ he_ne) hy1 hy_e
                · exact 𝒬.mp                 (hp _).2.2.2.2 hy1 ⟨m, hvm.symm⟩
        refine ⟨concatArc q₁ q₂,
          concatArc_continuousOn hq₁_c hq₂_c (hq₁_1.trans hq₂_0.symm),
          concatArc_injOn hq₁_i hq₂_i (hq₁_1.trans hq₂_0.symm) hdisj12,
          by rw [concatArc_zero, hq₁_0],
          by rw [concatArc_one, hq₂_1],
          fun y => ?_⟩
        rw [concatArc_image_Ioo, hq₁_img, hq₁_1]
        simp only [mem_union, mem_singleton_iff, hq₂_img, 𝓍             ,
          𝓢                            (𝓔                c rest), 𝓋            ,
          𝓑                 , Prod.mk.injEq]
        constructor
        · rintro ((hy1 | rfl) | (⟨x, z, hxz, hpair, hy2⟩ | ⟨m, hm, rfl⟩))
          · exact Or.inl ⟨u, w, hch.1, Or.inl ⟨rfl, rfl⟩, hy1⟩
          · exact Or.inr ⟨w, Or.inl rfl, rfl⟩
          · exact Or.inl ⟨x, z, hxz, Or.inr hpair, hy2⟩
          · exact Or.inr ⟨m, Or.inr hm, rfl⟩
        · rintro (⟨x, z, hxz, ⟨rfl, rfl⟩ | hpair, hy⟩ | ⟨m, rfl | hm, rfl⟩)
          · exact Or.inl (Or.inl hy)
          · exact Or.inr (Or.inl ⟨x, z, hxz, hpair, hy⟩)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr (Or.inr ⟨m, hm, rfl⟩)

/-- Planarity is hereditary under topological minors (`IsSubdiv H G`). -/
theorem planar_of_subdiv {m n : ℕ} {H : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)}
    (hsub : IsSubdiv H G) (hPl : Planar G) : Planar H := by
  rcases hsub with ⟨φ, P, hP, hmid_out, hmid_disj⟩
  rcases hPl with ⟨vG, pG, hvG_inj, hpG, hpG_disj⟩
  have harc : ∀ e : Edge H, ∃ q : ℝ → Point,
      ContinuousOn q (Icc 0 1) ∧ InjOn q (Icc 0 1) ∧
      q 0 = vG (φ e.val.1) ∧ q 1 = vG (φ e.val.2) ∧
      ∀ y : Point, y ∈ q '' Ioo 0 1 ↔
        (∃ u w, ∃ h : G.Adj u w, (u, w) ∈ (P e).zip (P e).tail ∧ y ∈ pG (mkEdge h) '' Ioo 0 1) ∨
        (∃ w ∈ (P e).tail.dropLast, y = vG w) := fun e =>
    path_arc_exists hvG_inj hpG hpG_disj (P e) (φ e.val.1) (φ e.val.2)
      (hP e).1 (hP e).2.1 (hP e).2.2.1 (hP e).2.2.2 (fun h => H.ne_of_adj e.2.2 (φ.injective h))
  choose pH hpH_c hpH_i hpH_0 hpH_1 hpH_img using harc
  refine ⟨fun a => vG (φ a), pH, hvG_inj.comp φ.injective, ?_, ?_⟩
  · intro e
    refine ⟨hpH_c e, hpH_i e, hpH_0 e, hpH_1 e, ?_⟩
    rw [𝒬                ]
    rintro y hy ⟨a, rfl⟩
    rcases (hpH_img e (vG (φ a))).mp hy with ⟨u, w, h, _, hy_e⟩ | ⟨w, hw, hEq⟩
    · exact 𝒬.mp                 (hpG _).2.2.2.2 hy_e ⟨φ a, rfl⟩
    · exact hmid_out e w hw ⟨a, hvG_inj hEq⟩
  · intro e₁ e₂ hne
    rw [𝒬                ]
    intro y hy1 hy2
    rcases (hpH_img e₁ y).mp hy1 with ⟨u₁, w₁, h₁, hpair1, hy_e1⟩ | ⟨w₁, hw₁, rfl⟩
    · rcases (hpH_img e₂ y).mp hy2 with ⟨u₂, w₂, h₂, hpair2, hy_e2⟩ | ⟨w₂, _, rfl⟩
      · have he_ne : mkEdge h₁ ≠ mkEdge h₂ := by
          intro heq
          -- Endpoints {u₁, w₁} = {u₂, w₂}
          have hmem1 := mem_of_isChain_adj_pair (hP e₁).1 hpair1
          have hmem2 := mem_of_isChain_adj_pair (hP e₂).1 hpair2
          have hpair_eq : (u₁ = u₂ ∧ w₁ = w₂) ∨ (u₁ = w₂ ∧ w₁ = u₂) := by
            have hv := congr_arg Subtype.val heq
            unfold mkEdge at hv
            split_ifs at hv <;> simp only [Prod.mk.injEq] at hv <;> tauto
          -- Neither u₁ nor w₁ can be internal to P e₁
          have hnot_mid1 : ∀ x, x ∈ P e₁ → x ∈ P e₂ → x ∉ (P e₁).tail.dropLast := by
            intro x _ hx2 hmid1
            rcases mem_list_eq_head_or_last_or_mid (hP e₂).2.2.1 (hP e₂).2.2.2 hx2 with rfl | rfl | hmid2
            · exact hmid_out e₁ _ hmid1 ⟨e₂.val.1, rfl⟩
            · exact hmid_out e₁ _ hmid1 ⟨e₂.val.2, rfl⟩
            · exact 𝓊.mp                    (hmid_disj e₁ e₂ hne)
                (𝒵.mpr                 hmid1) (𝒵.mpr                 hmid2)
          have hu1_in2 : u₁ ∈ P e₂ := by rcases hpair_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hmem2.2.1; exact hmem2.2.2
          have hw1_in2 : w₁ ∈ P e₂ := by rcases hpair_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hmem2.2.2; exact hmem2.2.1
          have hu1_end1 : u₁ = φ e₁.val.1 ∨ u₁ = φ e₁.val.2 := by
            rcases mem_list_eq_head_or_last_or_mid (hP e₁).2.2.1 (hP e₁).2.2.2 hmem1.2.1 with h | h | hm
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd hm (hnot_mid1 u₁ hmem1.2.1 hu1_in2)
          have hw1_end1 : w₁ = φ e₁.val.1 ∨ w₁ = φ e₁.val.2 := by
            rcases mem_list_eq_head_or_last_or_mid (hP e₁).2.2.1 (hP e₁).2.2.2 hmem1.2.2 with h | h | hm
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd hm (hnot_mid1 w₁ hmem1.2.2 hw1_in2)
          have hu1_end2 : u₁ = φ e₂.val.1 ∨ u₁ = φ e₂.val.2 := by
            rcases mem_list_eq_head_or_last_or_mid (hP e₂).2.2.1 (hP e₂).2.2.2 hu1_in2 with h | h | hm
            · exact Or.inl h
            · exact Or.inr h
            · exfalso
              rcases hu1_end1 with rfl | rfl
              · exact hmid_out e₂ _ hm ⟨e₁.val.1, rfl⟩
              · exact hmid_out e₂ _ hm ⟨e₁.val.2, rfl⟩
          have hw1_end2 : w₁ = φ e₂.val.1 ∨ w₁ = φ e₂.val.2 := by
            rcases mem_list_eq_head_or_last_or_mid (hP e₂).2.2.1 (hP e₂).2.2.2 hw1_in2 with h | h | hm
            · exact Or.inl h
            · exact Or.inr h
            · exfalso
              rcases hw1_end1 with rfl | rfl
              · exact hmid_out e₂ _ hm ⟨e₁.val.1, rfl⟩
              · exact hmid_out e₂ _ hm ⟨e₁.val.2, rfl⟩
          have huw_ne : u₁ ≠ w₁ := G.ne_of_adj h₁
          -- Now both endpoints of e₁ match endpoints of e₂, forcing e₁ = e₂
          have he12 : e₁.val = e₂.val := by
            rcases hu1_end1 with h1a | h1a <;> rcases hw1_end1 with h1b | h1b
            · exact absurd (h1a.trans h1b.symm) huw_ne
            · rcases hu1_end2 with h2a | h2a <;> rcases hw1_end2 with h2b | h2b
              · exact absurd (h2a.trans h2b.symm) huw_ne
              · exact Prod.ext (φ.injective (h1a.symm.trans h2a)) (φ.injective (h1b.symm.trans h2b))
              · exfalso
                have ha := φ.injective (h1a.symm.trans h2a)
                have hb := φ.injective (h1b.symm.trans h2b)
                have := e₁.2.1; rw [ha, hb] at this; exact not_lt_of_gt e₂.2.1 this
              · exact absurd (h2a.trans h2b.symm) huw_ne
            · rcases hu1_end2 with h2a | h2a <;> rcases hw1_end2 with h2b | h2b
              · exact absurd (h2a.trans h2b.symm) huw_ne
              · exfalso
                have ha := φ.injective (h1a.symm.trans h2a)
                have hb := φ.injective (h1b.symm.trans h2b)
                have := e₁.2.1; rw [ha, hb] at this; exact not_lt_of_gt e₂.2.1 this
              · exact Prod.ext (φ.injective (h1b.symm.trans h2b)) (φ.injective (h1a.symm.trans h2a))
              · exact absurd (h2a.trans h2b.symm) huw_ne
            · exact absurd (h1a.trans h1b.symm) huw_ne
          exact hne (Subtype.ext he12)
        exact 𝒬.mp                 (hpG_disj _ _ he_ne) hy_e1 hy_e2
      · exact 𝒬.mp                 (hpG _).2.2.2.2 hy_e1 ⟨w₂, rfl⟩
    · rcases (hpH_img e₂ (vG w₁)).mp hy2 with ⟨u₂, w₂, h₂, _, hy_e2⟩ | ⟨w₂, hw₂, hEq⟩
      · exact 𝒬.mp                 (hpG _).2.2.2.2 hy_e2 ⟨w₁, rfl⟩
      · have hw_eq : w₁ = w₂ := hvG_inj hEq
        exact 𝓊.mp                    (hmid_disj e₁ e₂ hne)
          (𝒵.mpr                 hw₁) (𝒵.mpr                 (hw_eq ▸ hw₂))

/-- Main result of Module 2: Planarity forbids any Kuratowski subdivision. -/
theorem not_hasKuratowski_of_planar {n : ℕ} {G : SimpleGraph (Fin n)} (hPl : Planar G) :
    ¬ HasKuratowski G := by
  rintro (hK5 | hK33)
  · exact not_planar_K5 (planar_of_subdiv hK5 hPl)
  · exact not_planar_K33 (planar_of_subdiv hK33 hPl)

lemma K33_eq_fromRel : K33 = SimpleGraph.fromRel (fun u v : Fin 6 => u.1 < 3 ∧ 3 ≤ v.1) := by
  ext u v
  simp only [K33, SimpleGraph.fromRel_adj]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨by intro heq; subst heq; omega, Or.inl ⟨h1, h2⟩⟩
    · exact ⟨by intro heq; subst heq; omega, Or.inr ⟨h2, h1⟩⟩
  · rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩

theorem h1_proof : OMA.R_mo_120211_R1.H1 := by
  intro n G hPM
  have hnoK : ¬ HasKuratowski G := by
    rcases hPM with hPl | hML
    · exact not_hasKuratowski_of_planar hPl
    · exact not_hasKuratowski_of_macLane hML
  rw [HasKuratowski, K5, K33_eq_fromRel] at hnoK; exact hnoK

end MO120211

theorem OMA.solution : OMA.R_mo_120211_R1.H1 := MO120211.h1_proof
