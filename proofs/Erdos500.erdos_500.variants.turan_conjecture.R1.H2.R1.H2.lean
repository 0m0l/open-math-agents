import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic
open Bool renaming toNat → 𝔎
open Finset renaming univ → 𝒞,mem_filter → 𝒢,mem_univ → 𝒥,sum_le_sum → 𝒦,mem_image → 𝒩,card_univ → 𝒪,subset_univ → 𝒬,sum_congr → 𝒰,mem_powersetCard → 𝒱,sum_add_distrib → 𝒳,mem_sdiff → 𝒵,sum_filter → 𝒷,card_le_card → 𝒸,mem_image_of_mem → 𝒹,mul_sum → 𝒻,sum_comm → 𝒽,range → 𝒾,card_sdiff_add_card_eq_card → 𝒿,sum_const → 𝓀,mem_insert → 𝓁,mem_erase → 𝓂,card_image_of_injective → 𝓃,sum_le_sum_of_subset_of_nonneg → 𝓅,card_biUnion_le → 𝓆,card_sdiff_of_subset → 𝓇,mem_biUnion → 𝓉,mem_singleton → 𝓋,disjoint_left → 𝓌,card_le_univ → 𝓍,eq_of_subset_of_card_le → 𝓎,filter_subset → 𝓐,card_union_le → 𝓑,card_image_of_injOn → 𝓓,mem_union → 𝓖,mem_inter → 𝓗,card_powersetCard → 𝓘,card_erase_of_mem → 𝓙,card_image_iff → 𝓜,card_union_of_disjoint → 𝓠,card_pos → 𝓢,card_le_card_of_injOn → 𝓣,card_insert_of_notMem → 𝓥,singleton_subset_iff → 𝓨,mem_union_right → 𝓬,mem_union_left → 𝓮,card_image_le → 𝓱,image_insert → 𝓲,eq_empty_iff_forall_notMem → 𝓶,card_eq_sum_card_fiberwise → 𝓷,card_triple_eq_three_iff → 𝓸,card → 𝓺,exists_subset_card_eq → 𝓻,sum_mul → 𝓾,image_singleton → 𝔁,card_singleton → 𝔂,insert_subset → 𝔃,filter_insert → 𝔄,card_eq_zero → 𝔇,mem_sigma → 𝔒,mem_range → 𝔓,image → 𝔙,sum_lt_sum → 𝔮,sum_filter_add_sum_filter_not → 𝔯,sum_div → 𝔰,sum_coe_sort → 𝔱,single_le_sum → 𝔲,sdiff_subset → 𝔳,prod_pos → 𝔴,prod_mul_distrib → 𝔵,prod_ite_mem_eq → 𝔶,prod_insert → 𝔷,prod_congr → 𝔸,not_nonempty_iff_eq_empty → 𝔹,notMem_erase → 𝔾,mem_shatterer → 𝕀,mem_product → 𝕁,mem_map → 𝕂,mem_compl → 𝕃,le_sup → 𝕄,insert_subset_iff → 𝕆,induction_on → 𝕊,image_subset_image → 𝕌,image_image → 𝕍,ext_iff → 𝕎,exists_mem_eq_sup → 𝕏,erase_subset → 𝕐,card_sigma → 𝕒,card_product → 𝕓,card_pair → 𝕔,card_map → 𝕕,card_le_three → 𝕖,card_le_card_shatterer → 𝕗,card_compl → 𝕘
open Fintype renaming card → 𝒜,card_fin → 𝒯,card_coe → 𝓈,mem_piFinset → 𝓊,card_fun → 𝓔,piFinset → 𝓛,card_piFinset_const → 𝓧,equivFinOfCardEq → 𝓪,sum_prod_type → 𝓭,card_pos_iff → 𝓰,card_congr → 𝓳,card_prod → 𝓵,card_pi → 𝔑,equivFin → 𝔫,card_subtype → 𝔬,card_embedding_eq → 𝔭
open Function renaming Injective → 𝒲,comp_def → 𝔩,Surjective → 𝔪
open List renaming ofFn → 𝓩,mem_cons_of_mem → 𝔈,mem_cons_self → 𝔐,mem_ofFn → 𝔜,sum_nil → 𝕙,sum_cons → 𝕚,ofFn_succ → 𝕛,nodup_cons → 𝕜,map_nil → 𝕝,map_cons → 𝕞
open Nat renaming mul_le_mul_left → 𝒴,mul_le_mul_right → 𝒶,mul_lt_mul_of_pos_right → 𝓒,add_le_add_left → 𝓚,cast_id → 𝓦,choose_le_pow → 𝓫,cast_add → 𝓯,pow_le_pow_left → 𝓴,mul_comm → 𝓹,zero_le → 𝓼,mul_pos → 𝓽,cast_nonneg → 𝓿,add_le_add → 𝔀,cast_pow → 𝔅,pow_pos → 𝔉,ceil_le → 𝔊,add_le_add_right → 𝔍,ceil_lt_add_one → 𝔏,sub_add_cancel → 𝔔,succ_sub_one → 𝔗,lt_of_not_ge → 𝔘,cast_ofNat → 𝔛,mul_assoc → 𝔞,add_assoc → 𝔟,cast_sum → 𝔡,cast_sub → 𝔢,cast_one → 𝔣,cast_mul → 𝔤,le_ceil → 𝔦,cast_le → 𝔧
open Set renaming InjOn → 𝓏


/-! # Induced removal of one-edge four-sets in a tetrahedron-free triple system -/

section

namespace W390Packing

/-- Restriction of a binary row to a list of sampled columns, with repetitions allowed. -/
def trace {n q : ℕ} (f : Fin q → Fin n) (r : Finset (Fin n)) : Finset (Fin q) :=
  𝒞.filter           (fun i => f i ∈ r)

@[simp] theorem mem_trace {n q : ℕ} {f : Fin q → Fin n} {r : Finset (Fin n)} {i : Fin q} :
    i ∈ trace f r ↔ f i ∈ r := by simp [trace]

def agreements {n : ℕ} (r s : Finset (Fin n)) : Finset (Fin n) :=
  𝒞.filter           (fun a => a ∈ r ↔ a ∈ s)

def hamming {n : ℕ} (r s : Finset (Fin n)) : ℕ :=
  ((𝒞           : Finset (Fin n)) \ agreements r s).card

theorem card_agreements {n : ℕ} (r s : Finset (Fin n)) :
    (agreements r s).card = n - hamming r s := by
  have h : (agreements r s).card ≤ n := by
    simpa using 𝓍                   (agreements r s)
  rw [hamming, 𝓇                           (𝒬                  _), 𝒪               ,
    𝒯               ]
  omega

def collisions {n : ℕ} (q : ℕ) (r s : Finset (Fin n)) : Finset (Fin q → Fin n) :=
  𝒞.filter           (fun f => trace f r = trace f s)

/-- All sampled coordinates must be agreement columns, independently. -/
theorem card_collisions {n : ℕ} (q : ℕ) (r s : Finset (Fin n)) :
    (collisions q r s).card = (n - hamming r s) ^ q := by
  have he : collisions q r s =
      𝓛                (fun _ : Fin q => agreements r s) := by
    ext f
    simp only [collisions, agreements, 𝒢                , 𝒥              , true_and,
      𝓊                   , 𝕎             , mem_trace]
  simp only [he, 𝓧                          , card_agreements]

noncomputable def separatingSamples {m n : ℕ} (rows : Fin m → Finset (Fin n)) (q : ℕ) :
    Finset (Fin q → Fin n) := by
  classical
  exact 𝒞.filter           (fun f => 𝒲                  (fun i => trace f (rows i)))

/-- The total number of column samples is at most the separating count plus the
pairwise union bound on collisions. -/
theorem column_sample_density {m n : ℕ} (rows : Fin m → Finset (Fin n)) (q d : ℕ)
    (hsep : ∀ i j, i ≠ j → d ≤ hamming (rows i) (rows j))
    : n ^ q ≤ (separatingSamples rows q).card + m ^ 2 * (n - d) ^ q := by
  classical
  let pairs := (𝒞           : Finset (Fin m × Fin m)).filter (fun p => p.1 ≠ p.2)
  let coll := fun p : Fin m × Fin m => collisions q (rows p.1) (rows p.2)
  have hpairs : pairs.card ≤ m ^ 2 := by
    simpa only [𝓵                , 𝒯               , pow_two] using 𝓍                   pairs
  have hbad : (pairs.biUnion coll).card ≤ m ^ 2 * (n - d) ^ q := by
    calc
      (pairs.biUnion coll).card ≤ ∑ p ∈ pairs, (coll p).card := 𝓆                     
      _ ≤ ∑ _p ∈ pairs, (n - d) ^ q := by
        apply 𝒦                
        intro p hp
        change (collisions q (rows p.1) (rows p.2)).card ≤ _
        rw [card_collisions]
        have hdist := hsep p.1 p.2 (𝒢.mp                 hp).2
        exact 𝓴                   (by omega) q
      _ = pairs.card * (n - d) ^ q := by simp
      _ ≤ m ^ 2 * (n - d) ^ q := 𝒶                    _ hpairs
  have hsub : (𝒞           \ separatingSamples rows q) ⊆ pairs.biUnion coll := by
    intro f hf
    have hni : ¬ 𝒲                  (fun i => trace f (rows i)) := by
      intro h
      exact (𝒵.mp                hf).2 (𝒢.mpr                 ⟨𝒥               _, h⟩)
    change ¬ ∀ ⦃i j⦄, trace f (rows i) = trace f (rows j) → i = j at hni
    push Not at hni
    obtain ⟨i, j, heq, hne⟩ := hni
    exact 𝓉.mpr                  ⟨(i, j), 𝒢.mpr                 ⟨𝒥               _, hne⟩,
      𝒢.mpr                 ⟨𝒥               _, heq⟩⟩
  have hb := (𝒸                   hsub).trans hbad
  rw [𝓇                           (𝒬                  _), 𝒪               ,
    𝓔               , 𝒯               , 𝒯               ] at hb
  omega

/-- A strict union bound yields at least one separating column sample. -/
theorem exists_separating_sample {m n : ℕ} (rows : Fin m → Finset (Fin n)) (q d : ℕ)
    (hsep : ∀ i j, i ≠ j → d ≤ hamming (rows i) (rows j))
    (hsmall : m ^ 2 * (n - d) ^ q < n ^ q) :
    ∃ f : Fin q → Fin n, 𝒲                  (fun i => trace f (rows i)) := by
  classical
  have h := column_sample_density rows q d hsep
  have hp : 0 < (separatingSamples rows q).card := by omega
  obtain ⟨f, hf⟩ := 𝓢.mp               hp
  exact ⟨f, (𝒢.mp                 hf).2⟩

/-- The strict Sauer–Shelah threshold yields a shattered set of exactly the requested size. -/
theorem exists_shattered_of_card {q k : ℕ} (A : Finset (Finset (Fin q)))
    (hlarge : (∑ i ∈ 𝒾            k, q.choose i) < A.card) :
    ∃ S : Finset (Fin q), S.card = k ∧ A.Shatters S := by
  classical
  have hex : ∃ S ∈ A.shatterer, k ≤ S.card := by
    by_contra! hall
    let layer := fun i => (𝒞           : Finset (Fin q)).powersetCard i
    have hsub : A.shatterer ⊆ (𝒾            k).biUnion layer := by
      intro S hS
      exact 𝓉.mpr                  ⟨S.card, 𝔓.mpr                (hall S hS),
        𝒱.mpr                       ⟨𝒬                  _, rfl⟩⟩
    have hb : A.card ≤ ∑ i ∈ 𝒾            k, q.choose i := by
      calc
        A.card ≤ A.shatterer.card := 𝕗                             A
        _ ≤ ((𝒾            k).biUnion layer).card := 𝒸                   hsub
        _ ≤ ∑ i ∈ 𝒾            k, (layer i).card := 𝓆                     
        _ = _ := by simp only [layer, 𝓘                       , 𝒪               , 𝒯               ]
    exact (not_lt_of_ge hb) hlarge
  obtain ⟨S, hS, hk⟩ := hex
  obtain ⟨T, hTS, hcard⟩ := 𝓻                            hk
  exact ⟨T, hcard, (𝕀.mp                    hS).mono_right hTS⟩

/-- A shattered sample cannot repeat a column on its shattered positions. Its image
is shattered by the original rows. -/
theorem shatters_image {n q : ℕ} (f : Fin q → Fin n) (A : Finset (Finset (Fin n)))
    {S : Finset (Fin q)} (hs : (A.image (trace f)).Shatters S) :
    (S.image f).card = S.card ∧ A.Shatters (S.image f) := by
  classical
  constructor
  · apply 𝓜.mpr                    
    intro i hi j hj he
    obtain ⟨t, ht, hiOnly⟩ := hs.exists_inter_eq_singleton hi
    obtain ⟨r, _, rfl⟩ := 𝒩.mp                ht
    have hi' : i ∈ S ∩ trace f r := by rw [hiOnly]; simp
    have hjr : f j ∈ r := he ▸ (mem_trace.mp (𝓗.mp                hi').2)
    have hjS : j ∈ S ∩ trace f r := 𝓗.mpr                ⟨hj, mem_trace.mpr hjr⟩
    rw [hiOnly] at hjS
    exact (𝓋.mp                    hjS).symm
  · intro U hU
    let P := S.filter (fun i => f i ∈ U)
    have hP : P ⊆ S := 𝓐                    _ _
    obtain ⟨t, ht, hint⟩ := hs hP
    obtain ⟨r, hr, rfl⟩ := 𝒩.mp                ht
    refine ⟨r, hr, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨hxS, hxr⟩ := 𝓗.mp                hx
      obtain ⟨i, hi, rfl⟩ := 𝒩.mp                hxS
      have hp : i ∈ S ∩ trace f r := 𝓗.mpr                ⟨hi, mem_trace.mpr hxr⟩
      rw [hint] at hp
      exact (𝒢.mp                 hp).2
    · intro hx
      obtain ⟨i, hi, rfl⟩ := 𝒩.mp                (hU hx)
      have hp : i ∈ P := 𝒢.mpr                 ⟨hi, hx⟩
      rw [← hint] at hp
      exact 𝓗.mpr                ⟨𝒹                       f hi,
        mem_trace.mp (𝓗.mp                hp).2⟩

/-- Well-separated rows force a shattered family of original columns. -/
theorem packing_forces_shattering {m n : ℕ} (rows : Fin m → Finset (Fin n)) (q d k : ℕ)
    (hsep : ∀ i j, i ≠ j → d ≤ hamming (rows i) (rows j))
    (hcoll : m ^ 2 * (n - d) ^ q < n ^ q)
    (hsauer : (∑ i ∈ 𝒾            k, q.choose i) < m) :
    ∃ S : Finset (Fin n), S.card = k ∧ (𝒞.image           rows).Shatters S := by
  classical
  obtain ⟨f, hf⟩ := exists_separating_sample rows q d hsep hcoll
  let A := 𝒞.image           rows
  have hcard : (A.image (trace f)).card = m := by
    simpa only [A, 𝕍                 , 𝔩                , 𝒪               , 𝒯               ] using
      𝓃                              (𝒞           : Finset (Fin m)) hf
  obtain ⟨S, hS, hsh⟩ := exists_shattered_of_card (A.image (trace f)) (by rwa [hcard])
  obtain ⟨hsize, himage⟩ := shatters_image f A hsh
  exact ⟨S.image f, hsize.trans hS, himage⟩

end W390Packing

end

section

namespace W390Packing

theorem hamming_comm {n : ℕ} (r s : Finset (Fin n)) : hamming r s = hamming s r := by
  have ha : agreements r s = agreements s r := by
    ext x
    simp only [agreements, 𝒢                , 𝒥              , true_and]
    exact iff_comm
  simp only [hamming, ha]

def Separated {N n t : ℕ} (rows : Fin N → Finset (Fin n)) (d : ℕ)
    (f : Fin t → Fin N) : Prop :=
  ∀ i j, i ≠ j → d ≤ hamming (rows (f i)) (rows (f j))

noncomputable def rowSamples {N n : ℕ} (rows : Fin N → Finset (Fin n)) (d t : ℕ) :
    Finset (Fin t → Fin N) := by
  classical
  exact 𝒞.filter           (Separated rows d)

def uncovered {N n : ℕ} (rows : Fin N → Finset (Fin n)) (d : ℕ) (C : Finset (Fin N)) :
    Finset (Fin N) :=
  𝒞.filter           (fun a => ∀ b ∈ C, d ≤ hamming (rows a) (rows b))

theorem separated_cons {N n t d : ℕ} (rows : Fin N → Finset (Fin n)) (f : Fin t → Fin N)
    (a : Fin N) (hf : Separated rows d f) (ha : ∀ i, d ≤ hamming (rows a) (rows (f i))) :
    Separated rows d (Fin.cons a f) := by
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · intro h
      exact False.elim (h rfl)
    · intro _
      simpa using ha j
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · intro _
      simpa only [Fin.cons_succ, Fin.cons_zero, hamming_comm (rows (f i)) (rows a)] using ha i
    · intro h
      exact hf i j (fun hij => h (congrArg Fin.succ hij))

/-- At every prefix, all uncovered rows give distinct extensions of that prefix. -/
theorem row_count_succ {N n d t L : ℕ} (rows : Fin N → Finset (Fin n))
    (hun : ∀ C : Finset (Fin N), C.card ≤ t → L ≤ (uncovered rows d C).card) :
    (rowSamples rows d t).card * L ≤ (rowSamples rows d (t + 1)).card := by
  classical
  let G := rowSamples rows d (t + 1)
  let fiber := fun f : Fin t → Fin N => G.filter (fun g => Fin.tail g = f)
  have hnext (f : Fin t → Fin N) (hf : f ∈ rowSamples rows d t) : L ≤ (fiber f).card := by
    let C := 𝒞.image           f
    have hC : C.card ≤ t := by
      simpa only [C, 𝒪               , 𝒯               ] using
        (𝓱                    (s := (𝒞           : Finset (Fin t))) (f := f))
    apply (hun C hC).trans
    apply 𝓣                            (s := uncovered rows d C) (t := fiber f)
      (fun a : Fin N => (Fin.cons a f : Fin (t + 1) → Fin N))
    · intro a ha
      have hfar := (𝒢.mp                 ha).2
      have hsep := separated_cons rows f a (𝒢.mp                 hf).2
        (fun i => hfar (f i) (𝒹                       f (𝒥               i)))
      exact 𝒢.mpr                 ⟨𝒢.mpr                 ⟨𝒥               _, hsep⟩, by simp⟩
    · intro a _ b _ h
      simpa using congrFun h 0
  have hsum : G.card = ∑ f : Fin t → Fin N, (fiber f).card :=
    𝓷                                 (f := fun g : Fin (t + 1) → Fin N => Fin.tail g)
      (fun _ _ => 𝒥               _)
  calc
    (rowSamples rows d t).card * L = ∑ _f ∈ rowSamples rows d t, L := by simp
    _ ≤ ∑ f ∈ rowSamples rows d t, (fiber f).card := 𝒦                 hnext
    _ ≤ ∑ f : Fin t → Fin N, (fiber f).card :=
      𝓅                                     (𝒬                  _) (fun _ _ _ => 𝓼           _)
    _ = _ := hsum.symm

/-- If fewer than `m` balls always leave at least `L` choices, at least `L^m`
ordered tuples consist of pairwise separated rows. -/
theorem row_sample_density {N n : ℕ} (rows : Fin N → Finset (Fin n)) (d m L : ℕ)
    (hun : ∀ C : Finset (Fin N), C.card < m → L ≤ (uncovered rows d C).card) :
    L ^ m ≤ (rowSamples rows d m).card := by
  induction m with
  | zero =>
    have h : rowSamples rows d 0 = 𝒞           := by
      ext f
      simp [rowSamples, Separated]
    simp [h]
  | succ m ih =>
    have hprev := ih (fun C hC => hun C (Nat.lt_trans hC (Nat.lt_succ_self m)))
    calc
      L ^ (m + 1) = L ^ m * L := pow_succ _ _
      _ ≤ (rowSamples rows d m).card * L := 𝒶                    _ hprev
      _ ≤ _ := row_count_succ rows (fun C hC => hun C (Nat.lt_succ_of_le hC))

/-- Ordered row/column witnesses. The second component separates the rows chosen
by the first component. -/
noncomputable def witnessPairs {N n : ℕ} (rows : Fin N → Finset (Fin n)) (d m q : ℕ) :
    Finset ((_f : Fin m → Fin N) × (Fin q → Fin n)) :=
  (rowSamples rows d m).sigma (fun f => separatingSamples (fun i => rows (f i)) q)

theorem joint_sample_density {N n : ℕ} (rows : Fin N → Finset (Fin n)) (d m q L K : ℕ)
    (hun : ∀ C : Finset (Fin N), C.card < m → L ≤ (uncovered rows d C).card)
    (hcol : K + m ^ 2 * (n - d) ^ q ≤ n ^ q) :
    L ^ m * K ≤ (witnessPairs rows d m q).card := by
  classical
  calc
    L ^ m * K ≤ (rowSamples rows d m).card * K :=
      𝒶                    _ (row_sample_density rows d m L hun)
    _ = ∑ _f ∈ rowSamples rows d m, K := by simp
    _ ≤ ∑ f ∈ rowSamples rows d m, (separatingSamples (fun i => rows (f i)) q).card := by
      apply 𝒦                
      intro f hf
      have hsep : Separated rows d f := (𝒢.mp                 hf).2
      have hc := column_sample_density (fun i => rows (f i)) q d hsep
      omega
    _ = _ := by simp [witnessPairs]

end W390Packing

end

section

namespace W390Packing

open Filter

/-- Uniform parameters for a VC packing argument. Polynomially many rows suffice
because the probability of a pair collision decays exponentially in the sample size. -/
theorem uniform_parameters (k : ℕ) {r β : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (hβ : 0 < β) :
    ∃ m q : ℕ, 0 < m ∧ k < q ∧ (∑ i ∈ 𝒾            k, q.choose i) < m ∧
      (m : ℝ) ^ 2 * r ^ q < β := by
  have hlim := tendsto_pow_const_mul_const_pow_of_abs_lt_one ((k + 1) * 2)
    (show |r| < 1 by rwa [abs_of_nonneg hr0])
  have ev : ∀ᶠ q : ℕ in atTop, (q : ℝ) ^ ((k + 1) * 2) * r ^ q < β :=
    hlim (Iio_mem_nhds hβ)
  obtain ⟨q, hdec, hkq⟩ := (ev.and (eventually_gt_atTop k)).exists
  have hq : 0 < q := by omega
  refine ⟨q ^ (k + 1), q, 𝔉           hq, hkq, ?_, ?_⟩
  · calc
      (∑ i ∈ 𝒾            k, q.choose i) ≤ ∑ _i ∈ 𝒾            k, q ^ k := by
        apply 𝒦                
        intro i hi
        exact (𝓫                 q i).trans (Nat.pow_le_pow_right hq (𝔓.mp                hi).le)
      _ = k * q ^ k := by simp
      _ < q * q ^ k := 𝓒                           hkq (𝔉           hq)
      _ = q ^ (k + 1) := by rw [pow_succ, 𝓹           ]
  · simpa only [𝔅           , ← pow_mul] using hdec

/-- For Hamming separation of at least `η n`, more than half the ordered column
samples separate all `m` rows. The same `m,q` work for every host size. -/
theorem uniform_half_parameters (k : ℕ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ m q : ℕ, 0 < m ∧ k < q ∧ (∑ i ∈ 𝒾            k, q.choose i) < m ∧
      ∀ n d : ℕ, 0 < n → d ≤ n → η * (n : ℝ) ≤ (d : ℝ) →
        2 * (m ^ 2 * (n - d) ^ q) < n ^ q := by
  obtain ⟨m, q, hm, hq, hsauer, hdec⟩ := uniform_parameters k (r := 1 - η)
    (β := 1 / 2) (by linarith) (by linarith) (by norm_num)
  refine ⟨m, q, hm, hq, hsauer, ?_⟩
  intro n d hn hd hdist
  have hdiff : ((n - d : ℕ) : ℝ) ≤ (1 - η) * (n : ℝ) := by
    rw [𝔢            hd]
    linarith
  have hp := pow_le_pow_left₀ (show 0 ≤ ((n - d : ℕ) : ℝ) by positivity) hdiff q
  have hhalf : (2 : ℝ) * ((m : ℝ) ^ 2 * (1 - η) ^ q) < 1 := by linarith
  have hreal : (2 : ℝ) * ((m : ℝ) ^ 2 * ((n - d : ℕ) : ℝ) ^ q) < (n : ℝ) ^ q := by
    calc
      _ ≤ 2 * ((m : ℝ) ^ 2 * ((1 - η) * (n : ℝ)) ^ q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (sq_nonneg _)) (by norm_num)
      _ = (2 * ((m : ℝ) ^ 2 * (1 - η) ^ q)) * (n : ℝ) ^ q := by rw [mul_pow]; ring
      _ < _ := by
        simpa only [one_mul] using mul_lt_mul_of_pos_right hhalf
          (show (0 : ℝ) < (n : ℝ) ^ q by positivity)
  exact_mod_cast hreal

/-- Quantitative joint witness density for the uniform half-probability threshold. -/
theorem joint_half_density {N n : ℕ} (rows : Fin N → Finset (Fin n)) (d m q L : ℕ)
    (hun : ∀ C : Finset (Fin N), C.card < m → L ≤ (uncovered rows d C).card)
    (hhalf : 2 * (m ^ 2 * (n - d) ^ q) ≤ n ^ q) :
    L ^ m * n ^ q ≤ 2 * (witnessPairs rows d m q).card := by
  let K := n ^ q - m ^ 2 * (n - d) ^ q
  have hk : K + m ^ 2 * (n - d) ^ q ≤ n ^ q := by dsimp [K]; omega
  have hK : n ^ q ≤ 2 * K := by dsimp [K]; omega
  calc
    L ^ m * n ^ q ≤ L ^ m * (2 * K) := 𝒴                   _ hK
    _ = 2 * (L ^ m * K) := by ac_rfl
    _ ≤ _ := 𝒴                   2 (joint_sample_density rows d m q L K hun hk)

end W390Packing

end

section

/- A six-vertex split graph that cannot be the link of a clean triple system.
The seven slots are the pivot 0, clique vertices 1,2,3,4, and nonadjacent
vertices 5,6. The last two have disjoint two-vertex neighborhoods in the clique.
Every access to a triple uses its three indices in increasing order. -/

namespace W390SplitLink

abbrev Faces := Fin 7 → Fin 7 → Fin 7 → Fin 2

def sumFour (e : Faces) (i j k l : Fin 7) : ℕ :=
  (e i j k : ℕ) + e i j l + e i k l + e j k l

def Legal (n : ℕ) : Prop := n ≠ 1 ∧ n ≠ 4

def LocallyClean (e : Faces) : Prop :=
  ∀ i j k l, i < j → j < k → k < l → Legal (sumFour e i j k l)

/-- Applied only to strictly increasing, nonzero indices. -/
def splitBit (i j : Fin 7) : ℕ :=
  if j ≤ 4 then 1 else if j = 5 ∧ i ≤ 2 then 1
    else if j = 6 ∧ 3 ≤ i ∧ i ≤ 4 then 1 else 0

def HasSplitLink (e : Faces) : Prop :=
  ∀ i j, 0 < i → i < j → (e 0 i j : ℕ) = splitBit i j

/-- Zero or three present pivot faces force absence of the opposite face.
One present pivot face forces its presence. -/
private theorem forced {e : Faces} (hc : LocallyClean e) (hL : HasSplitLink e)
    (i j k : Fin 7) (n : ℕ) (hi : 0 < i) (hij : i < j) (hjk : j < k)
    (hn : splitBit i j + splitBit i k + splitBit j k = n)
    (hd : n = 0 ∨ n = 1 ∨ n = 3) :
    (e i j k : ℕ) = if n = 1 then 1 else 0 := by
  have h := hc 0 i j k hi hij hjk
  unfold Legal sumFour at h
  rw [hL i j hi hij, hL i k hi (lt_trans hij hjk),
    hL j k (lt_trans hi hij) hjk, hn] at h
  have hbit := (e i j k).isLt
  rcases hd with rfl | rfl | rfl <;> simp <;> omega

/-- In the link of a clean triple system, the six-vertex split graph specified
above is forbidden. The two rows of unknown faces give a full column and a full
row, whose intersection would create a tetrahedron. -/
theorem split_link_forbidden {e : Faces} (hc : LocallyClean e) (hL : HasSplitLink e) : False := by
  have f123 : (e 1 2 3 : ℕ) = 0 :=
    forced hc hL 1 2 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have f124 : (e 1 2 4 : ℕ) = 0 :=
    forced hc hL 1 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have f125 : (e 1 2 5 : ℕ) = 0 :=
    forced hc hL 1 2 5 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have f126 : (e 1 2 6 : ℕ) = 1 :=
    forced hc hL 1 2 6 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have f134 : (e 1 3 4 : ℕ) = 0 :=
    forced hc hL 1 3 4 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have f156 : (e 1 5 6 : ℕ) = 1 :=
    forced hc hL 1 5 6 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have f234 : (e 2 3 4 : ℕ) = 0 :=
    forced hc hL 2 3 4 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have f256 : (e 2 5 6 : ℕ) = 1 :=
    forced hc hL 2 5 6 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have f345 : (e 3 4 5 : ℕ) = 1 :=
    forced hc hL 3 4 5 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have f346 : (e 3 4 6 : ℕ) = 0 :=
    forced hc hL 3 4 6 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have f356 : (e 3 5 6 : ℕ) = 1 :=
    forced hc hL 3 5 6 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have f456 : (e 4 5 6 : ℕ) = 1 :=
    forced hc hL 4 5 6 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have eq135 : (e 1 3 5 : ℕ) = e 2 3 5 := by
    have h := hc 1 2 3 5 (by decide) (by decide) (by decide)
    simp only [sumFour, Legal, f123, f125] at h
    have b135 := (e 1 3 5).isLt
    have b235 := (e 2 3 5).isLt
    omega
  have eq145 : (e 1 4 5 : ℕ) = e 2 4 5 := by
    have h := hc 1 2 4 5 (by decide) (by decide) (by decide)
    simp only [sumFour, Legal, f124, f125] at h
    have b145 := (e 1 4 5).isLt
    have b245 := (e 2 4 5).isLt
    omega
  have eq136 : (e 1 3 6 : ℕ) = e 1 4 6 := by
    have h := hc 1 3 4 6 (by decide) (by decide) (by decide)
    simp only [sumFour, Legal, f134, f346] at h
    have b136 := (e 1 3 6).isLt
    have b146 := (e 1 4 6).isLt
    omega
  have eq236 : (e 2 3 6 : ℕ) = e 2 4 6 := by
    have h := hc 2 3 4 6 (by decide) (by decide) (by decide)
    simp only [sumFour, Legal, f234, f346] at h
    have b236 := (e 2 3 6).isLt
    have b246 := (e 2 4 6).isLt
    omega
  have pos135 : (e 1 3 5 : ℕ) = 1 ∨ (e 1 4 5 : ℕ) = 1 := by
    have h := hc 1 3 4 5 (by decide) (by decide) (by decide)
    simp only [sumFour, Legal, f134, f345] at h
    have b135 := (e 1 3 5).isLt
    have b145 := (e 1 4 5).isLt
    omega
  have pos136 : (e 1 3 6 : ℕ) = 1 ∨ (e 2 3 6 : ℕ) = 1 := by
    have h := hc 1 2 3 6 (by decide) (by decide) (by decide)
    simp only [sumFour, Legal, f123, f126] at h
    have b136 := (e 1 3 6).isLt
    have b236 := (e 2 3 6).isLt
    omega
  have no13 : (e 1 3 5 : ℕ) + e 1 3 6 ≠ 2 := by
    have h := hc 1 3 5 6 (by decide) (by decide) (by decide)
    simp only [sumFour, Legal, f156, f356] at h
    omega
  have no14 : (e 1 4 5 : ℕ) + e 1 4 6 ≠ 2 := by
    have h := hc 1 4 5 6 (by decide) (by decide) (by decide)
    simp only [sumFour, Legal, f156, f456] at h
    omega
  have no23 : (e 2 3 5 : ℕ) + e 2 3 6 ≠ 2 := by
    have h := hc 2 3 5 6 (by decide) (by decide) (by decide)
    simp only [sumFour, Legal, f256, f356] at h
    omega
  have no24 : (e 2 4 5 : ℕ) + e 2 4 6 ≠ 2 := by
    have h := hc 2 4 5 6 (by decide) (by decide) (by decide)
    simp only [sumFour, Legal, f256, f456] at h
    omega
  omega

end W390SplitLink

end

section

namespace W390LinkVC

variable {V : Type*}

/-- Vertices in the order of the two disjoint edges. -/
def MatchingAt (A : V → V → Bool) (a b c d : V) : Prop :=
  A a b = true ∧ A c d = true ∧ A a c = false ∧ A a d = false ∧
    A b c = false ∧ A b d = false

/-- Clique a,b,c,d with two nonadjacent vertices adjacent to ab and cd respectively. -/
def SplitAt (A : V → V → Bool) (a b c d x y : V) : Prop :=
  A a b = true ∧ A a c = true ∧ A a d = true ∧ A b c = true ∧ A b d = true ∧
    A c d = true ∧ A x y = false ∧ A x a = true ∧ A x b = true ∧ A x c = false ∧
    A x d = false ∧ A y a = false ∧ A y b = false ∧ A y c = true ∧ A y d = true

def AvoidsMatching (A : V → V → Bool) : Prop := ∀ a b c d, ¬ MatchingAt A a b c d

def AvoidsSplit (A : V → V → Bool) : Prop := ∀ a b c d x y, ¬ SplitAt A a b c d x y

def HomSix (A : V → V → Bool) (s : Fin 6 → V) (bit : Bool) : Prop :=
  ∀ i j, i < j → A (s i) (s j) = bit

/-- Only the two-element traces are needed from a shattered six-set. -/
def HasPairTraces (A : V → V → Bool) (s : Fin 6 → V) : Prop :=
  ∀ i j : Fin 6, i < j → ∃ x, ∀ k : Fin 6, A x (s k) = decide (k = i ∨ k = j)

private theorem adjacent_of_incomparable {A : V → V → Bool}
    (symm : ∀ x y, A x y = A y x) (hm : AvoidsMatching A) {x y a b : V}
    (hxa : A x a = true) (hyb : A y b = true) (hxb : A x b = false)
    (hya : A y a = false) (hab : A a b = false) : A x y = true := by
  cases hxy : A x y with
  | true => rfl
  | false => exact (hm x a y b ⟨hxa, hyb, hxy, hxb, (symm a y).trans hya, hab⟩).elim

/-- A clique or independent set on six vertices cannot have all two-element
neighborhood traces in a graph avoiding the two specified induced patterns. -/
theorem homogeneous_six_forbids_traces {A : V → V → Bool} (symm : ∀ x y, A x y = A y x)
    (hm : AvoidsMatching A) (hs : AvoidsSplit A) (s : Fin 6 → V) (bit : Bool)
    (hhom : HomSix A s bit) (htrace : HasPairTraces A s) : False := by
  cases bit with
  | true =>
    obtain ⟨x, hx⟩ := htrace 0 1 (by decide)
    obtain ⟨y, hy⟩ := htrace 2 3 (by decide)
    cases hxy : A x y with
    | true => exact hm x y (s 4) (s 5) ⟨hxy, hhom 4 5 (by decide), hx 4, hx 5, hy 4, hy 5⟩
    | false =>
      exact hs (s 0) (s 1) (s 2) (s 3) x y
        ⟨hhom 0 1 (by decide), hhom 0 2 (by decide), hhom 0 3 (by decide),
         hhom 1 2 (by decide), hhom 1 3 (by decide), hhom 2 3 (by decide), hxy,
         hx 0, hx 1, hx 2, hx 3, hy 0, hy 1, hy 2, hy 3⟩
  | false =>
    obtain ⟨r0, h0⟩ := htrace 0 2 (by decide)
    obtain ⟨r1, h1⟩ := htrace 0 3 (by decide)
    obtain ⟨r2, h2⟩ := htrace 1 4 (by decide)
    obtain ⟨r3, h3⟩ := htrace 1 5 (by decide)
    have e01 : A r0 r1 = true :=
      adjacent_of_incomparable symm hm (h0 2) (h1 3) (h0 3) (h1 2)
        (hhom 2 3 (by decide))
    have e02 : A r0 r2 = true :=
      adjacent_of_incomparable symm hm (h0 2) (h2 4) (h0 4) (h2 2)
        (hhom 2 4 (by decide))
    have e03 : A r0 r3 = true :=
      adjacent_of_incomparable symm hm (h0 2) (h3 5) (h0 5) (h3 2)
        (hhom 2 5 (by decide))
    have e12 : A r1 r2 = true :=
      adjacent_of_incomparable symm hm (h1 3) (h2 4) (h1 4) (h2 3)
        (hhom 3 4 (by decide))
    have e13 : A r1 r3 = true :=
      adjacent_of_incomparable symm hm (h1 3) (h3 5) (h1 5) (h3 3)
        (hhom 3 5 (by decide))
    have e23 : A r2 r3 = true :=
      adjacent_of_incomparable symm hm (h2 4) (h3 5) (h2 5) (h3 4)
        (hhom 4 5 (by decide))
    exact hs r0 r1 r2 r3 (s 0) (s 1)
      ⟨e01, e02, e03, e12, e13, e23, hhom 0 1 (by decide),
       (symm (s 0) r0).trans (h0 0), (symm (s 0) r1).trans (h1 0), (symm (s 0) r2).trans (h2 0), (symm (s 0) r3).trans (h3 0),
       (symm (s 1) r0).trans (h0 1), (symm (s 1) r1).trans (h1 1), (symm (s 1) r2).trans (h2 1), (symm (s 1) r3).trans (h3 1)⟩

section Ramsey

variable [DecidableEq V]

def HomSet (A : V → V → Bool) (S : Finset V) (bit : Bool) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → A x y = bit

def HasHomSet (A : V → V → Bool) (S : Finset V) (k : ℕ) (bit : Bool) : Prop :=
  ∃ T ⊆ S, T.card = k ∧ HomSet A T bit

omit [DecidableEq V] in
private theorem singleton_hom (A : V → V → Bool) {S : Finset V} (hn : 0 < S.card)
    (bit : Bool) : HasHomSet A S 1 bit := by
  obtain ⟨v, hv⟩ := 𝓢.mp               hn
  refine ⟨{v}, 𝓨.mpr                           hv, 𝔂                     _, ?_⟩
  intro x hx y hy hne
  exact (hne ((𝓋.mp                    hx).trans (𝓋.mp                    hy).symm)).elim

omit [DecidableEq V] in
private theorem hom_mono {A : V → V → Bool} {S T : Finset V} (h : T ⊆ S)
    {k : ℕ} {bit : Bool} (hT : HasHomSet A T k bit) : HasHomSet A S k bit := by
  obtain ⟨U, hU, hc, hmono⟩ := hT
  exact ⟨U, fun x hx => h (hU hx), hc, hmono⟩

private theorem extend_hom {A : V → V → Bool} (symm : ∀ x y, A x y = A y x)
    {S T : Finset V} {v : V} (hv : v ∈ S) (hT : T ⊆ S.erase v)
    {bit : Bool} (hcol : ∀ x ∈ T, A v x = bit) {k : ℕ}
    (h : HasHomSet A T k bit) : HasHomSet A S (k+1) bit := by
  obtain ⟨U, hU, hc, hmono⟩ := h
  have hnot : v ∉ U := fun h => 𝔾                   v S (hT (hU h))
  refine ⟨insert v U, 𝔃                    hv (fun x hx => (𝓂.mp                (hT (hU hx))).2),
    (𝓥                            hnot).trans (by rw [hc]), ?_⟩
  intro x hx y hy hxy
  rcases 𝓁.mp                 hx with hxv | hxU
  · subst x
    rcases 𝓁.mp                 hy with hyv | hyU
    · exact (hxy hyv.symm).elim
    · exact hcol y (hU hyU)
  · rcases 𝓁.mp                 hy with hyv | hyU
    · subst y
      exact (symm x v).trans (hcol x (hU hxU))
    · exact hmono x hxU y hyU hxy

/-- The Pascal recursion gives the usual binomial upper bound on two-color Ramsey numbers. -/
theorem ramsey_binomial (A : V → V → Bool) (symm : ∀ x y, A x y = A y x) (r b : ℕ) :
    ∀ S : Finset V, (r+b).choose r ≤ S.card →
      HasHomSet A S (r+1) true ∨ HasHomSet A S (b+1) false := by
  classical
  induction r generalizing b with
  | zero =>
    intro S hS
    exact Or.inl (singleton_hom A (by simpa using hS) true)
  | succ r ihr =>
    induction b with
    | zero =>
      intro S hS
      exact Or.inr (singleton_hom A (by simpa using hS) false)
    | succ b ihb =>
      intro S hS
      let K := r+b+1
      have hp : 0 < (r+1+(b+1)).choose (r+1) := Nat.choose_pos (by omega)
      obtain ⟨v, hv⟩ := 𝓢.mp               (lt_of_lt_of_le hp hS)
      let X := S.erase v
      let R := X.filter (fun w => A v w = true)
      let B := X \ R
      have hrx : R ⊆ X := 𝓐                    _ _
      have hbx : B ⊆ X := 𝔳                  
      have hx : X.card = S.card - 1 := 𝓙                        hv
      have hparts : B.card + R.card = X.card := 𝒿                                  hrx
      have hrec : (r+1+(b+1)).choose (r+1) = K.choose r + K.choose (r+1) := by
        rw [show r+1+(b+1) = K+1 by dsimp [K]; omega, Nat.choose_succ_succ]
      have hblue (x : V) (h : x ∈ B) : A v x = false := by
        have hn : x ∉ R := (𝒵.mp                h).2
        have hnx : x ∈ X := hbx h
        cases he : A v x with
        | false => rfl
        | true => exact (hn (𝒢.mpr                 ⟨hnx, he⟩)).elim
      by_cases hlarge : K.choose r ≤ R.card
      · have hr : (r+(b+1)).choose r ≤ R.card := by
          simpa only [show r + (b+1) = K by dsimp [K]; omega] using hlarge
        rcases ihr (b+1) R hr with h | h
        · exact Or.inl (extend_hom symm hv hrx (fun _ hx => (𝒢.mp                 hx).2) h)
        · exact Or.inr (hom_mono (fun _ hx => (𝓂.mp                (hrx hx)).2) h)
      · have hb : (r+1+b).choose (r+1) ≤ B.card := by
          rw [show r+1+b = K by dsimp [K]; omega]
          omega
        rcases ihb B hb with h | h
        · exact Or.inl (hom_mono (fun _ hx => (𝓂.mp                (hbx hx)).2) h)
        · exact Or.inr (extend_hom symm hv hbx hblue h)

/-- All neighborhood traces on the column set are realized by rows of the ambient graph. -/
def Shattered (A : V → V → Bool) (S : Finset V) : Prop :=
  ∀ T : Finset V, T ⊆ S → ∃ w : V, ∀ v ∈ S, A w v = decide (v ∈ T)

private theorem no_shattered_hom {A : V → V → Bool} (symm : ∀ x y, A x y = A y x)
    (hm : AvoidsMatching A) (hs : AvoidsSplit A) {S : Finset V} (hS : Shattered A S)
    (bit : Bool) (hh : HasHomSet A S 6 bit) : False := by
  classical
  obtain ⟨T, hT, hc, hhom⟩ := hh
  let e : T ≃ Fin 6 := 𝓪                        (by simpa using hc)
  let s (i : Fin 6) : V := (e.symm i).val
  have hi : 𝒲                  s := Subtype.val_injective.comp e.symm.injective
  have ht (i : Fin 6) : s i ∈ T := (e.symm i).property
  have hhom6 : HomSix A s bit := fun i j hij =>
    hhom _ (ht i) _ (ht j) (fun h => hij.ne (hi h))
  apply homogeneous_six_forbids_traces symm hm hs s bit hhom6
  intro i j _
  have hsub : ({s i, s j} : Finset V) ⊆ S :=
    𝔃                    (hT (ht i)) (𝓨.mpr                           (hT (ht j)))
  obtain ⟨w, hw⟩ := hS {s i, s j} hsub
  refine ⟨w, fun k => ?_⟩
  simpa only [𝓁                , 𝓋                   , hi.eq_iff] using hw (s k) (hT (ht k))

/-- A symmetric graph avoiding a matching and the specified split graph has
no shattered neighborhood trace on 252 vertices. -/
theorem vc_bound {A : V → V → Bool} (symm : ∀ x y, A x y = A y x)
    (hm : AvoidsMatching A) (hs : AvoidsSplit A) {S : Finset V}
    (hc : 252 ≤ S.card) : ¬ Shattered A S := by
  intro hS
  have hsize : (5+5).choose 5 ≤ S.card := hc
  rcases ramsey_binomial A symm 5 5 S hsize with h | h
  · exact no_shattered_hom symm hm hs hS true h
  · exact no_shattered_hom symm hm hs hS false h

end Ramsey


section Link

/-- The face-count rule on all four slots. For triple indicators of a simple
hypergraph it also holds on repeated slots: the sum is then either zero or two. -/
def CleanLaw (e : V → V → V → Fin 2) : Prop :=
  ∀ a b c d, W390SplitLink.Legal ((e a b c : ℕ) + e a b d + e a c d + e b c d)

def link (e : V → V → V → Fin 2) (p a b : V) : Bool := decide ((e p a b : ℕ) = 1)

private theorem bit_value {e : V → V → V → Fin 2} {p a b : V} {b' : Bool}
    (h : link e p a b = b') : (e p a b : ℕ) = b'.toNat := by
  cases b' with
  | true => exact of_decide_eq_true h
  | false =>
    have hne : ¬ (e p a b : ℕ) = 1 := of_decide_eq_false h
    have hlt := (e p a b).isLt
    change _ = 0
    omega

private theorem only_one {e : V → V → V → Fin 2} (hc : CleanLaw e) (p a b c : V)
    (h : (e p a b : ℕ) + e p a c + e p b c = 1) : (e a b c : ℕ) = 1 := by
  have hl := (hc p a b c).1
  rw [h] at hl
  have hlt := (e a b c).isLt
  omega

theorem clean_avoidsMatching {e : V → V → V → Fin 2} (hc : CleanLaw e) (p : V) :
    AvoidsMatching (link e p) := by
  intro a b c d hmatch
  obtain ⟨hab, hcd, hac, had, hbc, hbd⟩ := hmatch
  have bab : (e p a b : ℕ) = 1 := bit_value hab
  have bcd : (e p c d : ℕ) = 1 := bit_value hcd
  have bac : (e p a c : ℕ) = 0 := bit_value hac
  have bad : (e p a d : ℕ) = 0 := bit_value had
  have bbc : (e p b c : ℕ) = 0 := bit_value hbc
  have bbd : (e p b d : ℕ) = 0 := bit_value hbd
  have vabc := only_one hc p a b c (by rw [bab, bac, bbc])
  have vabd := only_one hc p a b d (by rw [bab, bad, bbd])
  have vacd := only_one hc p a c d (by rw [bac, bad, bcd])
  have vbcd := only_one hc p b c d (by rw [bbc, bbd, bcd])
  exact (hc a b c d).2 (by rw [vabc, vabd, vacd, vbcd])

theorem clean_avoidsSplit {e : V → V → V → Fin 2} (hc : CleanLaw e) (p : V)
    (symm : ∀ x y, link e p x y = link e p y x) : AvoidsSplit (link e p) := by
  intro a b c d x y hsplit
  obtain ⟨hab, hac, had, hbc, hbd, hcd, hxy, hxa, hxb, hxc, hxd, hya, hyb, hyc, hyd⟩ := hsplit
  have bab : (e p a b : ℕ) = 1 := bit_value hab
  have bac : (e p a c : ℕ) = 1 := bit_value hac
  have bad : (e p a d : ℕ) = 1 := bit_value had
  have bax : (e p a x : ℕ) = 1 := bit_value ((symm a x).trans hxa)
  have bay : (e p a y : ℕ) = 0 := bit_value ((symm a y).trans hya)
  have bbc : (e p b c : ℕ) = 1 := bit_value hbc
  have bbd : (e p b d : ℕ) = 1 := bit_value hbd
  have bbx : (e p b x : ℕ) = 1 := bit_value ((symm b x).trans hxb)
  have bby : (e p b y : ℕ) = 0 := bit_value ((symm b y).trans hyb)
  have bcd : (e p c d : ℕ) = 1 := bit_value hcd
  have bcx : (e p c x : ℕ) = 0 := bit_value ((symm c x).trans hxc)
  have bcy : (e p c y : ℕ) = 1 := bit_value ((symm c y).trans hyc)
  have bdx : (e p d x : ℕ) = 0 := bit_value ((symm d x).trans hxd)
  have bdy : (e p d y : ℕ) = 1 := bit_value ((symm d y).trans hyd)
  have bxy : (e p x y : ℕ) = 0 := bit_value hxy
  let t : Fin 7 → V := ![p,a,b,c,d,x,y]
  let f : W390SplitLink.Faces := fun i j k => e (t i) (t j) (t k)
  have hlaw : W390SplitLink.LocallyClean f := fun i j k l _ _ _ => hc (t i) (t j) (t k) (t l)
  apply W390SplitLink.split_link_forbidden hlaw
  intro i j hi hij
  fin_cases i <;> fin_cases j <;>
    first
    | exfalso; revert hi hij; decide
    | dsimp [f, t, W390SplitLink.splitBit]; assumption

theorem clean_unshattered [DecidableEq V] {e : V → V → V → Fin 2} (hc : CleanLaw e) (p : V)
    (symm : ∀ x y, link e p x y = link e p y x) {S : Finset V} (hs : 252 ≤ S.card) :
    ¬ Shattered (link e p) S :=
  vc_bound symm (clean_avoidsMatching hc p) (clean_avoidsSplit hc p symm) hs

end Link

end W390LinkVC

end

section

namespace W390Clone

variable {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]

/-- A triple is an edge when its image is an edge of the host. -/
def pull (f : V → W) (G : Finset (Finset W)) : Finset (Finset V) :=
  (𝒞.powersetCard           3).filter (fun e => e.image f ∈ G)

omit [DecidableEq V] in
theorem mem_pull (f : V → W) (G : Finset (Finset W)) (e : Finset V) :
    e ∈ pull f G ↔ e.card = 3 ∧ e.image f ∈ G := by
  simp only [pull, 𝒢                , 𝒱                      , 𝒬                 , true_and]

omit [DecidableEq V] in
theorem pull_uniform (f : V → W) (G : Finset (Finset W)) :
    pull f G ⊆ 𝒞.powersetCard           3 := by
  intro e he
  exact (𝒢.mp                 he).1

theorem mem_induced_pull (f : V → W) (G : Finset (Finset W)) (S e : Finset V) :
    e ∈ (pull f G).hypergraphInduce S ↔ e.card = 3 ∧ e.image f ∈ G ∧ e ⊆ S := by
  rw [Finset.hypergraphInduce, 𝒢                , mem_pull]
  tauto

omit [Fintype V] [DecidableEq V] in
private theorem subset_of_image_subset {f : V → W} {S e t : Finset V}
    (hf : 𝓏         f (↑S : Set V)) (he : e ⊆ S) (ht : t ⊆ S)
    (h : e.image f ⊆ t.image f) : e ⊆ t := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := 𝒩.mp                (h (𝒹                       f hx))
  have eq : y = x := hf (ht hy) (he hx) hyx
  exact eq ▸ hy

/-- On a vertex set where the map is injective it preserves the induced count. -/
theorem induced_card_of_injOn [Fintype W] (f : V → W) (G : Finset (Finset W))
    (hG : G ⊆ 𝒞.powersetCard           3) (S : Finset V)
    (hf : 𝓏         f (↑S : Set V)) :
    ((pull f G).hypergraphInduce S).card = (G.hypergraphInduce (S.image f)).card := by
  classical
  let E := (pull f G).hypergraphInduce S
  have forward : E.image (𝔙            f) = G.hypergraphInduce (S.image f) := by
    ext t
    constructor
    · intro ht
      obtain ⟨e, he, rfl⟩ := 𝒩.mp                ht
      obtain ⟨_, edge, sub⟩ := (mem_induced_pull f G S e).mp he
      exact 𝒢.mpr                 ⟨edge, 𝕌                         sub⟩
    · intro ht
      obtain ⟨edge, sub⟩ := 𝒢.mp                 ht
      let e := S.filter (fun x => f x ∈ t)
      have heS : e ⊆ S := 𝓐                    _ _
      have hmap : e.image f = t := by
        ext w
        constructor
        · intro hw
          obtain ⟨x, hx, rfl⟩ := 𝒩.mp                hw
          exact (𝒢.mp                 hx).2
        · intro hw
          obtain ⟨x, hx, rfl⟩ := 𝒩.mp                (sub hw)
          exact 𝒩.mpr                ⟨x, 𝒢.mpr                 ⟨hx, hw⟩, rfl⟩
      have hinj : 𝓏         f (↑e : Set V) := fun _ hx _ hy => hf (heS hx) (heS hy)
      have hcard : e.card = 3 := by
        rw [← 𝓓                          hinj, hmap]
        exact (𝒱.mp                       (hG edge)).2
      exact 𝒩.mpr                ⟨e, (mem_induced_pull f G S e).mpr
        ⟨hcard, hmap.symm ▸ edge, heS⟩, hmap⟩
  have hinj : 𝓏         (𝔙            f) (↑E : Set (Finset V)) := by
    intro e he t ht eq
    have heS := ((mem_induced_pull f G S e).mp he).2.2
    have htS := ((mem_induced_pull f G S t).mp ht).2.2
    exact Finset.Subset.antisymm (subset_of_image_subset hf heS htS eq.subset)
      (subset_of_image_subset hf htS heS eq.symm.subset)
  exact (𝓓                          hinj).symm.trans (congrArg 𝓺           forward)

end W390Clone

end

section

namespace W390Clone

variable {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]

/-- Every four-set contained in the specified vertices avoids one and four edges. -/
def CleanOn {U : Type*} [DecidableEq U] (G : Finset (Finset U)) (C : Finset U) : Prop :=
  ∀ S : Finset U, S ⊆ C → S.card = 4 →
    (G.hypergraphInduce S).card ≠ 1 ∧ (G.hypergraphInduce S).card ≠ 4

omit [Fintype V] in
private theorem image_erase_subset {f : V → W} {S : Finset V} {a b : V}
    (ha : a ∈ S) (hab : a ≠ b) (same : f a = f b) :
    (S.erase a).image f ⊆ (S.erase b).image f := by
  intro w hw
  obtain ⟨x, hx, rfl⟩ := 𝒩.mp                hw
  by_cases hxb : x = b
  · subst x
    exact 𝒩.mpr                ⟨a, 𝓂.mpr                ⟨hab, ha⟩, same⟩
  · exact 𝒩.mpr                ⟨x, 𝓂.mpr                ⟨hxb, (𝓂.mp                hx).2⟩, rfl⟩

omit [Fintype V] in
private theorem eq_erase_of_missed {S e : Finset V} {v : V}
    (hv : v ∈ S) (hne : v ∉ e) (sub : e ⊆ S) (hS : S.card = 4) (he : e.card = 3) :
    e = S.erase v := by
  apply 𝓎                             
  · intro x hx
    exact 𝓂.mpr                ⟨fun h => hne (h ▸ hx), sub hx⟩
  · norm_num [𝓙                        hv, hS, he]

/-- A collision in a four-set leaves at most two possible edges. The two
possible triples have the same image, so either both or neither occur. -/
theorem induced_card_of_collision [Fintype W] (f : V → W) (G : Finset (Finset W))
    (hG : G ⊆ 𝒞.powersetCard           3) (S : Finset V) (hS : S.card = 4)
    {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (same : f a = f b) :
    ((pull f G).hypergraphInduce S).card = 0 ∨
    ((pull f G).hypergraphInduce S).card = 2 := by
  classical
  let E := (pull f G).hypergraphInduce S
  have choices : ∀ e ∈ E, e = S.erase a ∨ e = S.erase b := by
    intro e he
    obtain ⟨he3, hedge, hsub⟩ := (mem_induced_pull f G S e).mp he
    have hi : 𝓏         f (↑e : Set V) :=
      𝓜.mp                     (((𝒱.mp                       (hG hedge)).2).trans he3.symm)
    by_cases hae : a ∈ e
    · have hbe : b ∉ e := fun hb' => hab (hi hae hb' same)
      exact Or.inr (eq_erase_of_missed hb hbe hsub hS he3)
    · exact Or.inl (eq_erase_of_missed ha hae hsub hS he3)
  have himg : (S.erase a).image f = (S.erase b).image f :=
    le_antisymm (image_erase_subset ha hab same) (image_erase_subset hb hab.symm same.symm)
  have ca : (S.erase a).card = 3 := by rw [𝓙                        ha, hS]
  have cb : (S.erase b).card = 3 := by rw [𝓙                        hb, hS]
  have heq : S.erase a ∈ E ↔ S.erase b ∈ E := by
    change S.erase a ∈ (pull f G).hypergraphInduce S ↔ S.erase b ∈ (pull f G).hypergraphInduce S
    simp only [mem_induced_pull, ca, cb, himg, 𝕐                  , and_true]
  have hd : S.erase a ≠ S.erase b := by
    intro eq
    have ha' : a ∈ S.erase b := 𝓂.mpr                ⟨hab, ha⟩
    rw [← eq] at ha'
    exact (𝓂.mp                ha').1 rfl
  by_cases hm : S.erase a ∈ E
  · right
    have equal : E = {S.erase a, S.erase b} := by
      ext e
      simp only [𝓁                , 𝓋                   ]
      constructor
      · exact choices e
      · rintro (rfl | rfl)
        · exact hm
        · exact heq.mp hm
    change E.card = 2
    rw [equal, 𝕔                hd]
  · left
    apply 𝔇.mpr                  
    apply 𝓶.mpr                                
    intro e he
    rcases choices e he with h | h
    · exact hm (h ▸ he)
    · exact hm (heq.mpr (h ▸ he))

/-- Arbitrary pullbacks preserve this forbidden-pattern condition. -/
theorem pull_clean [Fintype W] (f : V → W) (G : Finset (Finset W))
    (hG : G ⊆ 𝒞.powersetCard           3) (C : Finset W)
    (hrange : ∀ x, f x ∈ C) (hgood : CleanOn G C) :
    CleanOn (pull f G) 𝒞           := by
  classical
  intro S _ hS
  by_cases hi : 𝓏         f (↑S : Set V)
  · rw [induced_card_of_injOn f G hG S hi]
    apply hgood (S.image f)
    · intro y hy
      obtain ⟨x, _, rfl⟩ := 𝒩.mp                hy
      exact hrange x
    · exact (𝓓                          hi).trans hS
  · have collision : ∃ a ∈ S, ∃ b ∈ S, f a = f b ∧ a ≠ b := by
      by_contra! h
      exact hi (by
        intro a ha b hb eq
        exact h a ha b hb eq)
    obtain ⟨a, ha, b, hb, eq, ne⟩ := collision
    rcases induced_card_of_collision f G hG S hS ha hb ne eq with hz | ht <;> omega

end W390Clone

end

section

/- Connecting the induced four-set condition to the ordered link and landmark tables. -/

namespace W390FaceLaw

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On a uniform three-graph, evaluating the edge bit on repeated inputs gives zero. -/
def bit (G : Finset (Finset V)) (a b c : V) : Fin 2 :=
  if ({a,b,c} : Finset V) ∈ G then 1 else 0

omit [Fintype V] in
theorem bit_swap (G : Finset (Finset V)) (a b c : V) : bit G a b c = bit G a c b := by
  have eq : ({a,b,c} : Finset V) = {a,c,b} := by ext x; simp [or_comm]
  simp only [bit, eq]

private theorem count_list {α : Type*} [DecidableEq α] (A : Finset α)
    (l : List α) (hl : l.Nodup) :
    (l.toFinset.filter (· ∈ A)).card = (l.map (fun x => if x ∈ A then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := 𝕜.mp               hl
    by_cases h : a ∈ A
    · simp [𝔄                   , h, ha, ih hl, Nat.add_comm]
    · simp [𝔄                   , h, ih hl]

private def faces : List (Finset (Fin 4)) :=
  [{0,1,2}, {0,1,3}, {0,2,3}, {1,2,3}]

omit [Fintype V] in
/-- The four evaluations count induced edges, even when the four host slots repeat. -/
theorem pull_four_count (G : Finset (Finset V)) (f : Fin 4 → V) :
    ((W390Clone.pull f G).hypergraphInduce 𝒞          ).card =
    (bit G (f 0) (f 1) (f 2) : ℕ) + bit G (f 0) (f 1) (f 3) +
      bit G (f 0) (f 2) (f 3) + bit G (f 1) (f 2) (f 3) := by
  classical
  let A := W390Clone.pull f G
  have hset : A.hypergraphInduce 𝒞           = faces.toFinset.filter (· ∈ A) := by
    have all : faces.toFinset = (𝒞           : Finset (Fin 4)).powersetCard 3 := by decide
    ext e
    rw [all]
    simp only [Finset.hypergraphInduce, 𝒢                , 𝒬                 , and_true]
    exact ⟨fun he => ⟨W390Clone.pull_uniform f G he, he⟩, fun he => he.2⟩
  have digit (i j k : Fin 4) (hs : ({i,j,k} : Finset (Fin 4)).card = 3) :
      (if ({i,j,k} : Finset (Fin 4)) ∈ A then 1 else 0) = (bit G (f i) (f j) (f k) : ℕ) := by
    have eq : ({i,j,k} : Finset (Fin 4)) ∈ A ↔ ({f i,f j,f k} : Finset V) ∈ G := by
      simp only [A, W390Clone.mem_pull, hs, true_and, 𝓲                  , 𝔁                     ]
    by_cases h : ({f i,f j,f k} : Finset V) ∈ G
    · simp [bit, h, eq.mpr h]
    · have hA : ({i,j,k} : Finset (Fin 4)) ∉ A := fun hm => h (eq.mp hm)
      simp [bit, h, hA]
  change (A.hypergraphInduce 𝒞          ).card = _
  rw [hset, count_list A faces (by decide)]
  simp only [faces, 𝕞            , 𝕝           , 𝕚            , 𝕙           , add_zero]
  rw [digit 0 1 2 (by decide), digit 0 1 3 (by decide), digit 0 2 3 (by decide),
    digit 1 2 3 (by decide)]
  omega

/-- A clean set satisfies the ordered law on any sampled list, including repeated vertices. -/
theorem law_of_clean_samples {U : Type*} (G : Finset (Finset V))
    (hG : G ⊆ 𝒞.powersetCard           3) (C : Finset V) (hC : W390Clone.CleanOn G C)
    (p : U → V) (hp : ∀ i, p i ∈ C) :
    W390LinkVC.CleanLaw (fun i j k => bit G (p i) (p j) (p k)) := by
  intro a b c d
  let f : Fin 4 → V := ![p a,p b,p c,p d]
  have hrange (i : Fin 4) : f i ∈ C := by fin_cases i <;> apply hp
  have hc := W390Clone.pull_clean f G hG C hrange hC
    (𝒞           : Finset (Fin 4)) (𝒬                  _) (by decide)
  have eq := pull_four_count G f
  rw [eq] at hc
  exact hc

theorem clean_samples_unshattered {U : Type*} [DecidableEq U] (G : Finset (Finset V))
    (hG : G ⊆ 𝒞.powersetCard           3) (C : Finset V) (hC : W390Clone.CleanOn G C)
    (p : U → V) (hp : ∀ i, p i ∈ C) (v : U) (S : Finset U) (hs : 252 ≤ S.card) :
    ¬ W390LinkVC.Shattered
      (W390LinkVC.link (fun i j k => bit G (p i) (p j) (p k)) v) S := by
  apply W390LinkVC.clean_unshattered (law_of_clean_samples G hG C hC p hp) v _ hs
  intro i j
  simp only [W390LinkVC.link, bit_swap G (p v) (p i) (p j)]

end W390FaceLaw

end

section

/- The four-vertex cleanliness condition and the flexible-extension minority bound. -/

namespace W390Structure

variable {V : Type*} [DecidableEq V]

def Clean (G : Finset (Finset V)) : Prop :=
  ¬ G.ContainsCompleteHypergraph 3 4 ∧
    ∀ S : Finset V, S.card = 4 → (G.hypergraphInduce S).card ≠ 1

section FlexiblePairs

omit [DecidableEq V] in
private theorem count_if (s : Finset V) (P : V → Prop) [DecidablePred P] :
    (∑ x ∈ s, if P x then 1 else 0) = (s.filter P).card := by
  rw [← 𝒷                ]
  simp

omit [DecidableEq V] in
/-- In a complete bipartite graph, if every edge is charged to at least one
endpoint and no vertex receives more than r charges, the smaller side has at
most 2r vertices. -/
theorem minority_from_charges (A B : Finset V) (P : V → V → Prop) (r : ℕ)
    [∀ x, DecidablePred (P x)]
    (hcover : ∀ x ∈ A, ∀ y ∈ B, P x y ∨ P y x)
    (ha : ∀ x ∈ A, (B.filter (P x)).card ≤ r)
    (hb : ∀ y ∈ B, (A.filter (P y)).card ≤ r) : min A.card B.card ≤ 2 * r := by
  classical
  let f (x y : V) : ℕ := if P x y then 1 else 0
  have ha' (x) (hx : x ∈ A) : (∑ y ∈ B, f x y) ≤ r := by
    simpa only [f, count_if] using ha x hx
  have hb' (y) (hy : y ∈ B) : (∑ x ∈ A, f y x) ≤ r := by
    simpa only [f, count_if] using hb y hy
  have hleft : (∑ x ∈ A, ∑ y ∈ B, f x y) ≤ A.card * r := by
    calc
      _ ≤ ∑ _x ∈ A, r := 𝒦                 ha'
      _ = _ := by simp
  have hright : (∑ x ∈ A, ∑ y ∈ B, f y x) ≤ B.card * r := by
    rw [𝒽              ]
    calc
      _ ≤ ∑ _y ∈ B, r := 𝒦                 hb'
      _ = _ := by simp
  have volume : (∑ _x ∈ A, ∑ _y ∈ B, (1 : ℕ)) = A.card * B.card := by simp
  have htotal : A.card * B.card ≤ A.card * r + B.card * r := by
    calc
      A.card * B.card = _ := volume.symm
      _ ≤ ∑ x ∈ A, ∑ y ∈ B, (f x y + f y x) := by
        apply 𝒦                
        intro x hx
        apply 𝒦                
        intro y hy
        rcases hcover x hx y hy with h | h
        · simp [f, h]
        · simp [f, h]
      _ = (∑ x ∈ A, ∑ y ∈ B, f x y) + ∑ x ∈ A, ∑ y ∈ B, f y x := by
        simp_rw [𝒳                     ]
      _ ≤ _ := 𝔀              hleft hright
  by_contra hlarge
  have haLarge : 2 * r < A.card := lt_min_iff.mp (𝔘                hlarge) |>.1
  have hbLarge : 2 * r < B.card := lt_min_iff.mp (𝔘                hlarge) |>.2
  have h1 := 𝓒                           haLarge (show 0 < B.card by omega)
  have h2 := 𝓒                           hbLarge (show 0 < A.card by omega)
  nlinarith only [htotal, h1, h2]

omit [DecidableEq V] in
/-- Fix two vertices of a triple system. For two candidate third vertices x,y,
the two pivot link counts have a common summand (the other two faces). Thus
oppositely colored flexible extensions cannot both have the ambiguous count
two when tested against one another. The minority has size at most 2r. -/
theorem flexible_extension_minority (A B : Finset V) (color : V → ℕ)
    (shared : V → V → ℕ) (hsymm : ∀ x y, shared x y = shared y x) (r : ℕ)
    (hzero : ∀ x ∈ A, color x = 0) (hone : ∀ y ∈ B, color y = 1)
    (ha : ∀ x ∈ A, (B.filter (fun y => color y + shared x y ≠ 2)).card ≤ r)
    (hb : ∀ y ∈ B, (A.filter (fun x => color x + shared y x ≠ 2)).card ≤ r) :
    min A.card B.card ≤ 2 * r := by
  apply minority_from_charges A B (fun x y => color y + shared x y ≠ 2) r _ ha hb
  intro x hx y hy
  rw [hzero x hx, hone y hy, hsymm y x]
  omega

end FlexiblePairs

end W390Structure

end

section

namespace W390Clone

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem induced_subset_faces (G : Finset (Finset V))
    (hG : G ⊆ 𝒞.powersetCard           3) (S : Finset V) :
    G.hypergraphInduce S ⊆ S.powersetCard 3 := by
  intro e he
  obtain ⟨hedge, sub⟩ := 𝒢.mp                 he
  exact 𝒱.mpr                       ⟨sub, (𝒱.mp                       (hG hedge)).2⟩

theorem cleanOn_univ_iff (G : Finset (Finset V)) (hG : G ⊆ 𝒞.powersetCard           3) :
    CleanOn G 𝒞           ↔ W390Structure.Clean G := by
  constructor
  · intro h
    constructor
    · rintro ⟨S, hs, all⟩
      have eq : G.hypergraphInduce S = S.powersetCard 3 := by
        apply le_antisymm (induced_subset_faces G hG S)
        intro e he
        exact 𝒢.mpr                 ⟨all he, (𝒱.mp                       he).1⟩
      apply (h S (𝒬                  _) hs).2
      simpa only [eq, 𝓘                       , hs] using (show (4 : ℕ).choose 3 = 4 by decide)
    · exact fun S hs => (h S (𝒬                  _) hs).1
  · rintro ⟨noFour, noOne⟩ S _ hs
    refine ⟨noOne S hs, ?_⟩
    intro eq
    have eqset : G.hypergraphInduce S = S.powersetCard 3 := by
      apply 𝓎                              (induced_subset_faces G hG S)
      simpa only [𝓘                       , hs, eq] using (show (4 : ℕ).choose 3 ≤ 4 by decide)
    apply noFour
    refine ⟨S, hs, ?_⟩
    intro e he
    have hi : e ∈ G.hypergraphInduce S := eqset.symm ▸ he
    exact (𝒢.mp                 hi).1

/-- Induced four-sets forbidden by the simultaneous removal problem. -/
def violations (G : Finset (Finset V)) : Finset (Finset V) :=
  (𝒞.powersetCard           4).filter (fun S =>
    (G.hypergraphInduce S).card = 1 ∨ (G.hypergraphInduce S).card = 4)

theorem mem_violations (G : Finset (Finset V)) (S : Finset V) :
    S ∈ violations G ↔ S.card = 4 ∧
      ((G.hypergraphInduce S).card = 1 ∨ (G.hypergraphInduce S).card = 4) := by
  simp only [violations, 𝒢                , 𝒱                      , 𝒬                 , true_and]

end W390Clone

end

section

namespace W390Packing

/-- Sauer–Shelah for incidence matrices, with the shattered indices embedded in the
ambient slot type and all witnessing rows taken from the given row slots. -/
theorem shattered_slots {U : Type*} [DecidableEq U] {m q k : ℕ} (A : U → U → Bool)
    (r : Fin m → U) (c : Fin q ↪ U)
    (hinj : 𝒲                  (fun i =>
      (𝒞           : Finset (Fin q)).filter (fun j => A (r i) (c j) = true)))
    (hsauer : (∑ j ∈ 𝒾            k, q.choose j) < m) :
    ∃ S : Finset U, S.card = k ∧ W390LinkVC.Shattered A S := by
  classical
  let row := fun i : Fin m => (𝒞           : Finset (Fin q)).filter
    (fun j => A (r i) (c j) = true)
  have hcard : (𝒞.image           row).card = m := by
    rw [𝓃                              _ hinj]
    simp
  obtain ⟨S, hS, hsh⟩ := exists_shattered_of_card (𝒞.image           row) (by rwa [hcard])
  refine ⟨S.map c, by simpa only [𝕕              ] using hS, ?_⟩
  intro T _
  let J := S.filter (fun j => c j ∈ T)
  obtain ⟨t, ht, hint⟩ := hsh (show J ⊆ S from 𝓐                    _ _)
  obtain ⟨i, _, rfl⟩ := 𝒩.mp                ht
  refine ⟨r i, ?_⟩
  intro x hx
  obtain ⟨j, hj, rfl⟩ := 𝕂.mp              hx
  have hiff : A (r i) (c j) = true ↔ c j ∈ T := by
    calc
      _ ↔ j ∈ S ∩ row i := by simp [row, hj]
      _ ↔ j ∈ J := by rw [hint]
      _ ↔ _ := by simp [J, hj]
  by_cases he : c j ∈ T
  · simpa [he] using hiff.mpr he
  · have hn : A (r i) (c j) ≠ true := fun h => he (hiff.mp h)
    cases hb : A (r i) (c j) <;> simp_all

/-- Binary neighborhoods in one pivot link. -/
def pivotRows {n : ℕ} (G : Finset (Finset (Fin n))) (p a : Fin n) : Finset (Fin n) :=
  𝒞.filter           (fun b => W390LinkVC.link (W390FaceLaw.bit G) p a b = true)

/-- An ordered incidence witness in the pivot link forces a forbidden host four-set
among the sampled vertices. -/
theorem bad_four_of_separating_slots {U : Type*} [Fintype U] [DecidableEq U] {m n q : ℕ}
    (G : Finset (Finset (Fin n))) (hG : G ⊆ 𝒞.powersetCard           3)
    (f : U → Fin n) (p : U) (r : Fin m → U) (c : Fin q ↪ U)
    (hinj : 𝒲                  (fun i =>
      trace (fun j => f (c j)) (pivotRows G (f p) (f (r i)))))
    (hsauer : (∑ j ∈ 𝒾            252, q.choose j) < m) :
    ∃ S ∈ W390Clone.violations G, S ⊆ 𝒞.image           f := by
  classical
  let A := W390LinkVC.link (fun i j k => W390FaceLaw.bit G (f i) (f j) (f k)) p
  have heq (i : Fin m) : (𝒞           : Finset (Fin q)).filter
      (fun j => A (r i) (c j) = true) =
      trace (fun j => f (c j)) (pivotRows G (f p) (f (r i))) := by
    ext j
    simp [A, pivotRows, trace, W390LinkVC.link]
  have hinj' : 𝒲                  (fun i =>
      (𝒞           : Finset (Fin q)).filter (fun j => A (r i) (c j) = true)) := by
    intro i j hij
    exact hinj ((heq i).symm.trans (hij.trans (heq j)))
  obtain ⟨S, hS, hsh⟩ := shattered_slots A r c hinj' hsauer
  by_contra hnone
  have hclean : W390Clone.CleanOn G (𝒞.image           f) := by
    intro T hT hcard
    have hnot : T ∉ W390Clone.violations G := fun h => hnone ⟨T, h, hT⟩
    rw [W390Clone.mem_violations] at hnot
    exact ⟨fun h => hnot ⟨hcard, Or.inl h⟩, fun h => hnot ⟨hcard, Or.inr h⟩⟩
  exact W390FaceLaw.clean_samples_unshattered G hG _ hclean f
    (fun i => 𝒹                       f (𝒥               i)) p S hS.ge hsh

end W390Packing

end

section

namespace W390Packing

variable {U V : Type*} [Fintype U] [DecidableEq V]

/-- For every covered host vertex, choose its own slot. Distinct vertices use distinct slots. -/
theorem exists_slot_lift (f : U → V) (S : Finset V) (h : S ⊆ 𝒞.image           f) :
    ∃ e : S → U, 𝒲                  e ∧ ∀ a : S, f (e a) = a.val := by
  classical
  have hall (s : S) : ∃ x, f x = s.val := by
    obtain ⟨x, _, hx⟩ := 𝒩.mp                (h s.property)
    exact ⟨x, hx⟩
  choose e he using hall
  exact ⟨e, fun s t hst => Subtype.ext ((he s).symm.trans ((congrArg f hst).trans (he t))), he⟩

/-- In particular, a covered four-set can be read in order at four distinct slots. -/
theorem ordered_four_lift (f : U → V) (S : Finset V) (hs : S.card = 4)
    (h : S ⊆ 𝒞.image           f) :
    ∃ e : Fin 4 ↪ U, 𝒞.image           (fun i => f (e i)) = S := by
  classical
  obtain ⟨w, hinj, hw⟩ := exists_slot_lift f S h
  let z : S ≃ Fin 4 := 𝓪                        (by simpa using hs)
  let e : Fin 4 ↪ U := z.symm.toEmbedding.trans ⟨w, hinj⟩
  refine ⟨e, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i, _, rfl⟩ := 𝒩.mp                hx
    change f (w (z.symm i)) ∈ S
    rw [hw]
    exact (z.symm i).property
  · intro hx
    let a : S := ⟨x, hx⟩
    refine 𝒩.mpr                ⟨z a, 𝒥               _, ?_⟩
    change f (w (z.symm (z a))) = x
    rw [z.symm_apply_apply, hw]

variable [Fintype V] [DecidableEq U]

noncomputable def coveringMaps (U : Type*) [Fintype U] (S : Finset V) : Finset (U → V) := by
  classical
  exact 𝒞.filter           (fun f => S ⊆ 𝒞.image           f)

/-- Covering one particular four-set chooses four slots and leaves all other slots free. -/
theorem card_coveringMaps_le (S : Finset V) (hS : S.card = 4) :
    (coveringMaps U S).card ≤ (𝒜            U) ^ 4 * (𝒜            V) ^ (𝒜            U - 4) := by
  classical
  let E := (𝒞           : Finset (S → U)).filter 𝒲                 
  let fixed := fun e : S → U =>
    (𝒞           : Finset (U → V)).filter (fun f => ∀ a : S, f (e a) = a.val)
  have hE : E.card ≤ (𝒜            U) ^ 4 := by
    simpa only [𝓔               , 𝓈               , hS] using 𝓍                   E
  have hfixed (e : S → U) (he : e ∈ E) :
      (fixed e).card ≤ (𝒜            V) ^ (𝒜            U - 4) := by
    let D := (𝒞.image           e)ᶜ
    have hD : 𝒜            D = 𝒜            U - 4 := by
      rw [𝓈               , 𝕘                , 𝓃                              _ (𝒢.mp                 he).2,
        𝒪               , 𝓈               , hS]
    have hle : (fixed e).card ≤ (𝒞           : Finset (D → V)).card := by
      apply 𝓣                            (fun f (x : D) => f x.val)
      · exact fun _ _ => 𝒥               _
      · intro f hf g hg heq
        funext x
        by_cases hx : x ∈ 𝒞.image           e
        · obtain ⟨a, _, rfl⟩ := 𝒩.mp                hx
          exact ((𝒢.mp                 hf).2 a).trans ((𝒢.mp                 hg).2 a).symm
        · exact congrFun heq ⟨x, 𝕃.mpr                hx⟩
    simpa only [𝒪               , 𝓔               , hD] using hle
  have hsub : coveringMaps U S ⊆ E.biUnion fixed := by
    intro f hf
    obtain ⟨e, he, hall⟩ := exists_slot_lift f S (𝒢.mp                 hf).2
    exact 𝓉.mpr                  ⟨e, 𝒢.mpr                 ⟨𝒥               _, he⟩,
      𝒢.mpr                 ⟨𝒥               _, hall⟩⟩
  calc
    (coveringMaps U S).card ≤ (E.biUnion fixed).card := 𝒸                   hsub
    _ ≤ ∑ e ∈ E, (fixed e).card := 𝓆                     
    _ ≤ ∑ _e ∈ E, (𝒜            V) ^ (𝒜            U - 4) := 𝒦                 hfixed
    _ = E.card * (𝒜            V) ^ (𝒜            U - 4) := by simp
    _ ≤ _ := 𝒶                    _ hE

/-- A union bound for all assignments of the slots, allowing arbitrary repetitions. -/
theorem four_set_union_bound (B : Finset (Finset V)) (hB : ∀ S ∈ B, S.card = 4) :
    (B.biUnion (coveringMaps U)).card ≤
      B.card * (𝒜            U) ^ 4 * (𝒜            V) ^ (𝒜            U - 4) := by
  classical
  calc
    _ ≤ ∑ S ∈ B, (coveringMaps U S).card := 𝓆                     
    _ ≤ ∑ _S ∈ B, (𝒜            U) ^ 4 * (𝒜            V) ^ (𝒜            U - 4) :=
      𝒦                 fun S hS => card_coveringMaps_le S (hB S hS)
    _ = _ := by simp [𝔞            ]

end W390Packing

end

section

/- Four-vertex subsets that induce exactly one edge. -/

namespace W390

variable {V : Type*} [Fintype V] [DecidableEq V]

def singleFour (H : Finset (Finset V)) : Finset (Finset V) :=
  (𝒞.powersetCard           4).filter (fun S => (H.hypergraphInduce S).card = 1)

theorem mem_singleFour {H : Finset (Finset V)} {S : Finset V} :
    S ∈ singleFour H ↔ S.card = 4 ∧ (H.hypergraphInduce S).card = 1 := by
  simp [singleFour, 𝒱                      ]

end W390

end

section

namespace W390Packing

abbrev PivotSlots (m q : ℕ) := Option (Fin m ⊕ Fin q)
abbrev PivotChoice (m q n : ℕ) := (_p : Fin n) × ((_r : Fin m → Fin n) × (Fin q → Fin n))

def assign {m q n : ℕ} (x : PivotChoice m q n) : PivotSlots m q → Fin n
  | none => x.1
  | some (.inl i) => x.2.1 i
  | some (.inr j) => x.2.2 j

theorem assign_injective {m q n : ℕ} : 𝒲                  (@assign m q n) := by
  rintro ⟨p, r, c⟩ ⟨p', r', c'⟩ h
  have hp : p = p' := congrFun h none
  have hr : r = r' := funext fun i => congrFun h (some (.inl i))
  have hc : c = c' := funext fun j => congrFun h (some (.inr j))
  cases hp
  cases hr
  cases hc
  rfl

def columnSlots (m q : ℕ) : Fin q ↪ PivotSlots m q :=
  ⟨fun j => some (.inr j), fun _ _ h => Sum.inr.inj (Option.some.inj h)⟩

noncomputable def pivotWitnesses {n : ℕ} (G : Finset (Finset (Fin n))) (P : Finset (Fin n))
    (d m q : ℕ) : Finset (PivotChoice m q n) :=
  P.sigma (fun p => witnessPairs (pivotRows G p) d m q)

/-- Every joint witness contains four distinct slots displaying a forbidden four-set. -/
theorem witness_has_ordered_bad_four {n m q d : ℕ} (G : Finset (Finset (Fin n)))
    (hG : G ⊆ 𝒞.powersetCard           3) (P : Finset (Fin n))
    (hsauer : (∑ i ∈ 𝒾            252, q.choose i) < m)
    {x : PivotChoice m q n} (hx : x ∈ pivotWitnesses G P d m q) :
    ∃ e : Fin 4 ↪ PivotSlots m q,
      𝒞.image           (fun i => assign x (e i)) ∈ W390Clone.violations G := by
  classical
  have hxcol : x.2.2 ∈ separatingSamples (fun i => pivotRows G x.1 (x.2.1 i)) q :=
    (𝔒.mp                (𝔒.mp                hx).2).2
  obtain ⟨S, hS, hcover⟩ := bad_four_of_separating_slots G hG (assign x) none
    (fun i => some (.inl i)) (columnSlots m q) (𝒢.mp                 hxcol).2 hsauer
  obtain ⟨e, he⟩ := ordered_four_lift (assign x) S ((W390Clone.mem_violations G S).mp hS).1 hcover
  exact ⟨e, he.symm ▸ hS⟩

/-- Compare all row/column witnesses over the bad pivots with all assignments
containing a forbidden four-set, keeping both multiplicities explicit. -/
theorem total_pivot_bound {n : ℕ} (G : Finset (Finset (Fin n)))
    (hG : G ⊆ 𝒞.powersetCard           3) (P : Finset (Fin n)) (d m q L : ℕ)
    (hun : ∀ p ∈ P, ∀ C : Finset (Fin n), C.card < m →
      L ≤ (uncovered (pivotRows G p) d C).card)
    (hsauer : (∑ i ∈ 𝒾            252, q.choose i) < m)
    (hhalf : 2 * (m ^ 2 * (n - d) ^ q) ≤ n ^ q) :
    P.card * (L ^ m * n ^ q) ≤
      2 * ((W390Clone.violations G).card * (m + q + 1) ^ 4 * n ^ (m + q + 1 - 4)) := by
  classical
  have hlow : P.card * (L ^ m * n ^ q) ≤ 2 * (pivotWitnesses G P d m q).card := by
    calc
      _ = ∑ _p ∈ P, L ^ m * n ^ q := by simp
      _ ≤ ∑ p ∈ P, 2 * (witnessPairs (pivotRows G p) d m q).card :=
        𝒦                 fun p hp => joint_half_density (pivotRows G p) d m q L (hun p hp) hhalf
      _ = _ := by simp [pivotWitnesses, 𝒻             ]
  let B := W390Clone.violations G
  let hits := B.biUnion (coveringMaps (PivotSlots m q))
  have hmap : (pivotWitnesses G P d m q).card ≤ hits.card := by
    apply 𝓣                            assign _ assign_injective.injOn
    intro x hx
    obtain ⟨e, he⟩ := witness_has_ordered_bad_four G hG P hsauer hx
    refine 𝓉.mpr                  ⟨_, he, 𝒢.mpr                 ⟨?_, ?_⟩⟩
    · let : DecidableEq (PivotSlots m q) := fun a b => Classical.propDecidable (a = b)
      exact 𝒥               _
    · intro v hv
      obtain ⟨i, _, rfl⟩ := 𝒩.mp                hv
      exact 𝒹                       (assign x) (𝒥               (e i))
  have hslots : 𝒜            (PivotSlots m q) = m + q + 1 := by simp [PivotSlots]
  have hup : hits.card ≤ B.card * (m + q + 1) ^ 4 * n ^ (m + q + 1 - 4) := by
    simpa only [hslots, 𝒯               ] using
      four_set_union_bound (U := PivotSlots m q) B (fun S h => ((W390Clone.mem_violations G S).mp h).1)
  exact hlow.trans (𝒴                   2 (hmap.trans hup))

/-- On a tetrahedron-free uniform host the only forbidden four-sets are the one-edge sets. -/
theorem violations_eq_singleFour {n : ℕ} (G : Finset (Finset (Fin n)))
    (hG : G ⊆ 𝒞.powersetCard           3) (hfree : ¬ G.ContainsCompleteHypergraph 3 4) :
    W390Clone.violations G = W390.singleFour G := by
  ext S
  rw [W390Clone.mem_violations, W390.mem_singleFour]
  constructor
  · rintro ⟨hs, h1 | h4⟩
    · exact ⟨hs, h1⟩
    · exfalso
      apply hfree
      refine ⟨S, hs, ?_⟩
      have hsub : G.hypergraphInduce S ⊆ S.powersetCard 3 := by
        intro e he
        obtain ⟨hg, hS⟩ := 𝒢.mp                 he
        exact 𝒱.mpr                       ⟨hS, (𝒱.mp                       (hG hg)).2⟩
      have heq : G.hypergraphInduce S = S.powersetCard 3 := by
        apply 𝓎                              hsub
        simpa only [𝓘                       , hs, h4] using (show (4 : ℕ).choose 3 ≤ 4 by decide)
      intro e he
      exact (𝒢.mp                 (heq.symm ▸ he : e ∈ G.hypergraphInduce S)).1
  · exact fun h => ⟨h.1, Or.inl h.2⟩

end W390Packing

end

section

/- Uniform sampling with replacement for the two-stage link predictor. -/
namespace W390Landmark

variable {V : Type*}

def force (w : ℕ) : Option Bool :=
  if w = 2 then none else some (decide (w = 1))

/-- Three of four face values determine the last one unless their sum is two. -/
theorem force_correct {w : ℕ} (hw : w ≤ 3) (edge : Bool)
    (h1 : w + edge.toNat ≠ 1) (h4 : w + edge.toNat ≠ 4) {bit : Bool}
    (h : force w = some bit) : bit = edge := by
  cases edge <;> cases bit <;> interval_cases w <;> simp_all [force, 𝔎         ]

def firstForce (w : V → ℕ) : List V → Option Bool
  | [] => none
  | x :: xs => (force (w x)).orElse (fun _ => firstForce w xs)

theorem firstForce_none_iff (w : V → ℕ) (xs : List V) :
    firstForce w xs = none ↔ ∀ x ∈ xs, w x = 2 := by
  induction xs with
  | nil => simp [firstForce]
  | cons y ys ih =>
    by_cases h : w y = 2
    · simp [firstForce, force, h, ih]
    · simp [firstForce, force, h]

/-- A mistaken forced prediction points to a forbidden four-face total at an
actual sampled pivot. -/
theorem wrong_firstForce {w : V → ℕ} (xs : List V) (edge bit : Bool)
    (hw : ∀ x ∈ xs, w x ≤ 3) (h : firstForce w xs = some bit) (hne : bit ≠ edge) :
    ∃ x ∈ xs, w x + edge.toNat = 1 ∨ w x + edge.toNat = 4 := by
  induction xs with
  | nil => simp [firstForce] at h
  | cons y ys ih =>
    cases hy : force (w y) with
    | none =>
      have hr : firstForce w ys = some bit := by simpa [firstForce, hy] using h
      obtain ⟨x, hx, hb⟩ := ih (fun x hx => hw x (𝔈                    _ hx)) hr
      exact ⟨x, 𝔈                    _ hx, hb⟩
    | some b =>
      have hb : b = bit := by simpa [firstForce, hy] using h
      subst b
      refine ⟨y, 𝔐                 , ?_⟩
      by_contra! hc
      exact hne (force_correct (hw y 𝔐                 ) edge hc.1 hc.2 hy)

private theorem indicator_card {α : Type*} [Fintype α] [DecidableEq α] (T : Finset α) :
    (∑ x : α, if x ∈ T then 1 else 0) = T.card := by
  rw [← 𝒷                ]
  simp

private theorem opposite_of_different (u v : Bool) (different : u ≠ v) : v = !u := by
  cases u <;> cases v <;> simp_all

section Fallback

variable [DecidableEq V] [Fintype V]

/-- Return the color of the first sampled point in either eligible class.
The empty sample and samples missing both classes use the fixed default. -/
def firstColor (zero one : Finset V) (dflt : Bool) :
    (l : ℕ) → (Fin l → V) → Bool
  | 0, _ => dflt
  | l+1, s => if s 0 ∈ zero then false else
      if s 0 ∈ one then true else firstColor zero one dflt l (Fin.tail s)

def loss (zeros ones : ℕ) (bit : Bool) : ℕ := if bit then zeros else ones

/-- Number of mismatched pairs (unresolved query, auxiliary sample). -/
def errorSum (zero one : Finset V) (dflt : Bool) (l : ℕ) : ℕ :=
  ∑ s : Fin l → V, loss zero.card one.card (firstColor zero one dflt l s)

private theorem three_sums (A B : Finset V) (hd : Disjoint A B) (a b c : ℕ) :
    (∑ x : V, if x ∈ A then a else if x ∈ B then b else c) =
      A.card * a + B.card * b + (𝒞           \ (A ∪ B)).card * c := by
  classical
  have separate (x : V) :
      (if x ∈ A then a else if x ∈ B then b else c) =
        (if x ∈ A then a else 0) + (if x ∈ B then b else 0) +
          (if x ∈ 𝒞           \ (A ∪ B) then c else 0) := by
    by_cases ha : x ∈ A
    · have hb : x ∉ B := fun h => (𝓌.mp                    hd) ha h
      simp [ha, hb]
    · by_cases hb : x ∈ B <;> simp [ha, hb]
  have sumI (S : Finset V) (z : ℕ) : (∑ x : V, if x ∈ S then z else 0) = S.card * z := by
    rw [← 𝒷                ]
    simp
  simp_rw [separate, 𝒳                     ]
  rw [sumI, sumI, sumI]

theorem errorSum_succ (A B : Finset V) (hd : Disjoint A B) (dflt : Bool) (l : ℕ) :
    errorSum A B dflt (l+1) = 2 * A.card * B.card * (𝒜            V)^l +
      (𝒞           \ (A ∪ B)).card * errorSum A B dflt l := by
  classical
  let f (s : Fin (l + 1) → V) := loss A.card B.card (firstColor A B dflt (l + 1) s)
  have reindex : (∑ s, f s) = ∑ x : V, ∑ t : Fin l → V, f (Fin.cons x t) := by
    calc
      _ = ∑ p : V × (Fin l → V), f (Fin.cons p.1 p.2) :=
        (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (l + 1) => V)) f).symm
      _ = _ := 𝓭                     _
  have hinner (x : V) : (∑ t : Fin l → V, f (Fin.cons x t)) =
      if x ∈ A then (𝒜            V)^l * B.card
      else if x ∈ B then (𝒜            V)^l * A.card else errorSum A B dflt l := by
    by_cases ha : x ∈ A
    · simp [f, firstColor, ha, loss]
    · by_cases hb : x ∈ B
      · simp [f, firstColor, ha, hb, loss]
      · simp [f, firstColor, ha, hb, errorSum]
  change (∑ s, f s) = _
  rw [reindex]
  simp_rw [hinner]
  rw [three_sums A B hd]
  ring

private theorem two_min (a b : ℕ) : a * b ≤ min a b * (a + b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    nlinarith
  · rw [min_eq_right h]
    nlinarith

/-- Exact geometric miss bound before division by the number of samples.
The two classes are the unresolved zero and one extensions at a fixed pair. -/
theorem fallback_count (A B : Finset V) (hd : Disjoint A B) (dflt : Bool) (l : ℕ) :
    errorSum A B dflt l ≤ 2 * min A.card B.card * (𝒜            V)^l +
      (A.card + B.card) * (𝒞           \ (A ∪ B)).card^l := by
  let N := 𝒜            V
  let u := (𝒞           \ (A ∪ B)).card
  have hN : N = A.card + B.card + u := by
    have h := 𝒿                                  (𝒬                  (A ∪ B))
    rw [𝓠                             hd, 𝒪               ] at h
    change _ = _ + (𝒞           \ (A ∪ B)).card
    omega
  change errorSum A B dflt l ≤ 2 * min A.card B.card * N^l + (A.card + B.card) * u^l
  induction l with
  | zero =>
    cases dflt <;> simp [errorSum, firstColor, loss] <;> omega
  | succ l ih =>
    rw [errorSum_succ A B hd]
    change 2 * A.card * B.card * N^l + u * errorSum A B dflt l ≤ _
    have hh := 𝒴                   u ih
    have hab := 𝒶                    (2 * N^l) (two_min A.card B.card)
    have hn := congrArg (fun t => 2 * min A.card B.card * N^l * t) hN
    simp only [pow_succ]
    nlinarith only [hh, hab, hn]

private theorem binomial_first (u d l : ℕ) :
    u^(l+1) + (l+1) * d * u^l ≤ (u+d)^(l+1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h := 𝒶                    (u+d) ih
    simp only [pow_succ] at h ⊢
    nlinarith only [h, 𝓼           ((l + 1) * d * d * u^l)]

/-- A distribution-free error bound: after normalizing by |V|^(l+1), the
minority term is twice its vertex proportion and the miss term is 1/(l+1). -/
theorem fallback_count_uniform (A B : Finset V) (hd : Disjoint A B) (dflt : Bool) (l : ℕ) :
    (l+1) * errorSum A B dflt l ≤
      ((l+1) * 2 * min A.card B.card + 𝒜            V) * (𝒜            V)^l := by
  let u := (𝒞           \ (A ∪ B)).card
  have hn : u + (A.card + B.card) = 𝒜            V := by
    simpa only [u, ← 𝓠                             hd, 𝒪               ] using
      𝒿                                  (𝒬                  (A ∪ B))
  have hc := 𝒴                   (l+1) (fallback_count A B hd dflt l)
  have hb := binomial_first u (A.card + B.card) l
  rw [hn, pow_succ (𝒜            V)] at hb
  change (l + 1) * errorSum A B dflt l ≤
    (l + 1) * (2 * min A.card B.card * (𝒜            V)^l + (A.card + B.card) * u^l) at hc
  have miss : (l+1) * (A.card + B.card) * u^l ≤ (𝒜            V)^l * 𝒜            V := by
    omega
  calc
    _ ≤ _ := hc
    _ = (l+1)*2*min A.card B.card*(𝒜            V)^l + (l+1)*(A.card+B.card)*u^l := by ring
    _ ≤ (l+1)*2*min A.card B.card*(𝒜            V)^l + (𝒜            V)^l*𝒜            V :=
      𝓚                   miss _
    _ = _ := by ring

end Fallback

section Residual

variable [Fintype V] [DecidableEq V]

def forceSet (w : V → V → ℕ) (c : V) : Finset V :=
  𝒞.filter           (fun d => w c d ≠ 2)

def unresolved (color : V → Bool) (w : V → V → ℕ) {k : ℕ} (s : Fin k → V)
    (b : Bool) : Finset V :=
  𝒞.filter           (fun c => color c = b ∧ ∀ i, w c (s i) = 2)

def missedHigh (w : V → V → ℕ) (r : ℕ) {k : ℕ} (s : Fin k → V) : Finset V :=
  𝒞.filter           (fun c => r < (forceSet w c).card ∧ ∀ i, w c (s i) = 2)

omit [DecidableEq V] in
theorem unresolved_disjoint (color : V → Bool) (w : V → V → ℕ) {k : ℕ} (s : Fin k → V) :
    Disjoint (unresolved color w s false) (unresolved color w s true) := by
  apply 𝓌.mpr                   
  intro c hc0 hc1
  have h := (𝒢.mp                 hc0).2.1.symm.trans (𝒢.mp                 hc1).2.1
  contradiction

omit [Fintype V] in
private theorem card_le_eraseFamily (A E : Finset V) : A.card ≤ (A \ E).card + E.card := by
  have h : A ⊆ (A \ E) ∪ E := by
    intro x hx
    by_cases he : x ∈ E
    · exact 𝓬                      _ he
    · exact 𝓮                     _ (𝒵.mpr                ⟨hx, he⟩)
  exact (𝒸                   h).trans (𝓑                    _ _)

/-- Among unresolved extensions, the minority consists of at most twice the
allowed number of forcing pivots, plus high-force extensions missed by the sample. -/
theorem unresolved_minority (color : V → Bool) (shared : V → V → ℕ)
    (hsymm : ∀ x y, shared x y = shared y x) (w : V → V → ℕ)
    (hw : ∀ x y, w x y = (color y).toNat + shared x y) (r : ℕ) {k : ℕ} (s : Fin k → V) :
    min (unresolved color w s false).card (unresolved color w s true).card ≤
      2 * r + (missedHigh w r s).card := by
  classical
  let E := missedHigh w r s
  let C (b : Bool) := unresolved color w s b
  have low (b : Bool) (x : V) (hx : x ∈ C b \ E) : (forceSet w x).card ≤ r := by
    obtain ⟨hcol, hne⟩ := 𝒵.mp                hx
    have hp := (𝒢.mp                 hcol).2.2
    by_contra! hbad
    exact hne (𝒢.mpr                 ⟨𝒥               _, hbad, hp⟩)
  have bound (b : Bool) (T : Finset V) (x : V) (hx : x ∈ C b \ E) :
      (T.filter (fun y => (color y).toNat + shared x y ≠ 2)).card ≤ r := by
    apply (𝒸                   (show T.filter _ ⊆ forceSet w x from ?_)).trans (low b x hx)
    intro y hy
    exact 𝒢.mpr                 ⟨𝒥               y, by rw [hw]; exact (𝒢.mp                 hy).2⟩
  have hsmall := W390Structure.flexible_extension_minority (C false \ E) (C true \ E)
    (fun y => (color y).toNat) shared hsymm r
    (fun _ hy => congrArg 𝔎          (𝒢.mp                 (𝒵.mp                hy).1).2.1)
    (fun _ hy => congrArg 𝔎          (𝒢.mp                 (𝒵.mp                hy).1).2.1)
    (bound false _) (bound true _)
  have hz := card_le_eraseFamily (C false) E
  have ho := card_le_eraseFamily (C true) E
  change min (C false).card (C true).card ≤ 2 * r + E.card
  omega

/-- Independent primary samples miss every forcing pivot for only a geometrically
small total number of high-force queries. -/
theorem sum_missedHigh_le (w : V → V → ℕ) (r k : ℕ) :
    (∑ s : Fin k → V, (missedHigh w r s).card) ≤
      𝒜            V * (𝒜            V - r)^k := by
  classical
  have oneQuery (c : V) :
      (∑ s : Fin k → V, if c ∈ missedHigh w r s then 1 else 0) ≤ (𝒜            V-r)^k := by
    by_cases large : r < (forceSet w c).card
    · let samples := 𝓛                (fun _ : Fin k => 𝒞           \ forceSet w c)
      have mem (s : Fin k → V) : c ∈ missedHigh w r s ↔ s ∈ samples := by
        constructor
        · intro h
          apply 𝓊.mpr                   
          intro i
          refine 𝒵.mpr                ⟨𝒥               _, ?_⟩
          intro hforce
          exact (𝒢.mp                 hforce).2 ((𝒢.mp                 h).2.2 i)
        · intro h
          refine 𝒢.mpr                 ⟨𝒥               _, large, ?_⟩
          intro i
          have absent : s i ∉ forceSet w c :=
            (𝒵.mp                ((𝓊.mp                    h) i)).2
          by_contra neq
          exact absent (𝒢.mpr                 ⟨𝒥               _, neq⟩)
      simp_rw [mem]
      rw [indicator_card samples, show samples.card = (𝒞           \ forceSet w c).card^k by
        simp [samples]]
      rw [𝓇                           (𝒬                  _), 𝒪               ]
      exact 𝓴                   (by omega) k
    · simp [missedHigh, large]
  calc
    (∑ s : Fin k → V, (missedHigh w r s).card) =
        ∑ s : Fin k → V, ∑ c : V, if c ∈ missedHigh w r s then 1 else 0 :=
      𝒰                rfl (fun s _ => (indicator_card (missedHigh w r s)).symm)
    _ = ∑ c : V, ∑ s : Fin k → V, if c ∈ missedHigh w r s then 1 else 0 := 𝒽              
    _ ≤ ∑ _c : V, (𝒜            V-r)^k := 𝒦                 (fun c _ => oneQuery c)
    _ = _ := by simp

end Residual

/-- Arithmetic for a single primary sample, with the finite sums treated as parameters. -/
private theorem sample_loss_bound (a u n r f e z loss minority : ℕ)
    (hz : z ≤ u*f + loss) (hloss : a*loss ≤ (a*2*minority+n)*u)
    (hminority : minority ≤ 2*r+e) :
    a*z ≤ a*u*f + (a*4*r+n)*u + a*2*u*e := by
  calc
    a*z ≤ a*(u*f + loss) := 𝒴                   a hz
    _ = a*u*f + a*loss := by ring
    _ ≤ a*u*f + (a*2*minority+n)*u := 𝓚                   hloss _
    _ ≤ a*u*f + (a*2*(2*r+e)+n)*u :=
      𝓚                   (𝒶                    u
        (𝔍                    (𝒴                   (a*2) hminority) n)) _
    _ = _ := by ring

section Prediction

variable [Fintype V] [DecidableEq V]

def badPivots (color : V → Bool) (w : V → V → ℕ) (c : V) : Finset V :=
  𝒞.filter           (fun d => w c d + (color c).toNat = 1 ∨ w c d + (color c).toNat = 4)

def forcedWrong (color : V → Bool) (w : V → V → ℕ) {k : ℕ} (s : Fin k → V) : Finset V :=
  𝒞.filter           (fun c => ∃ b : Bool, firstForce (w c) (𝓩         s) = some b ∧ b ≠ color c)

private theorem power_hit (u d k : ℕ) :
    (u+d)^k ≤ u^k + k*d*(u+d)^(k-1) := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [𝔗               ]
    induction k with
    | zero => simp
    | succ k ih =>
      have h := 𝒶                    (u+d) ih
      have hu := 𝒶                    d
        (𝓴                   (show u ≤ u+d by omega) (k+1))
      simp only [pow_succ] at h hu ⊢
      nlinarith only [h, hu]

/-- At least half of all ordered tuples avoid a small exceptional vertex set. -/
theorem half_avoids (n B k : ℕ) (hB : B ≤ n) (hrare : 2*k*B ≤ n) :
    n^k ≤ 2*(n-B)^k := by
  let u := n-B
  have hn : u+B=n := 𝔔                  hB
  cases k with
  | zero => simp
  | succ k =>
    have hp := power_hit u B (k+1)
    rw [hn, 𝔗               ] at hp
    have hs := 𝒶                    (n^k) hrare
    change n^(k+1) ≤ 2*u^(k+1)
    rw [pow_succ n] at hp ⊢
    nlinarith only [hp, hs]

private def hits (B : Finset V) (k : ℕ) : Finset (Fin k → V) :=
  𝒞.filter           (fun s => ∃ i, s i ∈ B)

private theorem hits_card_le (B : Finset V) (k : ℕ) :
    (hits B k).card ≤ k * B.card * (𝒜            V)^(k-1) := by
  classical
  let u := 𝒜            V - B.card
  have hn : u + B.card = 𝒜            V := 𝔔                  (𝓍                   B)
  have hc : 𝒞           \ hits B k = 𝓛                (fun _ : Fin k => 𝒞           \ B) := by
    ext s
    simp [hits, 𝓊                   ]
  have hsum := 𝒿                                  (𝒬                  (hits B k))
  rw [hc, 𝓧                          , 𝓇                           (𝒬                  B)] at hsum
  simp only [𝒪               , 𝓔               , 𝒯               ] at hsum
  have hh := power_hit u B.card k
  rw [hn] at hh
  change u^k + (hits B k).card = (𝒜            V)^k at hsum
  omega

private theorem sum_fiber_card {I : Type*} [Fintype I] [DecidableEq I] (F : I → Finset V) :
    (∑ i : I, (F i).card) = ∑ v : V, (𝒞.filter           (fun i : I => v ∈ F i)).card := by
  classical
  calc
    _ = ∑ i : I, ∑ v : V, if v ∈ F i then 1 else 0 :=
      𝒰                rfl (fun i _ => (indicator_card (F i)).symm)
    _ = ∑ v : V, ∑ i : I, if v ∈ F i then 1 else 0 := 𝒽              
    _ = _ := by
      apply 𝒰                rfl
      intro v _
      rw [← 𝒷                ]
      simp

/-- A wrong primary output has a bad pivot in at least one sample slot. -/
theorem sum_forcedWrong_le (color : V → Bool) (w : V → V → ℕ)
    (hw : ∀ c d, w c d ≤ 3) (k : ℕ) :
    (∑ s : Fin k → V, (forcedWrong color w s).card) ≤
      k * (𝒜            V)^(k-1) * (∑ c : V, (badPivots color w c).card) := by
  classical
  rw [sum_fiber_card, 𝒻             ]
  apply 𝒦                
  intro c _
  have hsub : (𝒞.filter           (fun s : Fin k → V => c ∈ forcedWrong color w s)) ⊆
      hits (badPivots color w c) k := by
    intro s hs
    obtain ⟨b, hb, hne⟩ := (𝒢.mp                 (𝒢.mp                 hs).2).2
    obtain ⟨d, hd, hbad⟩ := wrong_firstForce (𝓩         s) (color c) b
      (fun x _ => hw c x) hb hne
    obtain ⟨i, rfl⟩ := 𝔜.mp             hd
    exact 𝒢.mpr                 ⟨𝒥               _, i, 𝒢.mpr                 ⟨𝒥               _, hbad⟩⟩
  exact (𝒸                   hsub).trans ((hits_card_le _ k).trans_eq (by ring))

def fallback (color : V → Bool) (w : V → V → ℕ) (dflt : Bool)
    {k l : ℕ} (s : Fin k → V) (t : Fin l → V) : Bool :=
  firstColor (unresolved color w s false) (unresolved color w s true) dflt l t

def predict (color : V → Bool) (w : V → V → ℕ) (dflt : Bool) {k l : ℕ}
    (s : Fin k → V) (t : Fin l → V) (c : V) : Bool :=
  (firstForce (w c) (𝓩         s)).getD (fallback color w dflt s t)

def mistakes (color : V → Bool) (w : V → V → ℕ) (dflt : Bool) {k l : ℕ}
    (s : Fin k → V) (t : Fin l → V) : Finset V :=
  𝒞.filter           (fun c => predict color w dflt s t c ≠ color c)

private theorem mistakes_le (color : V → Bool) (w : V → V → ℕ) (dflt : Bool)
    {k l : ℕ} (s : Fin k → V) (t : Fin l → V) :
    (mistakes color w dflt s t).card ≤ (forcedWrong color w s).card +
      loss (unresolved color w s false).card (unresolved color w s true).card
        (fallback color w dflt s t) := by
  let b := fallback color w dflt s t
  have sub : mistakes color w dflt s t ⊆ forcedWrong color w s ∪ unresolved color w s (!b) := by
    intro c hc
    have hwrong := (𝒢.mp                 hc).2
    cases hf : firstForce (w c) (𝓩         s) with
    | none =>
      have hneq : b ≠ color c := by simpa only [predict, hf, Option.getD, b] using hwrong
      have hcolor : color c = !b := opposite_of_different b (color c) hneq
      refine 𝓬                      _ (𝒢.mpr                 ⟨𝒥               _, hcolor, ?_⟩)
      intro i
      exact (firstForce_none_iff (w c) (𝓩         s)).mp hf (s i) (𝔜.mpr             ⟨i, rfl⟩)
    | some bit =>
      have hneq : bit ≠ color c := by simpa only [predict, hf, Option.getD] using hwrong
      exact 𝓮                     _ (𝒢.mpr                 ⟨𝒥               _, bit, hf, hneq⟩)
  apply ((𝒸                   sub).trans (𝓑                    _ _)).trans_eq
  change _ = _ + loss _ _ b
  cases b <;> rfl

/-- The signed predictor at a fixed pair. Its primary and auxiliary samples are
independent ordered tuples. The first term counts forbidden extensions, the
second controls flexible minority and fallback misses, and the last bounds the
high-force queries missed by every primary pivot. -/
theorem landmark_error_count (color : V → Bool) (shared : V → V → ℕ)
    (hsymm : ∀ x y, shared x y = shared y x) (w : V → V → ℕ)
    (hdecomp : ∀ x y, w x y = (color y).toNat + shared x y) (hthree : ∀ x y, w x y ≤ 3)
    (dflt : Bool) (r k l : ℕ) :
    (l+1) * (∑ s : Fin k → V, ∑ t : Fin l → V, (mistakes color w dflt s t).card) ≤
      (l+1) * (𝒜            V)^l * (k * (𝒜            V)^(k-1) *
        (∑ c : V, (badPivots color w c).card)) +
      ((l+1) * 4 * r + 𝒜            V) * (𝒜            V)^l * (𝒜            V)^k +
      ((l+1) * 2 * (𝒜            V)^l) * (𝒜            V * (𝒜            V-r)^k) := by
  classical
  let n := 𝒜            V
  let F (s : Fin k → V) := (forcedWrong color w s).card
  let E (s : Fin k → V) := (missedHigh w r s).card
  have term (s : Fin k → V) :
      (l+1) * (∑ t : Fin l → V, (mistakes color w dflt s t).card) ≤
        (l+1) * n^l * F s + ((l+1)*4*r+n)*n^l + ((l+1)*2*n^l) * E s := by
    let A := unresolved color w s false
    let B := unresolved color w s true
    have hd := unresolved_disjoint color w s
    have point := 𝒦                 (s := (𝒞           : Finset (Fin l → V)))
      (fun t _ => mistakes_le color w dflt s t)
    have summ : (∑ t : Fin l → V, (mistakes color w dflt s t).card) ≤
        n^l * F s + errorSum A B dflt l := by
      simpa only [𝒳                     , 𝓀               , 𝒪               ,
        𝓔               , 𝒯               , nsmul_eq_mul, 𝓦          , F, A, B, fallback, errorSum, n] using point
    have hf := fallback_count_uniform A B hd dflt l
    have hm := unresolved_minority color shared hsymm w hdecomp r s
    change min A.card B.card ≤ 2*r + E s at hm
    change (l+1)*errorSum A B dflt l ≤ ((l+1)*2*min A.card B.card+n)*n^l at hf
    exact sample_loss_bound _ _ _ _ _ _ _ _ _ summ hf hm
  have total_const (a : ℕ) : (∑ _s : Fin k → V, a) = a*n^k := by
    change _ = a * (𝒜            V)^k
    simp only [𝓀               , 𝒪               , 𝓔               , 𝒯               , nsmul_eq_mul, 𝓦          ]
    exact 𝓹            _ _
  have sum_scaled (a : ℕ) (g : (Fin k → V) → ℕ) :
      (∑ s, a*g s) = a * ∑ s, g s := (𝒻              _ _ _).symm
  have ha : (l+1) * (∑ s : Fin k → V, ∑ t : Fin l → V, (mistakes color w dflt s t).card) ≤
      (l+1)*n^l*(∑ s : Fin k → V, F s) + ((l+1)*4*r+n)*n^l*n^k +
        (l+1)*2*n^l*(∑ s : Fin k → V, E s) := by
    calc
      _ = ∑ s : Fin k → V, (l+1) * (∑ t : Fin l → V, (mistakes color w dflt s t).card) :=
        𝒻              _ _ _
      _ ≤ ∑ s : Fin k → V, ((l+1)*n^l*F s + ((l+1)*4*r+n)*n^l + (l+1)*2*n^l*E s) :=
        𝒦                 (fun s _ => term s)
      _ = _ := by
        rw [𝒳                     , 𝒳                     , sum_scaled _ F,
          total_const (((l+1)*4*r+n)*n^l), sum_scaled _ E]
  have hf := 𝒴                   ((l+1)*n^l) (sum_forcedWrong_le color w hthree k)
  have he := 𝒴                   ((l+1)*2*n^l) (sum_missedHigh_le w r k)
  exact ha.trans (𝔀              (𝔍                    hf _) he)

end Prediction

end W390Landmark

end

section

/- The actual bad-pivot sum is bounded by the number of induced one-edge four-sets. -/

namespace W390Quartets

variable {V : Type*} [Fintype V] [DecidableEq V]

def color (G : Finset (Finset V)) (a b c : V) : Bool := decide (({a,b,c} : Finset V) ∈ G)

def weight (G : Finset (Finset V)) (a b c d : V) : ℕ :=
  (color G a b d).toNat + (color G a c d).toNat + (color G b c d).toNat

omit [Fintype V] in
theorem color_bit (G : Finset (Finset V)) (a b c : V) :
    (color G a b c).toNat = (W390FaceLaw.bit G a b c : ℕ) := by
  by_cases h : ({a,b,c} : Finset V) ∈ G <;> simp [color, W390FaceLaw.bit, h]

omit [Fintype V] in
theorem weight_le_three (G : Finset (Finset V)) (a b c d : V) : weight G a b c d ≤ 3 := by
  unfold weight
  cases color G a b d <;> cases color G a c d <;> cases color G b c d <;> decide

omit [Fintype V] in
theorem shared_symmetric (G : Finset (Finset V)) (a b c d : V) :
    (color G a c d).toNat + (color G b c d).toNat =
      (color G a d c).toNat + (color G b d c).toNat := by
  simp only [color_bit]
  rw [W390FaceLaw.bit_swap G a c d, W390FaceLaw.bit_swap G b c d]

theorem bad_pivot_witness (G : Finset (Finset V)) (hG : G ⊆ 𝒞.powersetCard           3)
    {a b c d : V} (h : d ∈ W390Landmark.badPivots (color G a b) (weight G a b) c) :
    ∃ S ∈ W390Clone.violations G, S ⊆ 𝒞.image           (![a,b,c,d] : Fin 4 → V) := by
  classical
  let f : Fin 4 → V := ![a,b,c,d]
  by_contra noBad
  have clean : W390Clone.CleanOn G (𝒞.image           f) := by
    intro S hsub hs
    have hnot : S ∉ W390Clone.violations G := fun hv => noBad ⟨S,hv,hsub⟩
    exact ⟨fun h1 => hnot ((W390Clone.mem_violations G S).mpr ⟨hs, Or.inl h1⟩),
      fun h4 => hnot ((W390Clone.mem_violations G S).mpr ⟨hs, Or.inr h4⟩)⟩
  have hlaw := W390FaceLaw.law_of_clean_samples G hG (𝒞.image           f) clean f
    (fun i => 𝒹                       f (𝒥               i)) 0 1 2 3
  change W390SplitLink.Legal ((W390FaceLaw.bit G a b c : ℕ) + W390FaceLaw.bit G a b d +
    W390FaceLaw.bit G a c d + W390FaceLaw.bit G b c d) at hlaw
  obtain ⟨h1,h4⟩ := hlaw
  have contra := (𝒢.mp                 h).2
  change weight G a b c d + (color G a b c).toNat = 1 ∨
    weight G a b c d + (color G a b c).toNat = 4 at contra
  simp only [weight, color_bit] at contra
  omega

/-- Summing the actual forbidden extensions over a,b,c costs a fixed factor. Each
ordered offending tuple covers a genuine four-set, even in the repeated-slot model. -/
theorem sum_bad_pivots_le {n : ℕ} (G : Finset (Finset (Fin n)))
    (hG : G ⊆ 𝒞.powersetCard           3) (hfree : ¬ G.ContainsCompleteHypergraph 3 4) :
    (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      (W390Landmark.badPivots (color G a b) (weight G a b) c).card) ≤
    256 * (W390.singleFour G).card := by
  classical
  let Q := (𝒞           : Finset (Fin n)).sigma (fun a =>
    (𝒞           : Finset (Fin n)).sigma (fun b =>
      (𝒞           : Finset (Fin n)).sigma (fun c =>
        W390Landmark.badPivots (color G a b) (weight G a b) c)))
  let pack : ((a : Fin n) × (_b : Fin n) × (_c : Fin n) × Fin n) → (Fin 4 → Fin n) :=
    fun t => ![t.1,t.2.1,t.2.2.1,t.2.2.2]
  have inj : 𝒲                  pack := by
    rintro ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩ h
    have h0 : a = a' := congrFun h 0
    have h1 : b = b' := congrFun h 1
    have h2 : c = c' := congrFun h 2
    have h3 : d = d' := congrFun h 3
    subst a'; subst b'; subst c'; subst d'; rfl
  have maps : Q.image pack ⊆ (W390Clone.violations G).biUnion (W390Packing.coveringMaps (Fin 4)) := by
    intro f hf
    obtain ⟨⟨a,b,c,d⟩, hq, rfl⟩ := 𝒩.mp                hf
    obtain ⟨S, hs, hsub⟩ := bad_pivot_witness G hG
      (a := a) (b := b) (c := c) (d := d)
      (by simpa [Q] using hq)
    refine 𝓉.mpr                  ⟨S, hs, 𝒢.mpr                 ⟨?_, hsub⟩⟩
    let : DecidableEq (Fin 4) := fun a b => Classical.propDecidable (a = b)
    exact 𝒥               _
  have bound := (𝒸                   maps).trans
    (W390Packing.four_set_union_bound (U := Fin 4) (W390Clone.violations G)
      (fun S hs => ((W390Clone.mem_violations G S).mp hs).1))
  rw [𝓃                              _ inj, W390Packing.violations_eq_singleFour G hG hfree] at bound
  simpa [Q, 𝕒                , 𝓹           ] using bound

end W390Quartets

end

section

/- Center-based approximations to link graphs and finite labels for the landmark predictor. -/
namespace W390AnchorBlocks

variable {V : Type*}

def disagreement (x y : Bool) : ℕ := if x = y then 0 else 1

def pairError [Fintype V] (A B : V → V → Bool) : ℕ :=
  ∑ a : V, ∑ b : V, disagreement (A a b) (B a b)

abbrev RowLabel (m : ℕ) := Option (Fin m) × (Fin m → Bool)

def readRow {m : ℕ} (a b : RowLabel m) : Bool :=
  match a.1 with
  | none => false
  | some i => b.2 i

private theorem rowError_card [Fintype V] [DecidableEq V] (a b : V → Bool) :
    (∑ v : V, disagreement (a v) (b v)) =
      (𝒞.filter           (fun v : V => a v ≠ b v)).card := by
  have term (v : V) : disagreement (a v) (b v) =
      if a v ≠ b v then 1 else 0 := by by_cases h : a v = b v <;> simp [disagreement, h]
  simp_rw [term]
  rw [← 𝒷                ]
  simp

/-- A cover by m row centers gives a binary vertex block function. At most L
uncovered rows pay their full size, and every covered row pays at most d. -/
theorem block_of_centers {n m d L : ℕ} (rows : Fin n → Finset (Fin n))
    (C : Finset (Fin n)) (hC : C.card ≤ m)
    (hbad : (W390Packing.uncovered rows d C).card ≤ L) :
    ∃ lab : Fin n → RowLabel m,
      pairError (fun a b => decide (b ∈ rows a)) (fun a b => readRow (lab a) (lab b)) ≤ n*(d+L) := by
  classical
  let code : C ≃ Fin C.card := 𝓪                        (by simp)
  let idx (c : C) : Fin m := ⟨(code c).val, lt_of_lt_of_le (code c).isLt hC⟩
  have idx_inj : 𝒲                  idx := by
    intro c c' h
    have hval : (idx c).val = (idx c').val := congrArg (fun i : Fin m => i.val) h
    exact code.injective (Fin.ext hval)
  let profile (b : Fin n) (i : Fin m) := decide (∃ c : C, idx c = i ∧ b ∈ rows c)
  have profile_idx (b : Fin n) (c : C) : profile b (idx c) = decide (b ∈ rows c) := by
    have iff' : (∃ z : C, idx z = idx c ∧ b ∈ rows z) ↔ b ∈ rows c := by
      constructor
      · rintro ⟨z, h, hb⟩
        exact idx_inj h ▸ hb
      · exact fun hb => ⟨c, rfl, hb⟩
    simp only [profile, iff']
  let Near (a : Fin n) := ∃ c : C, W390Packing.hamming (rows a) (rows c) < d
  let pick (a : Fin n) := if h : Near a then some (idx (Classical.choose h)) else none
  let lab (a : Fin n) : RowLabel m := (pick a, profile a)
  let U := W390Packing.uncovered rows d C
  have hrow (a : Fin n) :
      (∑ b : Fin n, disagreement (decide (b ∈ rows a)) (readRow (lab a) (lab b))) ≤
        d + if a ∈ U then n else 0 := by
    rw [rowError_card]
    by_cases h : Near a
    · let p : C := Classical.choose h
      have near : W390Packing.hamming (rows a) (rows p) < d := Classical.choose_spec h
      have hb (b : Fin n) : readRow (lab a) (lab b) = decide (b ∈ rows p) := by
        simpa only [lab, readRow, pick, dif_pos h, p] using profile_idx b p
      have same : (𝒞.filter           (fun b : Fin n =>
          decide (b ∈ rows a) ≠ readRow (lab a) (lab b))) =
          𝒞           \ W390Packing.agreements (rows a) (rows p) := by
        ext b
        simp [hb, W390Packing.agreements]
      rw [same]
      change W390Packing.hamming (rows a) (rows p) ≤ _
      omega
    · have hU : a ∈ U := by
        apply 𝒢.mpr                
        refine ⟨𝒥               _, ?_⟩
        intro c hc
        exact Nat.le_of_not_gt (fun hx => h ⟨⟨c, hc⟩, hx⟩)
      rw [if_pos hU]
      have cnt := 𝓍                   (𝒞.filter           (fun b : Fin n =>
        decide (b ∈ rows a) ≠ readRow (lab a) (lab b)))
      rw [𝒯               ] at cnt
      omega
  refine ⟨lab, ?_⟩
  unfold pairError
  calc
    _ ≤ ∑ a : Fin n, (d + if a ∈ U then n else 0) :=
      𝒦                 (fun a _ => hrow a)
    _ = n*d + U.card*n := by
      rw [𝒳                     , ← 𝒷                ]
      simp
    _ ≤ _ := by
      have h := 𝒶                    n (show U.card ≤ L from hbad)
      nlinarith only [h]

private theorem primary_congr {X Y : Type*} (f : X → ℕ) (g : Y → ℕ) (k : ℕ) :
    ∀ (s : Fin k → X) (t : Fin k → Y), (∀ i, f (s i) = g (t i)) →
      W390Landmark.firstForce f (𝓩         s) = W390Landmark.firstForce g (𝓩         t) := by
  induction k with
  | zero => intro s t _; simp [W390Landmark.firstForce]
  | succ k ih =>
    intro s t he
    have tail := ih (fun i => s i.succ) (fun i => t i.succ) (fun i => he i.succ)
    simp only [𝕛             , W390Landmark.firstForce, he 0, tail]

private theorem secondary_congr {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (A B : Finset X) (C D : Finset Y) (dflt : Bool) (l : ℕ) :
    ∀ (s : Fin l → X) (t : Fin l → Y),
      (∀ i, s i ∈ A ↔ t i ∈ C) → (∀ i, s i ∈ B ↔ t i ∈ D) →
      W390Landmark.firstColor A B dflt l s = W390Landmark.firstColor C D dflt l t := by
  induction l with
  | zero => intro s t _ _; rfl
  | succ l ih =>
    intro s t ha hb
    have tail := ih (Fin.tail s) (Fin.tail t) (fun i => ha i.succ) (fun i => hb i.succ)
    simp only [W390Landmark.firstColor, ha 0, hb 0, tail]

/-- All arguments are bounded tables: the primary counts, the auxiliary edge
labels, and the tests deciding which auxiliary samples remain unresolved. -/
def table {k l : ℕ} (dflt : Bool) (primary : Fin k → ℕ) (labels : Fin l → Bool)
    (tests : Fin l → Fin k → ℕ) : Bool :=
  (W390Landmark.firstForce primary (𝓩         id)).getD
    (W390Landmark.firstColor
      (𝒞.filter           (fun j => labels j = false ∧ ∀ i, tests j i = 2))
      (𝒞.filter           (fun j => labels j = true ∧ ∀ i, tests j i = 2)) dflt l id)

theorem predict_eq_table [Fintype V] [DecidableEq V] (color : V → Bool) (w : V → V → ℕ)
    (dflt : Bool) {k l : ℕ} (s : Fin k → V) (t : Fin l → V) (c : V) :
    W390Landmark.predict color w dflt s t c =
      table dflt (fun i => w c (s i)) (fun j => color (t j)) (fun j i => w (t j) (s i)) := by
  have hp := primary_congr (w c) (fun i => w c (s i)) k s id (fun _ => rfl)
  unfold W390Landmark.predict W390Landmark.fallback table
  rw [hp]
  congr 1
  apply secondary_congr
  · intro j
    simp [W390Landmark.unresolved]
  · intro j
    simp [W390Landmark.unresolved]

abbrev AnchorLabel (k l m : ℕ) :=
  (Fin k → RowLabel m) × (Fin l → RowLabel m) × (Fin l → Fin k → Bool)

def vertexRule {k l m : ℕ} (dflt : Bool) (a b c : AnchorLabel k l m) : Bool :=
  table dflt
    (fun i => (readRow (a.1 i) (b.1 i)).toNat + (readRow (a.1 i) (c.1 i)).toNat +
      (readRow (b.1 i) (c.1 i)).toNat)
    (fun j => readRow (a.2.1 j) (b.2.1 j))
    (fun j i => (readRow (a.1 i) (b.1 i)).toNat + (a.2.2 j i).toNat + (b.2.2 j i).toNat)

def graphPredict {k l : ℕ} (dflt : Bool) (P : Fin k → V → V → Bool)
    (Q : Fin l → V → V → Bool) (u : Fin l → Fin k → V → Bool) (a b c : V) : Bool :=
  table dflt (fun i => (P i a b).toNat + (P i a c).toNat + (P i b c).toNat)
    (fun j => Q j a b)
    (fun j i => (P i a b).toNat + (u j i a).toNat + (u j i b).toNat)

/-- Sampling a triple edge relation reads only the primary and auxiliary pivot
link graphs and the unary colors at pairs of pivots. -/
theorem predict_edges [Fintype V] [DecidableEq V] (e : V → V → V → Bool) (dflt : Bool)
    {k l : ℕ} (s : Fin k → V) (t : Fin l → V) (a b c : V) :
    W390Landmark.predict (e a b)
      (fun x y => (e a b y).toNat + (e a x y).toNat + (e b x y).toNat) dflt s t c =
    graphPredict dflt (fun i x y => e x y (s i)) (fun j x y => e x y (t j))
      (fun j i x => e x (t j) (s i)) a b c :=
  predict_eq_table _ _ _ _ _ _

private theorem agree_if_zero {ι : Type*} [Fintype ι] (f g : ι → Bool)
    (h : ∑ i, disagreement (f i) (g i) = 0) : f = g := by
  funext i
  have hle := 𝔲                    (f := fun j => disagreement (f j) (g j))
    (fun _ _ => 𝓼           _) (𝒥               i)
  rw [h] at hle
  by_contra hne
  simp [disagreement, hne] at hle

def tripleError [Fintype V] (F G : V → V → V → Bool) : ℕ :=
  ∑ a : V, ∑ b : V, ∑ c : V, disagreement (F a b c) (G a b c)

theorem triple_triangle [Fintype V] (F G H : V → V → V → Bool) :
    tripleError F H ≤ tripleError F G + tripleError G H := by
  unfold tripleError
  simp_rw [← 𝒳                     ]
  exact 𝒦                 fun a _ => 𝒦                 fun b _ =>
    𝒦                 fun c _ => by
      cases F a b c <;> cases G a b c <;> cases H a b c <;> decide

private theorem sum_ab [Fintype V] (f : V → V → ℕ) :
    (∑ a : V, ∑ b : V, ∑ _c : V, f a b) = 𝒜            V * (∑ a, ∑ b, f a b) := by
  simp only [𝓀               , 𝒪               , nsmul_eq_mul, 𝓦          , ← 𝒻             ]

private theorem sum_ac [Fintype V] (f : V → V → ℕ) :
    (∑ a : V, ∑ _b : V, ∑ c : V, f a c) = 𝒜            V * (∑ a, ∑ b, f a b) := by
  simp only [𝓀               , 𝒪               , nsmul_eq_mul, 𝓦          , ← 𝒻             ]

private theorem sum_bc [Fintype V] (f : V → V → ℕ) :
    (∑ _a : V, ∑ b : V, ∑ c : V, f b c) = 𝒜            V * (∑ a, ∑ b, f a b) := by simp

private theorem sum_anchor [Fintype V] {I : Type*} [Fintype I] (f : I → V → V → ℕ) :
    (∑ a : V, ∑ b : V, ∑ i : I, f i a b) = ∑ i : I, ∑ a : V, ∑ b : V, f i a b := by
  calc
    _ = ∑ a : V, ∑ i : I, ∑ b : V, f i a b :=
      𝒰                rfl (fun _ _ => 𝒽              )
    _ = _ := 𝒽              

/-- Replacing the primary link graphs uses three pair lookups per pivot. A
fallback link uses one; the two-pivot unary labels are kept exactly. -/
theorem graphPredict_coupling [Fintype V] {k l : ℕ} (dflt : Bool)
    (P P' : Fin k → V → V → Bool) (Q Q' : Fin l → V → V → Bool)
    (u : Fin l → Fin k → V → Bool) :
    tripleError (graphPredict dflt P Q u) (graphPredict dflt P' Q' u) ≤
      𝒜            V * (3 * (∑ i, pairError (P i) (P' i)) + ∑ j, pairError (Q j) (Q' j)) := by
  let X (a b : V) := ∑ i, disagreement (P i a b) (P' i a b)
  let Y (a b : V) := ∑ j, disagreement (Q j a b) (Q' j a b)
  have single (a b c : V) :
      disagreement (graphPredict dflt P Q u a b c) (graphPredict dflt P' Q' u a b c) ≤
        X a b + X a c + X b c + Y a b := by
    by_cases h : graphPredict dflt P Q u a b c = graphPredict dflt P' Q' u a b c
    · simp [disagreement, h]
    · rw [disagreement, if_neg h]
      by_contra! hsmall
      have hab := agree_if_zero (fun i => P i a b) (fun i => P' i a b)
        (show X a b = 0 by omega)
      have hac := agree_if_zero (fun i => P i a c) (fun i => P' i a c)
        (show X a c = 0 by omega)
      have hbc := agree_if_zero (fun i => P i b c) (fun i => P' i b c)
        (show X b c = 0 by omega)
      have hq := agree_if_zero (fun j => Q j a b) (fun j => Q' j a b)
        (show Y a b = 0 by omega)
      apply h
      simp only [graphPredict, congrFun hab, congrFun hac, congrFun hbc, congrFun hq]
  calc
    _ ≤ ∑ a : V, ∑ b : V, ∑ c : V, (X a b + X a c + X b c + Y a b) :=
      𝒦                 (fun a _ => 𝒦                 (fun b _ =>
        𝒦                 (fun c _ => single a b c)))
    _ = _ := by
      simp_rw [𝒳                     ]
      rw [sum_ab, sum_ac, sum_bc, sum_ab]
      rw [show (∑ a, ∑ b, X a b) = ∑ i, pairError (P i) (P' i) from
            sum_anchor (fun i a b => disagreement (P i a b) (P' i a b)),
          show (∑ a, ∑ b, Y a b) = ∑ i, pairError (Q i) (Q' i) from
            sum_anchor (fun i a b => disagreement (Q i a b) (Q' i a b))]
      ring

/-- Good primary and secondary pivot covers yield a bounded vertex-label model
for the actual graph predictor. The label type depends only on k, l and m. -/
theorem bounded_vertex_predictor {n k l m d L : ℕ} (dflt : Bool)
    (P : Fin k → Fin n → Finset (Fin n)) (Q : Fin l → Fin n → Finset (Fin n))
    (u : Fin l → Fin k → Fin n → Bool)
    (hP : ∀ i, ∃ C : Finset (Fin n), C.card ≤ m ∧ (W390Packing.uncovered (P i) d C).card ≤ L)
    (hQ : ∀ j, ∃ C : Finset (Fin n), C.card ≤ m ∧ (W390Packing.uncovered (Q j) d C).card ≤ L) :
    ∃ lab : Fin n → AnchorLabel k l m,
      tripleError (graphPredict dflt (fun i a b => decide (b ∈ P i a))
        (fun j a b => decide (b ∈ Q j a)) u)
        (fun a b c => vertexRule dflt (lab a) (lab b) (lab c)) ≤
          n^2 * (3*k+l) * (d+L) := by
  classical
  have hp (i : Fin k) : ∃ lab : Fin n → RowLabel m,
      pairError (fun a b => decide (b ∈ P i a)) (fun a b => readRow (lab a) (lab b)) ≤ n*(d+L) := by
    obtain ⟨C, hc, hbad⟩ := hP i
    exact block_of_centers (P i) C hc hbad
  have hq (j : Fin l) : ∃ lab : Fin n → RowLabel m,
      pairError (fun a b => decide (b ∈ Q j a)) (fun a b => readRow (lab a) (lab b)) ≤ n*(d+L) := by
    obtain ⟨C, hc, hbad⟩ := hQ j
    exact block_of_centers (Q j) C hc hbad
  choose pl hp using hp
  choose ql hq using hq
  let lab (a : Fin n) : AnchorLabel k l m :=
    (fun i => pl i a, fun j => ql j a, fun j i => u j i a)
  refine ⟨lab, ?_⟩
  have core := graphPredict_coupling dflt (fun i a b => decide (b ∈ P i a))
    (fun i a b => readRow (pl i a) (pl i b)) (fun j a b => decide (b ∈ Q j a))
    (fun j a b => readRow (ql j a) (ql j b)) u
  have hsp := 𝒦                 (s := (𝒞           : Finset (Fin k))) (fun i _ => hp i)
  have hsq := 𝒦                 (s := (𝒞           : Finset (Fin l))) (fun j _ => hq j)
  simp only [𝓀               , 𝒪               , 𝒯               , nsmul_eq_mul, 𝓦          ] at hsp hsq
  rw [𝒯               ] at core
  apply core.trans
  have h := 𝒴                   n (𝔀              (𝒴                   3 hsp) hsq)
  exact h.trans_eq (by ring)

def pivotSum (e : V → V → V → Bool) (a b c d : V) : ℕ :=
  (e a b d).toNat + (e a c d).toNat + (e b c d).toNat

def sampledRule {k l : ℕ} (e : V → V → V → Bool) (dflt : Bool)
    (s : Fin k → V) (t : Fin l → V) : V → V → V → Bool :=
  graphPredict dflt (fun i x y => e x y (s i)) (fun j x y => e x y (t j))
    (fun j i x => e x (t j) (s i))

def badOrdered [Fintype V] [DecidableEq V] (e : V → V → V → Bool) : ℕ :=
  ∑ a : V, ∑ b : V, ∑ c : V, (W390Landmark.badPivots (e a b) (pivotSum e a b) c).card

private theorem move_last {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℕ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
  calc
    _ = ∑ a, ∑ c, ∑ b, f a b c := 𝒰                rfl (fun _ _ => 𝒽              )
    _ = _ := 𝒽              

private theorem swap_pairs {S T A B : Type*} [Fintype S] [Fintype T] [Fintype A] [Fintype B]
    (f : S → T → A → B → ℕ) :
    (∑ s, ∑ t, ∑ a, ∑ b, f s t a b) = ∑ a, ∑ b, ∑ s, ∑ t, f s t a b := by
  calc
    _ = ∑ a, ∑ s, ∑ t, ∑ b, f s t a b := move_last (fun s t a => ∑ b, f s t a b)
    _ = _ := 𝒰                rfl (fun a _ => move_last (fun s t b => f s t a b))

/-- Total error over all primary and auxiliary tuples. Dividing by the number of
draws and ordered queries gives the three terms from the pairwise estimate. -/
theorem expected_graphPredict_error [Fintype V] [DecidableEq V]
    (e : V → V → V → Bool) (he : ∀ a x y, e a x y = e a y x)
    (dflt : Bool) (r k l : ℕ) :
    (l+1) * (∑ s : Fin k → V, ∑ t : Fin l → V, tripleError e (sampledRule e dflt s t)) ≤
      (l+1) * (𝒜            V)^l * (k * (𝒜            V)^(k-1) * badOrdered e) +
      (𝒜            V)^2 * (((l+1)*4*r+𝒜            V) * (𝒜            V)^l * (𝒜            V)^k +
        ((l+1)*2*(𝒜            V)^l) * (𝒜            V*(𝒜            V-r)^k)) := by
  classical
  let M (s : Fin k → V) (t : Fin l → V) (a b : V) :=
    (W390Landmark.mistakes (e a b) (pivotSum e a b) dflt s t).card
  have row (s : Fin k → V) (t : Fin l → V) (a b : V) :
      (∑ c, disagreement (e a b c) (sampledRule e dflt s t a b c)) = M s t a b := by
    rw [rowError_card]
    apply congrArg 𝓺          
    ext c
    simp only [W390Landmark.mistakes, 𝒢                , 𝒥              , true_and]
    change e a b c ≠ graphPredict _ _ _ _ a b c ↔ _ ≠ e a b c
    rw [← predict_edges e dflt s t a b c]
    exact ne_comm
  have total : (∑ s : Fin k → V, ∑ t : Fin l → V, tripleError e (sampledRule e dflt s t)) =
      ∑ a : V, ∑ b : V, ∑ s : Fin k → V, ∑ t : Fin l → V, M s t a b := by
    simp only [tripleError, row]
    exact swap_pairs M
  let n := 𝒜            V
  let D (a b : V) := ∑ c : V, (W390Landmark.badPivots (e a b) (pivotSum e a b) c).card
  let offset := ((l+1)*4*r+n)*n^l*n^k + ((l+1)*2*n^l)*(n*(n-r)^k)
  have per (a b : V) :
      (l+1)*(∑ s : Fin k → V, ∑ t : Fin l → V, M s t a b) ≤
        ((l+1)*n^l*(k*n^(k-1))) * D a b + offset := by
    have h := W390Landmark.landmark_error_count (e a b)
      (fun x y => (e a x y).toNat + (e b x y).toNat)
      (fun x y => by rw [he a x y, he b x y]) (pivotSum e a b)
      (fun _ _ => by simp only [pivotSum, 𝔟            ])
      (fun x y => by unfold pivotSum; cases e a b y <;> cases e a x y <;> cases e b x y <;> decide)
      dflt r k l
    simpa only [M, D, offset, n, 𝔞            , 𝔟            ] using h
  rw [total, 𝒻             ]
  have hagg := 𝒦                 (s := (𝒞           : Finset V)) (fun a _ =>
    𝒦                 (s := (𝒞           : Finset V)) (fun b _ => per a b))
  simp only [← 𝒻             ] at hagg
  simp only [← 𝒻             ]
  apply hagg.trans_eq
  simp only [𝒳                     , ← 𝒻             , 𝓀               , 𝒪               ,
    nsmul_eq_mul, 𝓦          , pow_two, badOrdered, D, n, offset]
  ring

end W390AnchorBlocks

end

section

namespace W390Approximation

/-- A label bound and violation threshold uniform in the size of the input. -/
def BoundedApproximation : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ n, N ≤ n → ∀ G : Finset (Finset (Fin n)),
      G ⊆ 𝒞.powersetCard           3 → ¬ G.ContainsCompleteHypergraph 3 4 →
      ((W390.singleFour G).card : ℝ) ≤ δ * (n.choose 4 : ℝ) →
      ∃ c : Fin n → Fin K, ∃ table : Fin K → Fin K → Fin K → Bool,
        (W390AnchorBlocks.tripleError (W390Quartets.color G)
          (fun a b d => table (c a) (c b) (c d)) : ℝ) ≤ ε * (n : ℝ)^3

/-- Encoding a finite set of labels by integers preserves all predictions. -/
theorem reindex {V I : Type*} [Fintype V] [Fintype I]
    (c : V → I) (T : I → I → I → Bool) (signal : V → V → V → Bool) :
    ∃ f : V → Fin (𝒜            I), ∃ U : Fin (𝒜            I) →
      Fin (𝒜            I) → Fin (𝒜            I) → Bool,
      W390AnchorBlocks.tripleError signal (fun a b d => U (f a) (f b) (f d)) =
        W390AnchorBlocks.tripleError signal (fun a b d => T (c a) (c b) (c d)) := by
  classical
  let e := 𝔫                I
  refine ⟨fun x => e (c x), fun i j k => T (e.symm i) (e.symm j) (e.symm k), ?_⟩
  simp

end W390Approximation

end

section

namespace W390Packing

/-- Cancel the powers of the host size contributed by unconstrained slots. -/
theorem normalize_pivot_count {p b L n m q : ℕ} (hn : 0 < n) (hs : 4 ≤ m + q + 1)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hL : ρ * (n : ℝ) ≤ (L : ℝ))
    (hB : (b : ℝ) ≤ δ * (n : ℝ) ^ 4)
    (hcount : p * (L ^ m * n ^ q) ≤ 2 * (b * (m + q + 1) ^ 4 * n ^ (m + q + 1 - 4))) :
    (p : ℝ) * ρ ^ m ≤ 2 * δ * ((m + q + 1 : ℕ) : ℝ) ^ 4 * (n : ℝ) := by
  let N : ℝ := n
  let C : ℝ := (m + q + 1 : ℕ)
  have hN : 0 < N := by
    change (0 : ℝ) < (n : ℝ)
    exact_mod_cast hn
  have hreal : (p : ℝ) * ((L : ℝ) ^ m * N ^ q) ≤
      2 * ((b : ℝ) * C ^ 4 * N ^ (m + q + 1 - 4)) := by
    dsimp only [N, C]
    exact_mod_cast hcount
  have he : N ^ 4 * N ^ (m + q + 1 - 4) = N ^ (m + q + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hscaled : ((p : ℝ) * ρ ^ m) * N ^ (m + q) ≤
      (2 * δ * C ^ 4 * N) * N ^ (m + q) := by
    calc
      _ = (p : ℝ) * ((ρ * N) ^ m * N ^ q) := by rw [mul_pow, pow_add]; ring
      _ ≤ (p : ℝ) * ((L : ℝ) ^ m * N ^ q) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hρ.le hN.le) hL _)
            (pow_nonneg hN.le _)) (𝓿               _)
      _ ≤ 2 * ((b : ℝ) * C ^ 4 * N ^ (m + q + 1 - 4)) := hreal
      _ ≤ 2 * ((δ * N ^ 4) * C ^ 4 * N ^ (m + q + 1 - 4)) := by gcongr
      _ = (2 * δ * C ^ 4) * (N ^ 4 * N ^ (m + q + 1 - 4)) := by ring
      _ = _ := by rw [he, pow_succ N (m + q)]; ring
  by_contra! hlt
  exact (not_lt_of_ge hscaled) (mul_lt_mul_of_pos_right hlt (pow_pos hN _))

/-- Bad pivots have no cover with fewer than m centers and fewer than L exceptions. -/
noncomputable def badLinkPivots {n : ℕ} (G : Finset (Finset (Fin n))) (d m L : ℕ) :
    Finset (Fin n) := by
  classical
  exact 𝒞.filter           (fun p =>
    ∀ C : Finset (Fin n), C.card < m → L ≤ (uncovered (pivotRows G p) d C).card)

/-- Outside at most τ n bad pivots, fewer than m centers cover all but fewer than
⌈ρn⌉ rows at Hamming distance strictly below ⌈ρn⌉. -/
theorem approximate_link_covers {ρ τ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hτ : 0 < τ) :
    ∃ m : ℕ, 0 < m ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 0 < n →
      ∀ G : Finset (Finset (Fin n)), G ⊆ 𝒞.powersetCard           3 →
      ¬ G.ContainsCompleteHypergraph 3 4 →
      ((W390.singleFour G).card : ℝ) ≤ δ * (n.choose 4 : ℝ) →
      ∃ P : Finset (Fin n), (P.card : ℝ) ≤ τ * (n : ℝ) ∧
        ∀ p ∉ P, ∃ C : Finset (Fin n), C.card < m ∧
          (uncovered (pivotRows G p) ⌈ρ * (n : ℝ)⌉₊ C).card < ⌈ρ * (n : ℝ)⌉₊ := by
  classical
  obtain ⟨m, q, hm, hq, hsauer, hprob⟩ := uniform_half_parameters 252 hρ hρ1
  let H : ℝ := (m + q + 1 : ℕ)
  have hH : 0 < H := by dsimp [H]; positivity
  let δ := τ * ρ ^ m / (2 * H ^ 4)
  have hδ : 0 < δ := div_pos (mul_pos hτ (pow_pos hρ _)) (by positivity)
  refine ⟨m, hm, δ, hδ, ?_⟩
  intro n hn G hG hfree hfew
  let d := ⌈ρ * (n : ℝ)⌉₊
  have hd : ρ * (n : ℝ) ≤ (d : ℝ) := 𝔦           _
  have hdn : d ≤ n := 𝔊.mpr           (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hρ1 (𝓿               n : (0 : ℝ) ≤ n))
  let P := badLinkPivots G d m d
  have hnat := total_pivot_bound G hG P d m q d
    (fun _ hp => (𝒢.mp                 hp).2) hsauer (hprob n d hn hdn hd).le
  rw [violations_eq_singleFour G hG hfree] at hnat
  have hchoose : (n.choose 4 : ℝ) ≤ (n : ℝ) ^ 4 := by exact_mod_cast 𝓫                 n 4
  have hcount := normalize_pivot_count hn (show 4 ≤ m + q + 1 by omega) hρ hd
    (hfew.trans (mul_le_mul_of_nonneg_left hchoose hδ.le)) hnat
  have hδprod : 2 * δ * H ^ 4 = τ * ρ ^ m := by
    calc
      _ = δ * (2 * H ^ 4) := by ring
      _ = _ := div_mul_cancel₀ _ (by positivity)
  refine ⟨P, ?_, ?_⟩
  · have hscaled : (P.card : ℝ) * ρ ^ m ≤ (τ * (n : ℝ)) * ρ ^ m := by
      calc
        _ ≤ 2 * δ * H ^ 4 * (n : ℝ) := hcount
        _ = _ := by rw [hδprod]; ring
    by_contra! h
    exact (not_lt_of_ge hscaled) (mul_lt_mul_of_pos_right h (pow_pos hρ _))
  · intro p hp
    by_contra! h
    apply hp
    exact 𝒢.mpr                 ⟨𝒥               _, h⟩

end W390Packing

end

section

namespace W390Packing

open Filter Topology

/-- Simultaneous landmark and link-cover parameters, chosen independently of the
host size and of the particular three-graph. The two displayed errors are respectively
the landmark expectation per ordered triple and the coupling error per ordered pair. -/
theorem landmark_parameters (ε : ℝ) (hε : 0 < ε) :
    ∃ k l m N : ℕ, 0 < k ∧ 0 < m ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, N ≤ n →
      0 < n ∧ ∃ r d : ℕ, r ≤ n ∧ d ≤ n ∧
        256 * (k : ℝ) * δ + 4 * (r : ℝ) / (n : ℝ) + 1 / ((l : ℝ) + 1) +
            2 * (1 - (r : ℝ) / (n : ℝ)) ^ k < ε / 4 ∧
        (3 * (k : ℝ) + (l : ℝ)) * (2 * (d : ℝ)) ≤ (ε / 2) * (n : ℝ) ∧
        ∀ G : Finset (Finset (Fin n)), G ⊆ 𝒞.powersetCard           3 →
          ¬ G.ContainsCompleteHypergraph 3 4 →
          ((W390.singleFour G).card : ℝ) ≤ δ * (n.choose 4 : ℝ) →
          ∃ P : Finset (Fin n),
            (P.card : ℝ) ≤ (1 / (8 * ((k : ℝ) + (l : ℝ) + 1))) * (n : ℝ) ∧
            ∀ p ∉ P, ∃ C : Finset (Fin n), C.card < m ∧
              (uncovered (pivotRows G p) d C).card < d := by
  let γ := min (1 / 2 : ℝ) (ε / 256)
  have hγ : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγ1 : γ ≤ 1 / 2 := min_le_left _ _
  have hγε : γ ≤ ε / 256 := min_le_right _ _
  have hrng : |1 - γ| < 1 := by rw [abs_of_nonneg (by linarith : 0 ≤ 1 - γ)]; linarith
  have hlim : Tendsto (fun k : ℕ => (1 - γ) ^ k) atTop (𝓝 0) := by
    simpa only [pow_zero, one_mul] using
      tendsto_pow_const_mul_const_pow_of_abs_lt_one 0 hrng
  have hev : ∀ᶠ k : ℕ in atTop, (1 - γ) ^ k < ε / 64 :=
    hlim (Iio_mem_nhds (by positivity : 0 < ε / 64))
  obtain ⟨k, hdec, hk⟩ := (hev.and (eventually_gt_atTop (0 : ℕ))).exists
  obtain ⟨l, hl⟩ := exists_nat_gt (32 / ε)
  have hrec : 1 / ((l : ℝ) + 1) < ε / 32 := by
    have hh := (div_lt_iff₀ hε).mp hl
    apply (div_lt_iff₀ (by positivity : 0 < (l : ℝ) + 1)).mpr
    linarith
  let A : ℝ := 3 * (k : ℝ) + (l : ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let ρ := min (1 / 2 : ℝ) (ε / (32 * (A + 1)))
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ1 : ρ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hρscale : ρ * (32 * (A + 1)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let τ : ℝ := 1 / (8 * ((k : ℝ) + (l : ℝ) + 1))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨m, hm, δ₀, hδ₀, hcover⟩ := approximate_link_covers hρ hρ1 hτ
  let δ := min δ₀ (ε / (8192 * ((k : ℝ) + 1)))
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  have hsmall : δ * (8192 * ((k : ℝ) + 1)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hbad : 256 * (k : ℝ) * δ ≤ ε / 32 := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / γ) (1 / ρ))
  refine ⟨k, l, m, N, hk, hm, δ, hδ, ?_⟩
  intro n hn
  have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hng : 1 / γ < (n : ℝ) := ((le_max_left _ _).trans_lt hN).trans_le hcast
  have hnr : 1 / ρ < (n : ℝ) := ((le_max_right _ _).trans_lt hN).trans_le hcast
  have hpos : (0 : ℝ) < (n : ℝ) := (div_pos one_pos hγ).trans hng
  have hnpos : 0 < n := by exact_mod_cast hpos
  let r := ⌈γ * (n : ℝ)⌉₊
  let d := ⌈ρ * (n : ℝ)⌉₊
  have hrle : r ≤ n := 𝔊.mpr           (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show γ ≤ 1 by linarith) hpos.le)
  have hdle : d ≤ n := 𝔊.mpr           (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hρ1 hpos.le)
  have hru : (r : ℝ) ≤ 2 * γ * (n : ℝ) := by
    have hlt := 𝔏                   (mul_nonneg hγ.le hpos.le)
    have h1 := (div_lt_iff₀ hγ).mp hng
    change (⌈γ * (n : ℝ)⌉₊ : ℝ) ≤ _
    linarith
  have hdu : (d : ℝ) ≤ 2 * ρ * (n : ℝ) := by
    have hlt := 𝔏                   (mul_nonneg hρ.le hpos.le)
    have h1 := (div_lt_iff₀ hρ).mp hnr
    change (⌈ρ * (n : ℝ)⌉₊ : ℝ) ≤ _
    linarith
  have hlo : γ ≤ (r : ℝ) / (n : ℝ) := (le_div_iff₀ hpos).mpr (𝔦           _)
  have hhi : (r : ℝ) / (n : ℝ) ≤ 2 * γ := (div_le_iff₀ hpos).mpr hru
  have hratio : (r : ℝ) / (n : ℝ) ≤ 1 := (div_le_iff₀ hpos).mpr (by
    simpa only [one_mul] using (show (r : ℝ) ≤ (n : ℝ) by exact_mod_cast hrle))
  have hpow := pow_le_pow_left₀ (sub_nonneg.mpr hratio) (sub_le_sub_left hlo 1) k
  have hforce : 4 * (r : ℝ) / (n : ℝ) ≤ ε / 32 := by rw [mul_div_assoc]; linarith
  refine ⟨hnpos, r, d, hrle, hdle, ?_, ?_, ?_⟩
  · linarith
  · have hcoef : A * (4 * ρ) ≤ ε / 2 := by linarith
    calc
      A * (2 * (d : ℝ)) ≤ A * (2 * (2 * ρ * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdu (by norm_num)) hA
      _ = A * (4 * ρ) * (n : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hpos.le
  · intro G hG hfree hsingle
    exact hcover n hnpos G hG hfree (hsingle.trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (𝓿               _)))

end W390Packing

end

section

namespace W390Approximation

open W390AnchorBlocks

/-- Finite averaging with both anchor samples constrained to avoid the same
exceptional vertices. A union bound loses at most half the sample mass. -/
theorem choose_good_samples {n k l : ℕ} (hn : 0 < n) (B : Finset (Fin n))
    (hrare : 2*(k+l)*B.card ≤ n) (cost : (Fin k → Fin n) → (Fin l → Fin n) → ℕ)
    (budget : ℝ) (hb : 0 ≤ budget)
    (hcost : ((∑ s, ∑ t, cost s t : ℕ) : ℝ) ≤ (n : ℝ)^(k+l) * budget / 2) :
    ∃ s : Fin k → Fin n, ∃ t : Fin l → Fin n, (∀ i, s i ∉ B) ∧ (∀ j, t j ∉ B) ∧
      (cost s t : ℝ) ≤ budget := by
  classical
  let G := 𝒞           \ B
  let S := 𝓛                (fun _ : Fin k => G)
  let T := 𝓛                (fun _ : Fin l => G)
  let X := S ×ˢ T
  have hg : G.card = n-B.card := by
    rw [show G = 𝒞           \ B from rfl, 𝓇                           (𝒬                  _)]
    simp
  have hc : X.card = (n-B.card)^(k+l) := by
    simp only [X, S, T, 𝕓                  , 𝓧                          , hg, pow_add]
  have mass : n^(k+l) ≤ 2*X.card := by
    rw [hc]
    exact W390Landmark.half_avoids n B.card (k+l) (by simpa using 𝓍                   B) hrare
  have hx : X.Nonempty := by
    apply 𝓢.mp              
    have hpos : 0 < n^(k+l) := 𝔉           hn
    omega
  have hr : (n : ℝ)^(k+l) ≤ 2*(X.card : ℝ) := by exact_mod_cast mass
  by_contra! hnone
  have strict (p) (hp : p ∈ X) : budget < (cost p.1 p.2 : ℝ) := by
    obtain ⟨hs, ht⟩ := 𝕁.mp                  hp
    have hs' : ∀ i, p.1 i ∉ B := fun i => (𝒵.mp                ((𝓊.mp                    hs) i)).2
    have ht' : ∀ j, p.2 j ∉ B := fun j => (𝒵.mp                ((𝓊.mp                    ht) j)).2
    exact hnone p.1 p.2 hs' ht'
  have hslt : (∑ _p ∈ X, budget) < ∑ p ∈ X, (cost p.1 p.2 : ℝ) :=
    𝔮                 (fun p hp => (strict p hp).le) (by
      obtain ⟨p, hp⟩ := hx
      exact ⟨p, hp, strict p hp⟩)
  have full : (∑ p ∈ X, (cost p.1 p.2 : ℝ)) ≤ ((∑ s, ∑ t, cost s t : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ p : (Fin k → Fin n) × (Fin l → Fin n), (cost p.1 p.2 : ℝ) :=
        𝓅                                     (𝒬                  X) (fun _ _ _ => by positivity)
      _ = _ := by rw [𝓭                    ]; simp only [𝔡           ]
  simp only [𝓀               , nsmul_eq_mul] at hslt
  have scale := mul_le_mul_of_nonneg_right hr hb
  linarith only [hslt, full, hcost, scale]

private theorem color_swap {n : ℕ} (G : Finset (Finset (Fin n))) (a b c : Fin n) :
    W390Quartets.color G a b c = W390Quartets.color G a c b := by
  have eq : ({a,b,c} : Finset (Fin n)) = {a,c,b} := by ext x; simp [or_comm]
  simp only [W390Quartets.color, eq]

private theorem row_color {n : ℕ} (G : Finset (Finset (Fin n))) (p a b : Fin n) :
    decide (b ∈ W390Packing.pivotRows G p a) = W390Quartets.color G a b p := by
  have eq : ({p,a,b} : Finset (Fin n)) = {a,b,p} := by ext x; simp [or_comm, or_left_comm]
  have reorder : W390Quartets.color G p a b = W390Quartets.color G a b p := by
    simp only [W390Quartets.color, eq]
  have link_color : W390LinkVC.link (W390FaceLaw.bit G) p a b = W390Quartets.color G a b p := by
    unfold W390LinkVC.link
    rw [← W390Quartets.color_bit G p a b, reorder]
    cases W390Quartets.color G a b p <;> rfl
  have membership : b ∈ W390Packing.pivotRows G p a ↔ W390Quartets.color G a b p = true := by
    rw [← link_color]
    exact ⟨fun h => (𝒢.mp                 h).2,
      fun h => 𝒢.mpr                 ⟨𝒥               _, h⟩⟩
  by_cases hb : b ∈ W390Packing.pivotRows G p a
  · simp [hb, membership.mp hb]
  · have absent : W390Quartets.color G a b p ≠ true := fun h => hb (membership.mpr h)
    cases hc : W390Quartets.color G a b p with
    | false => simp [hb]
    | true => exact (absent hc).elim

/-- Once scalar parameters put the total expected error and the exceptional
anchor set below their budgets, one common bounded labeling suffices. -/
theorem finite_approximation {n k l m d L : ℕ} (hn : 0 < n) (G : Finset (Finset (Fin n)))
    (B : Finset (Fin n)) (hrare : 2*(k+l)*B.card ≤ n)
    (hcovers : ∀ p ∉ B, ∃ C : Finset (Fin n), C.card ≤ m ∧
      (W390Packing.uncovered (W390Packing.pivotRows G p) d C).card ≤ L)
    (ε : ℝ) (hε : 0 < ε)
    (hexp : ((∑ s : Fin k → Fin n, ∑ t : Fin l → Fin n,
      tripleError (W390Quartets.color G) (sampledRule (W390Quartets.color G) false s t) : ℕ) : ℝ) ≤
      (n : ℝ)^(k+l) * (ε/2 * (n : ℝ)^3) / 2)
    (hblock : ((n^2*(3*k+l)*(d+L) : ℕ) : ℝ) ≤ ε/2*(n : ℝ)^3) :
    ∃ c : Fin n → Fin (𝒜            (AnchorLabel k l m)),
      ∃ U : Fin (𝒜            (AnchorLabel k l m)) → Fin (𝒜            (AnchorLabel k l m)) →
        Fin (𝒜            (AnchorLabel k l m)) → Bool,
        (tripleError (W390Quartets.color G) (fun a b d => U (c a) (c b) (c d)) : ℝ) ≤ ε*(n : ℝ)^3 := by
  classical
  let e := W390Quartets.color G
  obtain ⟨s, t, hs, ht, cheap⟩ := choose_good_samples hn B hrare
    (fun s t => tripleError e (sampledRule e false s t)) (ε/2*(n : ℝ)^3) (by positivity) hexp
  obtain ⟨lab, hmodel⟩ := bounded_vertex_predictor false
    (fun i => W390Packing.pivotRows G (s i)) (fun j => W390Packing.pivotRows G (t j))
    (fun j i x => e x (t j) (s i)) (fun i => hcovers _ (hs i)) (fun j => hcovers _ (ht j))
  simp only [row_color] at hmodel
  change tripleError (sampledRule e false s t)
    (fun a b c => vertexRule false (lab a) (lab b) (lab c)) ≤ _ at hmodel
  obtain ⟨c,U,heq⟩ := reindex lab (vertexRule false) e
  refine ⟨c,U, ?_⟩
  rw [heq]
  have tri := triple_triangle e (sampledRule e false s t) (fun a b d => vertexRule false (lab a) (lab b) (lab d))
  have tri' := (𝔧           (α := ℝ)).mpr tri
  have hmodel' := (𝔧           (α := ℝ)).mpr hmodel
  push_cast at tri' hmodel' hblock
  dsimp only [e] at *
  linarith only [tri', hmodel', hblock, cheap]

private theorem error_scaled {n r k l S D : ℕ} (hn : 0 < n) (hr : r ≤ n) (hk : 0 < k) (δ : ℝ)
    (hD : (D : ℝ) ≤ 256 * δ * (n : ℝ)^4)
    (h : (l+1)*S ≤ (l+1)*n^l*(k*n^(k-1)*D) +
      n^2*(((l+1)*4*r+n)*n^l*n^k + ((l+1)*2*n^l)*(n*(n-r)^k))) :
    (S : ℝ) ≤ (n : ℝ)^(k+l) * (n : ℝ)^3 *
      (256*(k : ℝ)*δ + 4*(r : ℝ)/(n : ℝ) + 1/((l : ℝ)+1) +
        2*(1-(r : ℝ)/(n : ℝ))^k) := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j+1 := ⟨k-1, by omega⟩
  have npos : (0 : ℝ) < n := by exact_mod_cast hn
  have lpos : 0 < (l : ℝ)+1 := by positivity
  have re : (((l+1)*S : ℕ) : ℝ) ≤
      (((l+1)*n^l*((j+1)*n^(j+1-1)*D) +
        n^2*(((l+1)*4*r+n)*n^l*n^(j+1) + ((l+1)*2*n^l)*(n*(n-r)^(j+1))) : ℕ) : ℝ) := by
    exact_mod_cast h
  simp only [Nat.add_sub_cancel, 𝓯           , 𝔤           , 𝔅           , 𝔣           ,
    𝔛             , 𝔢            hr] at re
  apply le_of_mul_le_mul_left _ lpos
  calc
    _ ≤ _ := re
    _ ≤ ((l : ℝ)+1)*(n : ℝ)^l*(((j : ℝ)+1)*(n : ℝ)^j*(256*δ*(n : ℝ)^4)) +
        (n : ℝ)^2*((((l : ℝ)+1)*4*(r : ℝ)+(n : ℝ))*(n : ℝ)^l*(n : ℝ)^(j+1) +
          (((l : ℝ)+1)*2*(n : ℝ)^l)*((n : ℝ)*((n : ℝ)-(r : ℝ))^(j+1))) := by
      gcongr
    _ = _ := by
      have ratio : 1-(r : ℝ)/(n : ℝ) = ((n : ℝ)-(r : ℝ))/(n : ℝ) := by
        field_simp
      rw [ratio, div_pow]
      simp only [pow_add, pow_one, 𝓯           , 𝔣           ]
      field_simp
      ring

/-- Uniform vertex-block approximation follows from the landmark error bound,
the bounded-VC packing theorem on the actual links, and finite averaging. -/
theorem bounded_approximation : BoundedApproximation := by
  classical
  intro ε hε
  obtain ⟨k,l,m,N,hk,_hm,δ,hδ,params⟩ := W390Packing.landmark_parameters ε hε
  refine ⟨𝒜            (AnchorLabel k l m), δ, hδ, N, ?_⟩
  intro n hN G hG hfree hfew
  obtain ⟨hn,r,d,hr,_hd,hscalar,hblock,hcov⟩ := params n hN
  obtain ⟨P,hP,hgood⟩ := hcov G hG hfree hfew
  have rare : 2*(k+l)*P.card ≤ n := by
    have hden : 0 < 8*((k : ℝ)+(l : ℝ)+1) := by positivity
    have hquot : (P.card : ℝ) ≤ (n : ℝ)/(8*((k : ℝ)+(l : ℝ)+1)) := by
      exact hP.trans_eq (by rw [one_div, div_eq_mul_inv, mul_comm])
    have hp := (le_div_iff₀ hden).mp hquot
    have hmul : 2*((k : ℝ)+(l : ℝ))*(P.card : ℝ) ≤ (n : ℝ) := by
      apply le_trans _ hp
      nlinarith only [show 0 ≤ (P.card : ℝ) by positivity,
        show 0 ≤ (P.card : ℝ)*(k : ℝ) by positivity,
        show 0 ≤ (P.card : ℝ)*(l : ℝ) by positivity]
    exact_mod_cast hmul
  apply finite_approximation (k := k) (l := l) (m := m) (d := d) (L := d) hn G P rare
  · intro p hp
    obtain ⟨C, hcm, hcd⟩ := hgood p hp
    exact ⟨C,hcm.le,hcd.le⟩
  · exact hε
  · let e := W390Quartets.color G
    let S := ∑ s : Fin k → Fin n, ∑ t : Fin l → Fin n, tripleError e (sampledRule e false s t)
    have draw := expected_graphPredict_error e (color_swap G) false r k l
    simp only [𝒯               ] at draw
    have hdanger : (badOrdered e : ℝ) ≤ 256*δ*(n : ℝ)^4 := by
      have natBound : badOrdered e ≤ 256*(W390.singleFour G).card := W390Quartets.sum_bad_pivots_le G hG hfree
      have hb : (badOrdered e : ℝ) ≤ 256*((W390.singleFour G).card : ℝ) := by exact_mod_cast natBound
      have hc : (n.choose 4 : ℝ) ≤ (n : ℝ)^4 := by exact_mod_cast 𝓫                 n 4
      calc
        _ ≤ _ := hb
        _ ≤ 256 * (δ*(n.choose 4 : ℝ)) := by linarith only [hfew]
        _ ≤ 256 * (δ*(n : ℝ)^4) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hδ.le) (by norm_num)
        _ = _ := by ring
    have hscaled := error_scaled (S := S) hn hr hk δ hdanger draw
    calc
      (S : ℝ) ≤ _ := hscaled
      _ ≤ (n : ℝ)^(k+l)*(n : ℝ)^3*(ε/4) :=
        mul_le_mul_of_nonneg_left hscalar.le (by positivity)
      _ = _ := by ring
  · push_cast
    have hscaled := mul_le_mul_of_nonneg_left hblock (sq_nonneg (n : ℝ))
    nlinarith only [hscaled]

end W390Approximation

end

section

/- Independent uniform representatives of finite vertex classes. -/

namespace W390Representatives

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

abbrev Fiber (c : V → I) (i : I) := {x : V // c x = i}
abbrev Choice (c : V → I) := (i : I) → Fiber c i

def value {c : V → I} (r : Choice c) (i : I) : V := (r i).1

def selected {c : V → I} (r : Choice c) : Finset V := 𝒞.image           (value r)

omit [Fintype V] [DecidableEq I] in
theorem mem_selected {c : V → I} (r : Choice c) (x : V) :
    x ∈ selected r ↔ value r (c x) = x := by
  constructor
  · intro hx
    obtain ⟨i, _, rfl⟩ := 𝒩.mp                hx
    exact congrArg (value r) (r i).property
  · intro hx
    exact 𝒩.mpr                ⟨c x, 𝒥               _, hx⟩

/-- Allowed choices in one fiber when the sample must contain all of S. -/
noncomputable def allowed (c : V → I) (S : Finset V) (i : I) : Finset (Fiber c i) := by
  classical
  exact 𝒞.filter           (fun x => ∀ v ∈ S, c v = i → x.1 = v)

omit [Fintype I] in
theorem mem_allowed (c : V → I) (S : Finset V) (i : I) (x : Fiber c i) :
    x ∈ allowed c S i ↔ ∀ v ∈ S, c v = i → x.1 = v := by
  classical
  simp only [allowed, 𝒢                , 𝒥              , true_and]

noncomputable def containing (c : V → I) (S : Finset V) : Finset (Choice c) := by
  classical
  exact 𝒞.filter           (fun r => ∀ i, r i ∈ allowed c S i)

theorem containing_iff_coordinates (c : V → I) (S : Finset V) (r : Choice c) :
    r ∈ containing c S ↔ ∀ i, r i ∈ allowed c S i := by
  classical
  simp only [containing, 𝒢                , 𝒥              , true_and]

theorem mem_containing (c : V → I) (S : Finset V) (r : Choice c) :
    r ∈ containing c S ↔ S ⊆ selected r := by
  rw [containing_iff_coordinates]
  constructor
  · intro hall v hv
    exact (mem_selected r v).mpr ((mem_allowed c S (c v) _).mp (hall (c v)) v hv rfl)
  · intro h i
    apply (mem_allowed c S i _).mpr
    intro v hv hvi
    subst i
    exact (mem_selected r _).mp (h hv)

/-- The coordinate restrictions multiply, with no independence assumption left to prove. -/
theorem card_containing (c : V → I) (S : Finset V) :
    (containing c S).card = ∏ i, (allowed c S i).card := by
  classical
  let equiv : ↥(containing c S) ≃ ((i : I) → ↥(allowed c S i)) :=
    { toFun := fun r i => ⟨r.1 i, ((containing_iff_coordinates c S _).mp r.2) i⟩
      invFun := fun p => ⟨fun i => (p i).1, (containing_iff_coordinates c S _).mpr (fun i => (p i).2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    (containing c S).card = 𝒜            ↥(containing c S) := (𝓈                _).symm
    _ = 𝒜            ((i : I) → ↥(allowed c S i)) := 𝓳                  equiv
    _ = _ := by simp only [𝔑              , 𝓈               ]

omit [Fintype I] in
private theorem allowed_one (c : V → I) (S : Finset V) (hc : 𝓏         c (↑S : Set V))
    {i : I} (hi : i ∈ S.image c) : (allowed c S i).card = 1 := by
  classical
  obtain ⟨v, hv, hvi⟩ := 𝒩.mp                hi
  let x : Fiber c i := ⟨v, hvi⟩
  have eq : allowed c S i = {x} := by
    ext y
    rw [mem_allowed, 𝓋                   ]
    constructor
    · intro hy
      exact Subtype.ext (hy v hv hvi)
    · rintro rfl w hw hwi
      exact hc hv hw (hvi.trans hwi.symm)
  rw [eq, 𝔂                    ]

omit [Fintype I] in
private theorem allowed_all (c : V → I) (S : Finset V) {i : I} (hi : i ∉ S.image c) :
    allowed c S i = 𝒞           := by
  classical
  ext x
  simp only [𝒥              , iff_true, mem_allowed]
  intro v hv hvi
  exact (hi (𝒩.mpr                ⟨v, hv, hvi⟩)).elim

/-- A set using distinct labels fixes exactly one choice in each label it uses. -/
theorem card_containing_mul_fibers (c : V → I) (S : Finset V)
    (hc : 𝓏         c (↑S : Set V)) :
    (containing c S).card * (∏ i ∈ S.image c, 𝒜            (Fiber c i)) = 𝒜            (Choice c) := by
  classical
  rw [card_containing, ← 𝔶                      (S.image c) (fun i => 𝒜            (Fiber c i)),
    ← 𝔵                      ]
  change _ = 𝒜            ((i : I) → Fiber c i)
  rw [𝔑              ]
  apply 𝔸                 rfl
  intro i _
  by_cases hi : i ∈ S.image c
  · simp only [if_pos hi, allowed_one c S hc hi, one_mul]
  · simp only [if_neg hi, allowed_all c S hi, 𝒪               , mul_one]

/-- Two different prescribed vertices in one fiber cannot both be selected. -/
theorem card_containing_of_collision (c : V → I) (S : Finset V)
    (hc : ¬ 𝓏         c (↑S : Set V)) : (containing c S).card = 0 := by
  classical
  apply 𝔇.mpr                  
  apply 𝓶.mpr                                
  intro r hr
  have sub := (mem_containing c S r).mp hr
  apply hc
  intro x hx y hy eq
  exact ((mem_selected r x).mp (sub hx)).symm.trans
    ((congrArg (value r) eq).trans ((mem_selected r y).mp (sub hy)))

theorem card_containing_bound (c : V → I) (S : Finset V) (hS : S.card = 4)
    (m : ℕ) (hmin : ∀ i, m ≤ 𝒜            (Fiber c i)) :
    (containing c S).card * m ^ 4 ≤ 𝒜            (Choice c) := by
  classical
  by_cases hc : 𝓏         c (↑S : Set V)
  · have lower (A : Finset I) : m ^ A.card ≤ ∏ i ∈ A, 𝒜            (Fiber c i) := by
      induction A using 𝕊                   with
      | empty => simp
      | @insert i A hmem ih =>
        rw [𝓥                            hmem, pow_succ, 𝔷                  hmem]
        exact (Nat.mul_le_mul ih (hmin i)).trans_eq (mul_comm _ _)
    have hfour := (𝓓                          hc).trans hS
    have hle := lower (S.image c)
    rw [hfour] at hle
    exact (𝒴                   _ hle).trans_eq (card_containing_mul_fibers c S hc)
  · rw [card_containing_of_collision c S hc, zero_mul]
    exact 𝓼           _

/-- Selections containing at least one forbidden member of the family. -/
noncomputable def badChoices (c : V → I) (B : Finset (Finset V)) : Finset (Choice c) := by
  classical
  exact B.biUnion (containing c)

theorem mem_badChoices (c : V → I) (B : Finset (Finset V)) (r : Choice c) :
    r ∈ badChoices c B ↔ ∃ S ∈ B, S ⊆ selected r := by
  classical
  simp only [badChoices, 𝓉                 , mem_containing]

/-- Failure probability is at most the number of forbidden four-sets divided by
the fourth power of the minimum class size, in denominator-free form. -/
theorem badChoices_bound (c : V → I) (B : Finset (Finset V))
    (hB : ∀ S ∈ B, S.card = 4) (m : ℕ) (hmin : ∀ i, m ≤ 𝒜            (Fiber c i)) :
    (badChoices c B).card * m ^ 4 ≤ B.card * 𝒜            (Choice c) := by
  classical
  have union_bound : (badChoices c B).card ≤ ∑ S ∈ B, (containing c S).card :=
    𝓆                     
  calc
    (badChoices c B).card * m ^ 4 ≤ (∑ S ∈ B, (containing c S).card) * m ^ 4 :=
      𝒶                    _ union_bound
    _ = ∑ S ∈ B, (containing c S).card * m ^ 4 := by rw [𝓾             ]
    _ ≤ ∑ _S ∈ B, 𝒜            (Choice c) :=
      𝒦                 (fun S hS => card_containing_bound c S (hB S hS) m hmin)
    _ = _ := by simp

omit [DecidableEq V] in
theorem card_choice_pos (c : V → I) (hpos : ∀ i, 0 < 𝒜            (Fiber c i)) :
    0 < 𝒜            (Choice c) := by
  classical
  exact 𝓰.mpr                   
    ⟨fun i => Classical.choice (𝓰.mp                    (hpos i))⟩

/-- Exact probability in an independent uniform draw from each nonempty block. -/
theorem containing_probability (c : V → I) (S : Finset V) (hc : 𝓏         c (↑S : Set V))
    (hpos : ∀ i, 0 < 𝒜            (Fiber c i)) :
    ((containing c S).card : ℝ) / 𝒜            (Choice c) =
      1 / (∏ i ∈ S.image c, (𝒜            (Fiber c i) : ℝ)) := by
  classical
  have total : 0 < (𝒜            (Choice c) : ℝ) := by exact_mod_cast card_choice_pos c hpos
  have weighted : 0 < ∏ i ∈ S.image c, (𝒜            (Fiber c i) : ℝ) := by
    apply 𝔴              
    intro i _
    exact_mod_cast hpos i
  apply (div_eq_div_iff total.ne' weighted.ne').2
  rw [one_mul]
  exact_mod_cast card_containing_mul_fibers c S hc

theorem badChoices_probability_le (c : V → I) (B : Finset (Finset V))
    (hB : ∀ S ∈ B, S.card = 4) (m : ℕ) (hm : 0 < m)
    (hmin : ∀ i, m ≤ 𝒜            (Fiber c i)) :
    ((badChoices c B).card : ℝ) / 𝒜            (Choice c) ≤ (B.card : ℝ) / (m : ℝ)^4 := by
  have hpos : ∀ i, 0 < 𝒜            (Fiber c i) := fun i => lt_of_lt_of_le hm (hmin i)
  have total : 0 < (𝒜            (Choice c) : ℝ) := by exact_mod_cast card_choice_pos c hpos
  have mpos : (0 : ℝ) < m := by exact_mod_cast hm
  apply (div_le_div_iff₀ total (pow_pos mpos 4)).2
  exact_mod_cast badChoices_bound c B hB m hmin

/-- Restriction to occupied labels drops empty fibers of an arbitrary map. -/
abbrev Active (c : V → I) := ↥(𝒞.image           c)

def activeLabel (c : V → I) (v : V) : Active c :=
  ⟨c v, 𝒹                       c (𝒥               v)⟩

omit [Fintype I] [DecidableEq V] in
theorem active_fiber_pos (c : V → I) (i : Active c) :
    0 < 𝒜            (Fiber (activeLabel c) i) := by
  obtain ⟨v, _, hv⟩ := 𝒩.mp                i.property
  exact 𝓰.mpr                    ⟨⟨v, Subtype.ext hv⟩⟩

end W390Representatives

end

section

namespace W390Representatives

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

abbrev Cell (c : V → I) (i j k : I) := Fiber c i × Fiber c j × Fiber c k

def cellPopulation (c : V → I) (i j k : I) : ℕ :=
  𝒜            (Fiber c i) * (𝒜            (Fiber c j) * 𝒜            (Fiber c k))

omit [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] in
private theorem different_vertices {c : V → I} {i j : I} (a : Fiber c i) (b : Fiber c j)
    (h : i ≠ j) : a.1 ≠ b.1 :=
  fun e => h (a.property.symm.trans ((congrArg c e).trans b.property))

theorem card_fix_three (c : V → I) (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a : Fiber c i) (b : Fiber c j) (d : Fiber c k) :
    ((𝒞           : Finset (Choice c)).filter (fun r => (r i, r j, r k) = (a, b, d))).card *
      cellPopulation c i j k = 𝒜            (Choice c) := by
  classical
  let S : Finset V := {a.1, b.1, d.1}
  have images : S.image c = {i, j, k} := by simp [S, a.property, b.property, d.property]
  have hcard : S.card = 3 := 𝓸.mpr                              
    ⟨different_vertices a b hij, different_vertices a d hik, different_vertices b d hjk⟩
  have inj : 𝓏         c (↑S : Set V) := by
    apply 𝓜.mp                    
    rw [images, hcard]
    exact 𝓸.mpr                               ⟨hij, hik, hjk⟩
  have eq : (𝒞.filter           (fun r : Choice c => (r i, r j, r k) = (a, b, d))) =
      containing c S := by
    ext r
    simp only [𝒢                , 𝒥              , true_and, mem_containing, S,
      𝕆                       , 𝓨                          , mem_selected, a.property, b.property,
      d.property]
    constructor
    · intro h
      exact ⟨congrArg (fun p : Cell c i j k => p.1.1) h,
        congrArg (fun p : Cell c i j k => p.2.1.1) h,
        congrArg (fun p : Cell c i j k => p.2.2.1) h⟩
    · rintro ⟨ha, hb, hd⟩
      exact Prod.ext (Subtype.ext ha) (Prod.ext (Subtype.ext hb) (Subtype.ext hd))
  rw [eq]
  simpa [images, cellPopulation, hij, hik, hjk] using card_containing_mul_fibers c S inj

/-- Three distinct coordinates of a uniformly chosen representative assignment
have the uniform distribution on the product of their three fibers. -/
theorem three_marginal (c : V → I) (hpos : ∀ l, 0 < 𝒜            (Fiber c l))
    (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (w : Cell c i j k → ℝ) :
    (∑ r : Choice c, w (r i, r j, r k)) / (𝒜            (Choice c) : ℝ) =
      (∑ p : Cell c i j k, w p) / (cellPopulation c i j k : ℝ) := by
  classical
  let evaluation : Choice c → Cell c i j k := fun r => (r i, r j, r k)
  let level := fun p : Cell c i j k => (𝒞           : Finset (Choice c)).filter (fun r => evaluation r = p)
  have count (p : Cell c i j k) : ((level p).card : ℝ) * (cellPopulation c i j k : ℝ) =
      (𝒜            (Choice c) : ℝ) := by
    obtain ⟨a, b, d⟩ := p
    exact_mod_cast card_fix_three c i j k hij hik hjk a b d
  have sum_levels : (∑ r : Choice c, w (evaluation r)) =
      ∑ p : Cell c i j k, ((level p).card : ℝ) * w p := by
    calc
      (∑ r : Choice c, w (evaluation r)) =
          ∑ r : Choice c, ∑ p : Cell c i j k, if evaluation r = p then w p else 0 := by
        apply 𝒰                rfl
        intro r _
        simp
      _ = ∑ p : Cell c i j k, ∑ r : Choice c, if evaluation r = p then w p else 0 :=
        𝒽              
      _ = _ := by
        apply 𝒰                rfl
        intro p _
        rw [← 𝒷                ]
        simp [level]
  have total : (0 : ℝ) < 𝒜            (Choice c) := by exact_mod_cast card_choice_pos c hpos
  have pop_nat : 0 < cellPopulation c i j k :=
    𝓽           (hpos i) (𝓽           (hpos j) (hpos k))
  have pop : (0 : ℝ) < cellPopulation c i j k := by exact_mod_cast pop_nat
  apply (div_eq_div_iff total.ne' pop.ne').2
  change (∑ r : Choice c, w (evaluation r)) * (cellPopulation c i j k : ℝ) = _
  rw [sum_levels, 𝓾             , 𝓾             ]
  apply 𝒰                rfl
  intro p _
  calc
    ((level p).card : ℝ) * w p * (cellPopulation c i j k : ℝ) =
        w p * (((level p).card : ℝ) * (cellPopulation c i j k : ℝ)) := by ring
    _ = _ := by rw [count]

abbrev LabelTriple (I : Type*) := I × I × I

def distinctLabels (p : LabelTriple I) : Prop :=
  p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2

/-- Mean absolute discrepancy from the table in a single ordered cell. -/
noncomputable def cellDiscrepancy (c : V → I) (signal : V → V → V → ℝ)
    (table : I → I → I → ℝ) (p : LabelTriple I) : ℝ :=
  (∑ t : Cell c p.1 p.2.1 p.2.2, |signal t.1.1 t.2.1.1 t.2.2.1 - table p.1 p.2.1 p.2.2|) /
    (cellPopulation c p.1 p.2.1 p.2.2 : ℝ)

/-- Weighted discrepancy observed on the representative assignment. -/
noncomputable def sampleDiscrepancy {c : V → I} (D : Finset (LabelTriple I))
    (weight : LabelTriple I → ℝ) (signal : V → V → V → ℝ) (table : I → I → I → ℝ)
    (r : Choice c) : ℝ :=
  ∑ p ∈ D, weight p * |signal (value r p.1) (value r p.2.1) (value r p.2.2) -
    table p.1 p.2.1 p.2.2|

/-- Arbitrary cell weights commute with representative sampling. In particular
a cell-population weight counts the discrepancy on ordered vertex triples. -/
theorem weighted_discrepancy_mean (c : V → I) (hpos : ∀ i, 0 < 𝒜            (Fiber c i))
    (D : Finset (LabelTriple I)) (hD : ∀ p ∈ D, distinctLabels p)
    (weight : LabelTriple I → ℝ) (signal : V → V → V → ℝ) (table : I → I → I → ℝ) :
    (∑ r : Choice c, sampleDiscrepancy D weight signal table r) / (𝒜            (Choice c) : ℝ) =
      ∑ p ∈ D, weight p * cellDiscrepancy c signal table p := by
  classical
  unfold sampleDiscrepancy
  rw [𝒽              , 𝔰             ]
  apply 𝒰                rfl
  intro p hp
  unfold cellDiscrepancy
  rw [← 𝒻             , mul_div_assoc]
  obtain ⟨hij, hik, hjk⟩ := hD p hp
  apply congrArg (fun z => weight p * z)
  exact three_marginal c hpos p.1 p.2.1 p.2.2 hij hik hjk
    (fun t => |signal t.1.1 t.2.1.1 t.2.2.1 - table p.1 p.2.1 p.2.2|)

end W390Representatives

end

section

namespace W390Representatives

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

def labels (c : V → I) (t : LabelTriple V) : LabelTriple I :=
  (c t.1, c t.2.1, c t.2.2)

noncomputable def distinctCells (I : Type*) [Fintype I] : Finset (LabelTriple I) := by
  classical
  exact 𝒞.filter           distinctLabels

noncomputable def labelCell (c : V → I) (p : LabelTriple I) : Finset (LabelTriple V) := by
  classical
  exact 𝒞.filter           (fun t => labels c t = p)

private def asCell (c : V → I) (p : LabelTriple I) (x : ↥(labelCell c p)) :
    Cell c p.1 p.2.1 p.2.2 := by
  have h : labels c x.1 = p := (𝒢.mp                 x.2).2
  exact (⟨x.1.1, congrArg Prod.fst h⟩, ⟨x.1.2.1, congrArg (fun t => t.2.1) h⟩,
    ⟨x.1.2.2, congrArg (fun t => t.2.2) h⟩)

def labelCellEquiv (c : V → I) (p : LabelTriple I) :
    ↥(labelCell c p) ≃ Cell c p.1 p.2.1 p.2.2 :=
  { toFun := asCell c p
    invFun := fun x => ⟨(x.1.1, x.2.1.1, x.2.2.1), 𝒢.mpr                
      ⟨𝒥               _, Prod.ext x.1.property (Prod.ext x.2.1.property x.2.2.property)⟩⟩
    left_inv := fun x => by apply Subtype.ext; rfl
    right_inv := fun x => by rfl }

omit [Fintype I] [DecidableEq V] in
theorem labelCell_card (c : V → I) (p : LabelTriple I) :
    (labelCell c p).card = cellPopulation c p.1 p.2.1 p.2.2 := by
  classical
  calc
    (labelCell c p).card = 𝒜            ↥(labelCell c p) := (𝓈                _).symm
    _ = 𝒜            (Cell c p.1 p.2.1 p.2.2) := 𝓳                  (labelCellEquiv c p)
    _ = _ := by simp only [Cell, 𝓵                , cellPopulation]

omit [Fintype I] [DecidableEq V] in
/-- A table constant on each selected class cell has its natural population weight. -/
theorem sum_cell_constants (c : V → I) (D : Finset (LabelTriple I)) (w : LabelTriple I → ℝ) :
    (∑ t ∈ (𝒞           : Finset (LabelTriple V)).filter (fun t => labels c t ∈ D),
      w (labels c t)) = ∑ p ∈ D, (cellPopulation c p.1 p.2.1 p.2.2 : ℝ) * w p := by
  classical
  calc
    _ = ∑ t : LabelTriple V, ∑ p ∈ D, if labels c t = p then w p else 0 := by
      rw [𝒷                ]
      apply 𝒰                rfl
      intro t _
      by_cases ht : labels c t ∈ D <;> simp [ht]
    _ = ∑ p ∈ D, ∑ t : LabelTriple V, if labels c t = p then w p else 0 := 𝒽              
    _ = _ := by
      apply 𝒰                rfl
      intro p _
      rw [← 𝒷                ]
      change (∑ _t ∈ labelCell c p, w p) = _
      simp [labelCell_card]

private noncomputable def pairCover (c : V → I) (order : V → V → V → LabelTriple V) :
    Finset (LabelTriple V) := by
  classical
  exact (𝒞           : Finset (V × V)).biUnion fun xz =>
    (𝒞           : Finset (Fiber c (c xz.1))).image fun y => order xz.1 y.1 xz.2

omit [Fintype I] in
private theorem mem_pairCover (c : V → I) (order : V → V → V → LabelTriple V)
    (x y z : V) (same : c y = c x) : order x y z ∈ pairCover c order := by
  classical
  exact 𝓉.mpr                  ⟨(x,z), 𝒥               _,
    𝒩.mpr                ⟨⟨y,same⟩, 𝒥               _, rfl⟩⟩

omit [Fintype I] in
private theorem pairCover_bound (c : V → I) (order : V → V → V → LabelTriple V)
    (M : ℕ) (hmax : ∀ i, 𝒜            (Fiber c i) ≤ M) :
    (pairCover c order).card ≤ (𝒜            V)^2 * M := by
  classical
  let row := fun xz : V × V => (𝒞           : Finset (Fiber c (c xz.1))).image
    (fun y => order xz.1 y.1 xz.2)
  calc
    (pairCover c order).card ≤ ∑ xz : V × V, (row xz).card := 𝓆                     
    _ ≤ ∑ _xz : V × V, M := by
      apply 𝒦                
      intro xz _
      calc
        (row xz).card ≤ (𝒞           : Finset (Fiber c (c xz.1))).card := 𝓱                   
        _ ≤ M := by simpa only [𝒪               ] using hmax (c xz.1)
    _ = _ := by simp [𝓵                , pow_two]

noncomputable def repeatedChoices (c : V → I) : Finset (LabelTriple V) := by
  classical
  exact 𝒞.filter           (fun t => labels c t ∉ distinctCells I)

/-- The three pairs of coordinate positions each cost at most |V|² times the
largest fiber. Tuples in which more than one pair repeats can occur in more than one cover. -/
theorem repeatedChoices_bound (c : V → I) (M : ℕ) (hmax : ∀ i, 𝒜            (Fiber c i) ≤ M) :
    (repeatedChoices c).card ≤ 3 * ((𝒜            V)^2 * M) := by
  classical
  let A := pairCover c (fun x y z => (x,y,z))
  let B := pairCover c (fun x y z => (x,z,y))
  let C := pairCover c (fun x y z => (z,x,y))
  have sub : repeatedChoices c ⊆ (A ∪ B) ∪ C := by
    rintro ⟨x,y,z⟩ h
    have hn : ¬ distinctLabels (labels c (x,y,z)) := by
      simpa only [repeatedChoices, distinctCells, 𝒢                , 𝒥              , true_and]
        using h
    by_cases a : c x = c y
    · exact 𝓖.mpr                (Or.inl (𝓖.mpr               
        (Or.inl (mem_pairCover c _ x y z a.symm))))
    by_cases b : c x = c z
    · exact 𝓖.mpr                (Or.inl (𝓖.mpr               
        (Or.inr (mem_pairCover c _ x z y b.symm))))
    by_cases d : c y = c z
    · exact 𝓖.mpr                (Or.inr (mem_pairCover c _ y z x d.symm))
    exact (hn ⟨a,b,d⟩).elim
  have a : A.card ≤ (𝒜            V)^2 * M := pairCover_bound c _ M hmax
  have b : B.card ≤ (𝒜            V)^2 * M := pairCover_bound c _ M hmax
  have d : C.card ≤ (𝒜            V)^2 * M := pairCover_bound c _ M hmax
  have u := 𝓑                    A B
  have v := 𝓑                    (A ∪ B) C
  have w := 𝒸                   sub
  omega

end W390Representatives

end

section

namespace W390Representatives

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

def atTriple {A : Type*} (f : A → A → A → ℝ) (t : LabelTriple A) : ℝ :=
  f t.1 t.2.1 t.2.2

def representativeValue {c : V → I} (r : Choice c) (signal : V → V → V → ℝ)
    (p : LabelTriple I) : ℝ :=
  signal (value r p.1) (value r p.2.1) (value r p.2.2)

noncomputable def originalTableError (c : V → I) (signal : V → V → V → ℝ)
    (table : I → I → I → ℝ) : ℝ := by
  classical
  exact ∑ t ∈ (𝒞           : Finset (LabelTriple V)).filter (fun t => labels c t ∈ distinctCells I),
    |atTriple signal t - atTriple table (labels c t)|

noncomputable def orderedError (c : V → I) (signal : V → V → V → ℝ) (r : Choice c) : ℝ :=
  ∑ t : LabelTriple V, |atTriple signal t - representativeValue r signal (labels c t)|

def populationWeight (c : V → I) (p : LabelTriple I) : ℝ := cellPopulation c p.1 p.2.1 p.2.2

/-- Every ordered disagreement between a graph signal and its representative pullback is
charged to the original table error, the sampled table error or a repeated class label. -/
theorem orderedError_bound (c : V → I) (M : ℕ) (hmax : ∀ i, 𝒜            (Fiber c i) ≤ M)
    (signal : V → V → V → ℝ) (hs : ∀ a b d, 0 ≤ signal a b d ∧ signal a b d ≤ 1)
    (table : I → I → I → ℝ) (r : Choice c) :
    orderedError c signal r ≤ originalTableError c signal table +
      sampleDiscrepancy (distinctCells I) (populationWeight c) signal table r +
      ((3 * ((𝒜            V)^2 * M) : ℕ) : ℝ) := by
  classical
  let D := distinctCells I
  let A := (𝒞           : Finset (LabelTriple V)).filter (fun t => labels c t ∈ D)
  let B := repeatedChoices c
  let err := fun t : LabelTriple V => |atTriple signal t - representativeValue r signal (labels c t)|
  let original := fun t : LabelTriple V => |atTriple signal t - atTriple table (labels c t)|
  let sampled := fun p : LabelTriple I => |representativeValue r signal p - atTriple table p|
  have triangle (t : LabelTriple V) : err t ≤ original t + sampled (labels c t) := by
    let h := atTriple signal t
    let v := representativeValue r signal (labels c t)
    let b := atTriple table (labels c t)
    change |h - v| ≤ |h - b| + |v - b|
    calc
      |h - v| = |(h-b)+(b-v)| := by ring_nf
      _ ≤ |h-b| + |b-v| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm b v]
  have hA : ∑ t ∈ A, err t ≤ originalTableError c signal table +
      sampleDiscrepancy D (populationWeight c) signal table r := by
    calc
      _ ≤ ∑ t ∈ A, (original t + sampled (labels c t)) :=
        𝒦                 (fun t _ => triangle t)
      _ = (∑ t ∈ A, original t) + ∑ t ∈ A, sampled (labels c t) := 𝒳                     
      _ = _ := congrArg (fun x => (∑ t ∈ A, original t) + x) (sum_cell_constants c D sampled)
  have hB : ∑ t ∈ B, err t ≤ ((3 * ((𝒜            V)^2 * M) : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ _t ∈ B, (1 : ℝ) := by
        apply 𝒦                
        intro t _
        have a := hs t.1 t.2.1 t.2.2
        have b := hs (value r (c t.1)) (value r (c t.2.1)) (value r (c t.2.2))
        change |signal t.1 t.2.1 t.2.2 -
          signal (value r (c t.1)) (value r (c t.2.1)) (value r (c t.2.2))| ≤ 1
        apply abs_le.mpr
        constructor <;> linarith [a.1, a.2, b.1, b.2]
      _ = (B.card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast repeatedChoices_bound c M hmax
  have split : (∑ t ∈ A, err t) + (∑ t ∈ B, err t) = orderedError c signal r :=
    𝔯                                    𝒞           (fun t => labels c t ∈ D) err
  rw [← split]
  exact add_le_add hA hB

omit [Fintype I] [DecidableEq V] in
/-- Summing any raw array by its occupied label cells loses no terms. -/
theorem sum_over_labelCells (c : V → I) (D : Finset (LabelTriple I)) (f : LabelTriple V → ℝ) :
    (∑ t ∈ (𝒞           : Finset (LabelTriple V)).filter (fun t => labels c t ∈ D), f t) =
      ∑ p ∈ D, ∑ t ∈ labelCell c p, f t := by
  classical
  calc
    _ = ∑ t : LabelTriple V, ∑ p ∈ D, if labels c t = p then f t else 0 := by
      rw [𝒷                ]
      apply 𝒰                rfl
      intro t _
      by_cases h : labels c t ∈ D <;> simp [h]
    _ = ∑ p ∈ D, ∑ t : LabelTriple V, if labels c t = p then f t else 0 := 𝒽              
    _ = _ := by
      apply 𝒰                rfl
      intro p _
      change (∑ t : LabelTriple V, if labels c t = p then f t else 0) =
        ∑ t ∈ (𝒞           : Finset (LabelTriple V)).filter (fun t => labels c t = p), f t
      rw [𝒷                ]

omit [DecidableEq V] in
theorem originalTableError_eq (c : V → I) (hpos : ∀ i, 0 < 𝒜            (Fiber c i))
    (signal : V → V → V → ℝ) (table : I → I → I → ℝ) :
    originalTableError c signal table =
      ∑ p ∈ distinctCells I, populationWeight c p * cellDiscrepancy c signal table p := by
  classical
  unfold originalTableError
  rw [sum_over_labelCells]
  apply 𝒰                rfl
  intro p _
  let w : Cell c p.1 p.2.1 p.2.2 → ℝ :=
    fun t => |signal t.1.1 t.2.1.1 t.2.2.1 - atTriple table p|
  have pos : 0 < cellPopulation c p.1 p.2.1 p.2.2 :=
    𝓽           (hpos p.1) (𝓽           (hpos p.2.1) (hpos p.2.2))
  have hp : (cellPopulation c p.1 p.2.1 p.2.2 : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  calc
    _ = ∑ t ∈ labelCell c p, |atTriple signal t - atTriple table p| := by
      apply 𝒰                rfl
      intro t ht
      rw [(𝒢.mp                 ht).2]
    _ = ∑ t : ↥(labelCell c p), w (labelCellEquiv c p t) := by
      change (∑ t ∈ labelCell c p, |atTriple signal t - atTriple table p|) =
        ∑ t : ↥(labelCell c p), |atTriple signal t.val - atTriple table p|
      exact (𝔱                   (labelCell c p)
        (fun t : LabelTriple V => |atTriple signal t - atTriple table p|)).symm
    _ = ∑ t : Cell c p.1 p.2.1 p.2.2, w t := Equiv.sum_comp (labelCellEquiv c p) w
    _ = _ := by
      change _ = (cellPopulation c p.1 p.2.1 p.2.2 : ℝ) *
        ((∑ t : Cell c p.1 p.2.1 p.2.2, w t) / (cellPopulation c p.1 p.2.1 p.2.2 : ℝ))
      exact (div_mul_cancel₀ _ hp).symm.trans (mul_comm _ _)

/-- Sampling doubles the original raw table discrepancy on average; the collision
charge is deterministic and works for blocks of unequal size. -/
theorem mean_orderedError_bound (c : V → I) (hpos : ∀ i, 0 < 𝒜            (Fiber c i))
    (M : ℕ) (hmax : ∀ i, 𝒜            (Fiber c i) ≤ M)
    (signal : V → V → V → ℝ) (hs : ∀ a b d, 0 ≤ signal a b d ∧ signal a b d ≤ 1)
    (table : I → I → I → ℝ) :
    (∑ r : Choice c, orderedError c signal r) / (𝒜            (Choice c) : ℝ) ≤
      2 * originalTableError c signal table + ((3 * ((𝒜            V)^2 * M) : ℕ) : ℝ) := by
  classical
  let R : ℝ := 𝒜            (Choice c)
  let L := originalTableError c signal table
  let C : ℝ := ((3 * ((𝒜            V)^2 * M) : ℕ) : ℝ)
  let sample : Choice c → ℝ :=
    sampleDiscrepancy (c := c) (distinctCells I) (populationWeight c) signal table
  have hR : 0 < R := by
    change 0 < (𝒜            (Choice c) : ℝ)
    exact_mod_cast card_choice_pos c hpos
  have expect : (∑ r : Choice c, sample r) / R = L :=
    (weighted_discrepancy_mean c hpos (distinctCells I)
      (fun _ h => (𝒢.mp                 h).2) (populationWeight c) signal table).trans
      (originalTableError_eq c hpos signal table).symm
  have total : (∑ r : Choice c, sample r) = L * R :=
    (div_mul_cancel₀ _ hR.ne').symm.trans (congrArg (fun x => x * R) expect)
  have bound : (∑ r : Choice c, orderedError c signal r) ≤ ∑ r : Choice c, (L + sample r + C) :=
    𝒦                 (fun r _ => orderedError_bound c M hmax signal hs table r)
  simp only [𝒳                     , 𝓀               , 𝒪               , nsmul_eq_mul] at bound
  change (∑ r : Choice c, orderedError c signal r) ≤ R * L + (∑ r : Choice c, sample r) + R * C at bound
  change (∑ r : Choice c, orderedError c signal r) / R ≤ 2*L+C
  apply (div_le_iff₀ hR).mpr
  linarith only [bound, total]

end W390Representatives

end

section

namespace W390Representatives

noncomputable section

/-- Exactly `k!` maps from `Fin k` have a prescribed image of size `k`. -/
private theorem card_maps_with_image {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (e : Finset V) (he : e.card = k) :
    ((𝒞           : Finset (Fin k → V)).filter (fun f => 𝒞.image           f = e)).card =
      k.factorial := by
  classical
  let F := (𝒞           : Finset (Fin k → V)).filter (fun f => 𝒞.image           f = e)
  let toFiber : (Fin k ↪ ↥e) → ↥F := fun g =>
    ⟨fun i => (g i).val, 𝒢.mpr                 ⟨𝒥               _, by
      apply 𝓎                             
      · intro v hv
        obtain ⟨i, _, rfl⟩ := 𝒩.mp                hv
        exact (g i).property
      · have hinj : 𝒲                  (fun i => (g i).val) :=
          Subtype.val_injective.comp g.injective
        rw [𝓃                              _ hinj, 𝒪               , 𝒯               , he]⟩⟩
  have hI : 𝒲                  toFiber := by
    intro f g h
    apply Function.Embedding.ext
    intro i
    exact Subtype.ext (congrFun (congrArg Subtype.val h) i)
  have hS : 𝔪                   toFiber := by
    intro f
    have hf : 𝒞.image           f.val = e := (𝒢.mp                 f.property).2
    have hcard : (𝒞.image           f.val).card = (𝒞           : Finset (Fin k)).card := by
      rw [hf, he, 𝒪               , 𝒯               ]
    have hinj : 𝒲                  f.val := fun i j hij =>
      (𝓜.mp                     hcard) (𝒥               i) (𝒥               j) hij
    let g : Fin k ↪ ↥e :=
      ⟨fun i => ⟨f.val i, by
        rw [← hf]
        exact 𝒹                       f.val (𝒥               i)⟩,
       fun _ _ hh => hinj (congrArg Subtype.val hh)⟩
    exact ⟨g, Subtype.ext rfl⟩
  have h := (𝓳                  (Equiv.ofBijective toFiber ⟨hI, hS⟩)).symm
  change F.card = k.factorial
  calc
    F.card = 𝒜            ↥F := (𝓈                F).symm
    _ = 𝒜            (Fin k ↪ ↥e) := h
    _ = k.factorial := by
      rw [𝔭                        , 𝓈               , 𝒯               , he, Nat.descFactorial_self]

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

def edgeValue (G : Finset (Finset V)) (x y z : V) : ℝ :=
  if ({x,y,z} : Finset V) ∈ G then 1 else 0

omit [Fintype V] in
theorem edgeValue_interval (G : Finset (Finset V)) (x y z : V) :
    0 ≤ edgeValue G x y z ∧ edgeValue G x y z ≤ 1 := by
  unfold edgeValue
  split <;> norm_num

private def tupleEquiv (V : Type*) : LabelTriple V ≃ (Fin 3 → V) where
  toFun t := ![t.1,t.2.1,t.2.2]
  invFun f := (f 0,f 1,f 2)
  left_inv _ := rfl
  right_inv f := by funext i; fin_cases i <;> rfl

private theorem sum_ordered_edges (G : Finset (Finset V)) (hG : G ⊆ 𝒞.powersetCard           3) :
    (∑ t : LabelTriple V, atTriple (edgeValue G) t) = 6 * (G.card : ℝ) := by
  classical
  let w := fun f : Fin 3 → V => if 𝒞.image           f ∈ G then (1 : ℝ) else 0
  calc
    _ = ∑ t : LabelTriple V, w (tupleEquiv V t) := by
      apply 𝒰                rfl
      intro t _
      have atZero : tupleEquiv V t 0 = t.1 := rfl
      have atOne : tupleEquiv V t 1 = t.2.1 := rfl
      have atTwo : tupleEquiv V t 2 = t.2.2 := rfl
      have entire : (𝒞           : Finset (Fin 3)) = {0, 1, 2} := by decide
      change (if ({t.1, t.2.1, t.2.2} : Finset V) ∈ G then (1 : ℝ) else 0) =
        (if 𝒞.image           (tupleEquiv V t) ∈ G then 1 else 0)
      rw [entire, 𝓲                  , 𝓲                  , 𝔁                     ,
        atZero, atOne, atTwo]
    _ = ∑ f : Fin 3 → V, w f := Equiv.sum_comp (tupleEquiv V) w
    _ = ∑ f : Fin 3 → V, ∑ e ∈ G, if 𝒞.image           f = e then (1 : ℝ) else 0 := by
      apply 𝒰                rfl
      intro f _
      simp [w]
    _ = ∑ e ∈ G, ∑ f : Fin 3 → V, if 𝒞.image           f = e then (1 : ℝ) else 0 :=
      𝒽              
    _ = ∑ _e ∈ G, (6 : ℝ) := by
      apply 𝒰                rfl
      intro e he
      have hc := card_maps_with_image e (𝒱.mp                       (hG he)).2
      rw [← 𝒷                ]
      simp [hc, Nat.factorial]
    _ = 6 * (G.card : ℝ) := by simp [mul_comm]

/-- Every changed unordered triple contributes exactly six ordered disagreements. -/
theorem six_times_edits (G H : Finset (Finset V)) (hG : G ⊆ 𝒞.powersetCard           3)
    (hH : H ⊆ 𝒞.powersetCard           3) :
    (∑ t : LabelTriple V, |atTriple (edgeValue G) t - atTriple (edgeValue H) t|) =
      6 * (((G \ H).card : ℝ) + ((H \ G).card : ℝ)) := by
  classical
  let E := (G \ H) ∪ (H \ G)
  have uniform : E ⊆ 𝒞.powersetCard           3 := by
    intro e h
    rcases 𝓖.mp                h with h | h
    · exact hG (𝒵.mp                h).1
    · exact hH (𝒵.mp                h).1
  have disj : Disjoint (G \ H) (H \ G) := 𝓌.mpr                   
    (fun _ a b => (𝒵.mp                a).2 (𝒵.mp                b).1)
  calc
    _ = ∑ t : LabelTriple V, atTriple (edgeValue E) t := by
      apply 𝒰                rfl
      rintro ⟨x,y,z⟩ _
      by_cases h : ({x,y,z} : Finset V) ∈ G <;> by_cases k : ({x,y,z} : Finset V) ∈ H <;>
        simp [E, atTriple, edgeValue, h, k]
    _ = 6 * (E.card : ℝ) := sum_ordered_edges E uniform
    _ = _ := by rw [show E.card = _ from 𝓠                             disj, 𝓯           ]

/-- Evaluating an ordered triple in a pullback, including repeated inputs or images. -/
theorem edgeValue_pull (G : Finset (Finset V)) (hG : G ⊆ 𝒞.powersetCard           3)
    (f : V → V) (x y z : V) :
    edgeValue (W390Clone.pull f G) x y z = edgeValue G (f x) (f y) (f z) := by
  classical
  let e : Finset V := {x,y,z}
  have hcap : e.card ≤ 3 := 𝕖                   
  have image_eq : e.image f = {f x,f y,f z} := by simp [e]
  have member : e ∈ W390Clone.pull f G ↔ e.image f ∈ G := by
    rw [W390Clone.mem_pull]
    constructor
    · exact And.right
    · intro hg
      have hcard := (𝒱.mp                       (hG hg)).2
      have hle : (e.image f).card ≤ e.card := 𝓱                   
      exact ⟨by omega, hg⟩
  change (if e ∈ W390Clone.pull f G then (1 : ℝ) else 0) =
    (if ({f x,f y,f z} : Finset V) ∈ G then 1 else 0)
  simp only [member, image_eq]

omit [Fintype I] [DecidableEq I] in
theorem orderedError_eq_edits (c : V → I) (G : Finset (Finset V))
    (hG : G ⊆ 𝒞.powersetCard           3) (r : Choice c) :
    orderedError c (edgeValue G) r =
      6 * (((G \ W390Clone.pull (fun x => value r (c x)) G).card : ℝ) +
        ((W390Clone.pull (fun x => value r (c x)) G \ G).card : ℝ)) := by
  classical
  let f := fun x => value r (c x)
  calc
    _ = ∑ t : LabelTriple V, |atTriple (edgeValue G) t - atTriple (edgeValue (W390Clone.pull f G)) t| := by
      apply 𝒰                rfl
      intro t _
      change |atTriple (edgeValue G) t - edgeValue G (f t.1) (f t.2.1) (f t.2.2)| =
        |atTriple (edgeValue G) t - edgeValue (W390Clone.pull f G) t.1 t.2.1 t.2.2|
      rw [edgeValue_pull G hG]
    _ = _ := six_times_edits G _ hG (W390Clone.pull_uniform f G)

theorem mean_edit_bound (c : V → I) (hpos : ∀ i, 0 < 𝒜            (Fiber c i))
    (M : ℕ) (hmax : ∀ i, 𝒜            (Fiber c i) ≤ M)
    (G : Finset (Finset V)) (hG : G ⊆ 𝒞.powersetCard           3) (table : I → I → I → ℝ) :
    (∑ r : Choice c, (((G \ W390Clone.pull (fun x => value r (c x)) G).card : ℝ) +
      ((W390Clone.pull (fun x => value r (c x)) G \ G).card : ℝ))) /
        (𝒜            (Choice c) : ℝ) ≤
      (2 * originalTableError c (edgeValue G) table + ((3 * ((𝒜            V)^2 * M) : ℕ) : ℝ)) / 6 := by
  have h := mean_orderedError_bound c hpos M hmax (edgeValue G) (edgeValue_interval G) table
  simp_rw [orderedError_eq_edits c G hG] at h
  rw [← 𝒻             , mul_div_assoc] at h
  linarith only [h]

end

end W390Representatives

end

section

/- Selecting a clean pullback under a strict upper bound on mean edit cost. -/

namespace W390Selection

open W390Representatives

/-- A finite mean bound permits excluding a specified collection of failed draws. -/
theorem exists_outside_with_cost_lt {R : Type*} [Fintype R] [DecidableEq R]
    (bad : Finset R) (cost : R → ℝ) (hcost : ∀ r, 0 ≤ cost r) (t : ℝ)
    (hbudget : ∑ r, cost r <
      ((𝒜            R : ℝ) - (bad.card : ℝ)) * t) :
    ∃ r, r ∉ bad ∧ cost r < t := by
  classical
  let good := 𝒞           \ bad
  have count : good.card + bad.card = 𝒜            R := by
    simpa only [good, 𝒪               ] using
      𝒿                                  (𝒬                  bad)
  have realCount : (good.card : ℝ) + (bad.card : ℝ) = 𝒜            R := by
    exact_mod_cast count
  by_contra hnone
  have hlower : ∀ r ∈ good, t ≤ cost r := by
    intro r hr
    exact le_of_not_gt (fun h => hnone ⟨r, (𝒵.mp                hr).2, h⟩)
  have hsum : (good.card : ℝ) * t ≤ ∑ r ∈ good, cost r := by
    simpa only [𝓀               , nsmul_eq_mul] using
      (𝒦                 hlower : (∑ _r ∈ good, t) ≤ ∑ r ∈ good, cost r)
  have hfull : ∑ r ∈ good, cost r ≤ ∑ r, cost r :=
    𝓅                                     (𝒬                  good)
      (fun r _ _ => hcost r)
  rw [← eq_sub_of_add_eq realCount] at hbudget
  exact (not_lt_of_ge (hsum.trans hfull)) hbudget

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

/-- A representative sample succeeds if and only if its induced graph is clean. -/
theorem clean_sample_iff (c : V → I) (G : Finset (Finset V)) (r : Choice c) :
    W390Clone.CleanOn G (selected r) ↔ r ∉ badChoices c (W390Clone.violations G) := by
  constructor
  · intro h hc
    obtain ⟨S, hbad, hsub⟩ := (mem_badChoices c _ r).mp hc
    obtain ⟨hfour, hone | hall⟩ := (W390Clone.mem_violations G S).mp hbad
    · exact (h S hsub hfour).1 hone
    · exact (h S hsub hfour).2 hall
  · intro hr S hsub hfour
    have hviol : S ∉ W390Clone.violations G := fun hv =>
      hr ((mem_badChoices c _ r).mpr ⟨S, hv, hsub⟩)
    exact ⟨fun h => hviol ((W390Clone.mem_violations G S).mpr ⟨hfour, Or.inl h⟩),
      fun h => hviol ((W390Clone.mem_violations G S).mpr ⟨hfour, Or.inr h⟩)⟩

/-- The sampling criterion allows arbitrary assignment of discarded vertices to selected
representatives, provided the cost estimate accounts for that assignment. -/
theorem select_clean_pullback (c : V → I) (G : Finset (Finset V))
    (hG : G ⊆ 𝒞.powersetCard           3)
    (map : Choice c → V → V) (hmap : ∀ r v, map r v ∈ selected r)
    (budget : ℝ)
    (hbudget : (∑ r : Choice c, (((G \ W390Clone.pull (map r) G).card : ℝ) +
      ((W390Clone.pull (map r) G \ G).card : ℝ))) <
      ((𝒜            (Choice c) : ℝ) -
        ((badChoices c (W390Clone.violations G)).card : ℝ)) * budget) :
    ∃ H : Finset (Finset V), H ⊆ 𝒞.powersetCard           3 ∧
      W390Structure.Clean H ∧
      ((G \ H).card : ℝ) + ((H \ G).card : ℝ) < budget := by
  classical
  let cost (r : Choice c) : ℝ := ((G \ W390Clone.pull (map r) G).card : ℝ) +
    ((W390Clone.pull (map r) G \ G).card : ℝ)
  obtain ⟨r, safe, cheap⟩ := exists_outside_with_cost_lt
    (badChoices c (W390Clone.violations G)) cost (fun _ => by dsimp [cost]; positivity)
    budget hbudget
  have clean := W390Clone.pull_clean (map r) G hG (selected r) (hmap r)
    ((clean_sample_iff c G r).mpr safe)
  have uniform := W390Clone.pull_uniform (map r) G
  exact ⟨_, uniform, (W390Clone.cleanOn_univ_iff _ uniform).mp clean, cheap⟩

/-- Conversion from an ordered triple error estimate to a fraction of unordered triples. -/
theorem ordered_error_to_edits (n edits : ℕ) (hn : 6 ≤ n) (η : ℝ) (hη : 0 ≤ η)
    (h : 6 * (edits : ℝ) ≤ (η / 2) * (n : ℝ)^3) :
    (edits : ℝ) ≤ η * (n.choose 3 : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  have hchoose : (m + 4) * ((m + 5) * ((m + 6) * 1)) = 6 * (m + 6).choose 3 :=
    Nat.descFactorial_eq_factorial_mul_choose (m + 6) 3
  have hr := congrArg (fun j : ℕ => (j : ℝ)) hchoose
  push_cast at hr h ⊢
  have hb : ((m : ℝ) + 6)^3 ≤ 12 * ((m + 6).choose 3 : ℝ) := by
    nlinarith only [hr, show 0 ≤ (m : ℝ)^3 by positivity,
      show 0 ≤ (m : ℝ)^2 by positivity, show 0 ≤ (m : ℝ) by positivity]
  nlinarith only [h, mul_le_mul_of_nonneg_left hb hη]

end W390Selection

end

section

namespace W390CleanRepair

open W390Representatives

/-- A bounded-size partition with small raw table error and sufficiently many
representatives per block yields the repair required by the registered removal statement. -/
theorem repair_of_balanced_table {n : ℕ} (hn : 6 ≤ n) (η : ℝ) (hη : 0 < η)
    (G : Finset (Finset (Fin n))) (hG : G ⊆ 𝒞.powersetCard           3)
    (hfree : ¬ G.ContainsCompleteHypergraph 3 4)
    {I : Type*} [Fintype I] [DecidableEq I] (c : Fin n → I)
    (s M : ℕ) (hs : 0 < s) (hmin : ∀ i, s ≤ 𝒜            (Fiber c i))
    (hmax : ∀ i, 𝒜            (Fiber c i) ≤ M) (table : I → I → I → ℝ)
    (hbad : 4 * ((W390.singleFour G).card : ℝ) < (s : ℝ)^4)
    (herror : 2 * originalTableError c (edgeValue G) table + 3 * (n : ℝ)^2 * (M : ℝ) <
      (η/4) * (n : ℝ)^3) :
    ∃ H : Finset (Finset (Fin n)), H ⊆ 𝒞.powersetCard           3 ∧
      ¬ H.ContainsCompleteHypergraph 3 4 ∧
      (∀ S : Finset (Fin n), S.card = 4 → (H.hypergraphInduce S).card ≠ 1) ∧
      (((G \ H).card : ℝ) + ((H \ G).card : ℝ)) ≤ η * (n.choose 3 : ℝ) := by
  classical
  let R : ℝ := 𝒜            (Choice c)
  let B : ℝ := (badChoices c (W390Clone.violations G)).card
  let T : ℝ := ((η / 2) * (n : ℝ)^3) / 6
  let f := fun (r : Choice c) (x : Fin n) => value r (c x)
  let cost := fun r : Choice c => ((G \ W390Clone.pull (f r) G).card : ℝ) +
    ((W390Clone.pull (f r) G \ G).card : ℝ)
  have hpos : ∀ i, 0 < 𝒜            (Fiber c i) := fun i => hs.trans_le (hmin i)
  have rpos : 0 < R := by
    change 0 < (𝒜            (Choice c) : ℝ)
    exact_mod_cast card_choice_pos c hpos
  have spos : (0 : ℝ) < s := by exact_mod_cast hs
  have sspos := pow_pos spos 4
  have bprob : B / R ≤ ((W390.singleFour G).card : ℝ) / (s : ℝ)^4 := by
    dsimp only [B, R]
    rw [W390Packing.violations_eq_singleFour G hG hfree]
    exact badChoices_probability_le c (W390.singleFour G)
      (fun _ h => (W390.mem_singleFour.mp h).1) s hs hmin
  have quarter : ((W390.singleFour G).card : ℝ) / (s : ℝ)^4 < 1/4 := by
    apply (div_lt_iff₀ sspos).mpr
    linarith only [hbad]
  have bsmall := (div_lt_iff₀ rpos).mp (bprob.trans_lt quarter)
  have good : R/2 ≤ R-B := by linarith only [bsmall, rpos]
  have mean : (∑ r : Choice c, cost r) / R ≤
      (2 * originalTableError c (edgeValue G) table + 3 * (n : ℝ)^2 * (M : ℝ)) / 6 := by
    simpa only [cost, f, R, 𝒯               , 𝔤           , 𝔅           , 𝔛             ,
      mul_assoc] using mean_edit_bound c hpos M hmax G hG table
  have smallmean : (∑ r : Choice c, cost r) / R < T/2 := by
    dsimp only [T]
    linarith only [mean, herror]
  have smalltotal := (div_lt_iff₀ rpos).mp smallmean
  have tnonneg : 0 ≤ T := by dsimp only [T]; positivity
  have budget : (∑ r : Choice c, cost r) < (R-B)*T := by
    calc
      _ < (T/2)*R := smalltotal
      _ = (R/2)*T := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right good tnonneg
  have selected_mem (r : Choice c) (v : Fin n) : f r v ∈ selected r :=
    𝒹                       (value r) (𝒥               (c v))
  obtain ⟨H, hH, clean, cheap⟩ := W390Selection.select_clean_pullback c G hG f selected_mem T budget
  refine ⟨H, hH, clean.1, clean.2, ?_⟩
  have ordered : 6 * (((G \ H).card + (H \ G).card : ℕ) : ℝ) ≤ (η/2) * (n : ℝ)^3 := by
    rw [𝓯           ]
    dsimp only [T] at cheap
    linarith only [cheap]
  simpa only [𝓯           ] using W390Selection.ordered_error_to_edits n
    ((G \ H).card + (H \ G).card) hn η hη.le ordered

end W390CleanRepair

end

section

/- Refining an arbitrary vertex coloring into occupied blocks of controlled size. -/

namespace W390Blocks

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

/-- Disjoint monochromatic blocks, all of the same prescribed size. -/
def Valid (c : V → I) (s : ℕ) (P : Finset (Finset V)) : Prop :=
  (∀ b ∈ P, b.card = s ∧ ∃ i, ∀ x ∈ b, c x = i) ∧
  ∀ b ∈ P, ∀ d ∈ P, b ≠ d → Disjoint b d

def remainder (P : Finset (Finset V)) : Finset V :=
  𝒞           \ P.biUnion id

theorem mem_remainder (P : Finset (Finset V)) (v : V) :
    v ∈ remainder P ↔ ∀ b ∈ P, v ∉ b := by
  simp [remainder]

omit [Fintype I] [DecidableEq V] [DecidableEq I] in
theorem exists_maximal (c : V → I) (s : ℕ) :
    ∃ P : Finset (Finset V), Valid c s P ∧ ∀ Q, Valid c s Q → Q.card ≤ P.card := by
  classical
  let fam := (𝒞           : Finset (Finset (Finset V))).filter (Valid c s)
  have empty : Valid c s ∅ := by simp [Valid]
  have hne : fam.Nonempty := ⟨∅, 𝒢.mpr                 ⟨𝒥               _, empty⟩⟩
  obtain ⟨P, hp, heq⟩ := 𝕏                        fam hne 𝓺          
  refine ⟨P, (𝒢.mp                 hp).2, ?_⟩
  intro Q hQ
  have hQmem : Q ∈ fam := 𝒢.mpr                 ⟨𝒥               _, hQ⟩
  have hbound := 𝕄             (f := 𝓺          ) hQmem
  omega

omit [Fintype I] in
/-- In a maximum family, fewer than s unassigned vertices have any one old color. -/
theorem remainder_color_lt (c : V → I) {s : ℕ} (hs : 0 < s) (P : Finset (Finset V))
    (hv : Valid c s P) (hm : ∀ Q, Valid c s Q → Q.card ≤ P.card) (i : I) :
    ((remainder P).filter (fun x => c x = i)).card < s := by
  classical
  by_contra! h
  obtain ⟨b, hb, hsize⟩ := 𝓻                            h
  have hdisj : ∀ d ∈ P, Disjoint b d := by
    intro d hd
    apply 𝓌.mpr                   
    intro x hx
    exact (mem_remainder P x).mp (𝒢.mp                 (hb hx)).1 d hd
  have hnew : b ∉ P := by
    intro hbp
    obtain ⟨x, hx⟩ := 𝓢.mp               (hsize.symm ▸ hs)
    exact 𝓌.mp                    (hdisj b hbp) hx hx
  have larger : Valid c s (insert b P) := by
    constructor
    · intro d hd
      rcases 𝓁.mp                 hd with rfl | inP
      · exact ⟨hsize, i, fun x hx => (𝒢.mp                 (hb hx)).2⟩
      · exact hv.1 d inP
    · intro d hd e he hde
      rcases 𝓁.mp                 hd with hdNew | hdOld
      · rcases 𝓁.mp                 he with heNew | heOld
        · exact (hde (hdNew.trans heNew.symm)).elim
        · simpa only [hdNew] using hdisj e heOld
      · rcases 𝓁.mp                 he with heNew | heOld
        · simpa only [heNew] using (hdisj d hdOld).symm
        · exact hv.2 d hdOld e heOld hde
  have impossible := hm _ larger
  rw [𝓥                            hnew] at impossible
  omega

theorem remainder_card_le (c : V → I) {s : ℕ} (hs : 0 < s) (P : Finset (Finset V))
    (hv : Valid c s P) (hm : ∀ Q, Valid c s Q → Q.card ≤ P.card) :
    (remainder P).card ≤ 𝒜            I * s := by
  classical
  have h := 𝓷                                 (s := remainder P)
    (t := (𝒞           : Finset I)) (f := c) (fun x _ => 𝒥               (c x))
  calc
    (remainder P).card = _ := h
    _ ≤ ∑ _i : I, s := 𝒦                 (fun i _ => (remainder_color_lt c hs P hv hm i).le)
    _ = _ := by simp

/-- Every unassigned vertex is sent to a single distinguished block. -/
noncomputable def label (P : Finset (Finset V)) (fallback : ↥P) (v : V) : ↥P := by
  classical
  exact if h : ∃ b : ↥P, v ∈ b.val then Classical.choose h else fallback

omit [Fintype V] [Fintype I] [DecidableEq I] in
private theorem label_of_mem {c : V → I} {s : ℕ} {P : Finset (Finset V)}
    (hv : Valid c s P) (fallback b : ↥P) {x : V} (hx : x ∈ b.val) :
    label P fallback x = b := by
  classical
  have h : ∃ d : ↥P, x ∈ d.val := ⟨b, hx⟩
  rw [label, dif_pos h]
  apply Subtype.ext
  by_contra ne
  exact 𝓌.mp                    (hv.2 _ (Classical.choose h).property b.val b.property ne)
    (Classical.choose_spec h) hx

omit [Fintype I] [DecidableEq I] in
theorem fiber_bounds {c : V → I} {s : ℕ} {P : Finset (Finset V)} (hv : Valid c s P)
    (fallback b : ↥P) :
    s ≤ 𝒜            (W390Representatives.Fiber (label P fallback) b) ∧
    𝒜            (W390Representatives.Fiber (label P fallback) b) ≤ s + (remainder P).card := by
  classical
  let A := (𝒞           : Finset V).filter (fun x => label P fallback x = b)
  have count : 𝒜            (W390Representatives.Fiber (label P fallback) b) = A.card := by
    simp [W390Representatives.Fiber, A, 𝔬                   ]
  have lower : b.val ⊆ A := by
    intro x hx
    exact 𝒢.mpr                 ⟨𝒥               x, label_of_mem hv fallback b hx⟩
  have upper : A ⊆ b.val ∪ remainder P := by
    intro x hx
    by_cases exc : x ∈ remainder P
    · exact 𝓬                      _ exc
    · have occupied : ∃ d ∈ P, x ∈ d := by
        by_contra! h
        exact exc ((mem_remainder P x).mpr h)
      obtain ⟨d, hd, hxd⟩ := occupied
      have hdlabel := label_of_mem hv fallback (⟨d, hd⟩ : ↥P) hxd
      have hblabel := (𝒢.mp                 hx).2
      have eq : d = b.val := congrArg Subtype.val (hdlabel.symm.trans hblabel)
      exact 𝓮                     _ (eq ▸ hxd)
  have card := (hv.1 b.val b.property).1
  rw [count, ← card]
  exact ⟨𝒸                   lower, (𝒸                   upper).trans (𝓑                    _ _)⟩

omit [Fintype I] [DecidableEq I] in
/-- Every vertex outside the bounded remainder still has its original color. -/
theorem original_color {c : V → I} {s : ℕ} {P : Finset (Finset V)} (hv : Valid c s P)
    (fallback : ↥P) :
    ∃ color : ↥P → I, ∀ x, x ∉ remainder P → color (label P fallback x) = c x := by
  classical
  choose color hcolor using fun b : ↥P => (hv.1 b.val b.property).2
  refine ⟨color, ?_⟩
  intro x hx
  have occupied : ∃ d ∈ P, x ∈ d := by
    by_contra! h
    exact hx ((mem_remainder P x).mpr h)
  obtain ⟨d, hd, hxd⟩ := occupied
  rw [label_of_mem hv fallback (⟨d, hd⟩ : ↥P) hxd]
  exact (hcolor _ x hxd).symm

/-- A uniformly positive lower bound on block size, bounded exceptional set, and a
matching upper bound on all occupied fibers. -/
theorem balanced_refinement (c : V → I) (s : ℕ) (hs : 0 < s)
    (hsparse : 𝒜            I * s < 𝒜            V) :
    ∃ (P : Finset (Finset V)) (f : V → ↥P) (color : ↥P → I) (E : Finset V),
      E.card ≤ 𝒜            I * s ∧ (∀ x, x ∉ E → color (f x) = c x) ∧
      ∀ b : ↥P, s ≤ 𝒜            (W390Representatives.Fiber f b) ∧
        𝒜            (W390Representatives.Fiber f b) ≤ s + 𝒜            I * s := by
  classical
  obtain ⟨P, hv, hm⟩ := exists_maximal c s
  have hE := remainder_card_le c hs P hv hm
  have hne : P.Nonempty := by
    by_contra hn
    rw [𝔹.mp                                hn] at hE
    simp [remainder] at hE
    omega
  obtain ⟨b, hb⟩ := hne
  let fallback : ↥P := ⟨b,hb⟩
  obtain ⟨color, hc⟩ := original_color hv fallback
  refine ⟨P, label P fallback, color, remainder P, hE, hc, ?_⟩
  intro d
  obtain ⟨lo, hi⟩ := fiber_bounds hv fallback d
  exact ⟨lo, hi.trans (𝓚                   hE _)⟩

end W390Blocks

end

section

/- Bounding the cost of a table when the vertex coloring changes on a small set. -/

namespace W390RefinedTable

open W390Representatives W390AnchorBlocks

variable {V I J : Type*} [Fintype V]

theorem prediction_change (c d : V → I) (T : I → I → I → Bool) (E : Finset V)
    (h : ∀ v, v ∉ E → d v = c v) :
    tripleError (fun a b z => T (c a) (c b) (c z)) (fun a b z => T (d a) (d b) (d z)) ≤
      3 * (𝒜            V)^2 * E.card := by
  classical
  let mark (x : V) : ℕ := if x ∈ E then 1 else 0
  have sumMark : (∑ v : V, mark v) = E.card := by
    unfold mark
    rw [← 𝒷                ]
    simp
  have point (a b z : V) : disagreement (T (c a) (c b) (c z)) (T (d a) (d b) (d z)) ≤
      mark a + mark b + mark z := by
    have small : disagreement (T (c a) (c b) (c z)) (T (d a) (d b) (d z)) ≤ 1 := by
      unfold disagreement
      split <;> decide
    by_cases ha : a ∈ E
    · simp only [mark, if_pos ha]; omega
    by_cases hb : b ∈ E
    · simp only [mark, if_pos hb]; omega
    by_cases hz : z ∈ E
    · simp only [mark, if_pos hz]; omega
    simp [h a ha, h b hb, h z hz, disagreement]
  calc
    _ ≤ ∑ a : V, ∑ b : V, ∑ z : V, (mark a + mark b + mark z) :=
      𝒦                 (fun a _ => 𝒦                 (fun b _ =>
        𝒦                 (fun z _ => point a b z)))
    _ = _ := by
      simp only [𝒳                     , 𝓀               , 𝒪               ,
        nsmul_eq_mul, ← 𝒻             , sumMark, 𝓦          ]
      ring

variable [DecidableEq V] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [Fintype V] in
private theorem absolute_error_as_bit (G : Finset (Finset V)) (a b z : V) (y : Bool) :
    |edgeValue G a b z - (y.toNat : ℝ)| =
      (disagreement (W390Quartets.color G a b z) y : ℝ) := by
  by_cases h : ({a,b,z} : Finset V) ∈ G <;> cases y <;>
    simp [edgeValue, W390Quartets.color, disagreement, h]

theorem tableError_le_tripleError (G : Finset (Finset V)) (c : V → I) (T : I → I → I → Bool) :
    originalTableError c (edgeValue G) (fun i j k => ((T i j k).toNat : ℝ)) ≤
      (tripleError (W390Quartets.color G) (fun a b z => T (c a) (c b) (c z)) : ℝ) := by
  classical
  let loss (t : LabelTriple V) : ℝ :=
    |edgeValue G t.1 t.2.1 t.2.2 - ((T (c t.1) (c t.2.1) (c t.2.2)).toNat : ℝ)|
  calc
    _ ≤ ∑ t : LabelTriple V, loss t := by
      apply 𝓅                                     (𝓐                    _ _)
      intro t _ _
      exact abs_nonneg _
    _ = _ := by
      simp only [LabelTriple, 𝓭                    , loss, absolute_error_as_bit,
        tripleError, 𝔡           ]

omit [Fintype I] [DecidableEq I] in
/-- Even if the new labels merge all exceptional vertices into one block, the
error penalty is at most three times their mass. -/
theorem refined_error (G : Finset (Finset V)) (c : V → I) (f : V → J) (old : J → I)
    (T : I → I → I → Bool) (E : Finset V) (h : ∀ v, v ∉ E → old (f v) = c v) :
    originalTableError f (edgeValue G)
        (fun i j k => ((T (old i) (old j) (old k)).toNat : ℝ)) ≤
      (tripleError (W390Quartets.color G) (fun a b z => T (c a) (c b) (c z)) : ℝ) +
      3 * (𝒜            V : ℝ)^2 * (E.card : ℝ) := by
  have change := prediction_change c (fun v => old (f v)) T E h
  have tri := triple_triangle (W390Quartets.color G) (fun a b z => T (c a) (c b) (c z))
    (fun a b z => T (old (f a)) (old (f b)) (old (f z)))
  have hnat := tri.trans (𝓚                   change _)
  apply (tableError_le_tripleError G f (fun i j k => T (old i) (old j) (old k))).trans
  exact_mod_cast hnat

end W390RefinedTable

end

section

namespace W390RemovalProof

open W390Representatives Filter

/-- Integer block sizes equivalent to a positive fixed proportion of the host. -/
theorem block_scale (K D n : ℕ) (hKD : K < D) (hn : 2*D ≤ n) :
    0 < n / D ∧ K * (n / D) < n ∧ (n/D)*D ≤ n ∧ n ≤ (2*D)*(n/D) := by
  have hD : 0 < D := by omega
  have hs : 0 < n/D := Nat.div_pos (by omega) hD
  have hmul := Nat.div_mul_le_self n D
  have hstrict := 𝓒                           hKD hs
  have hr := Nat.mod_lt n hD
  have hd := Nat.mod_add_div n D
  have hle := 𝒴                   D (show 1 ≤ n/D by omega)
  refine ⟨hs, ?_, hmul, ?_⟩
  · exact hstrict.trans_le (by simpa only [𝓹            D _] using hmul)
  · nlinarith only [hr, hd, hle]

private theorem few_relative_to_block (n D s b : ℕ) (hD : 0 < D) (hs : 0 < s)
    (hn : n ≤ (2*D)*s) (h : (b : ℝ) ≤
      (1 / (8*(2*(D:ℝ))^4)) * (n.choose 4 : ℝ)) :
    4*(b:ℝ) < (s:ℝ)^4 := by
  let A : ℝ := 2*(D:ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  have hc : (n.choose 4 : ℝ) ≤ (n:ℝ)^4 := by exact_mod_cast 𝓫                 n 4
  have hn' : (n : ℝ) ≤ A*(s:ℝ) := by dsimp [A]; exact_mod_cast hn
  have hpow := pow_le_pow_left₀ (show 0 ≤ (n:ℝ) by positivity) hn' 4
  have hp : 0 ≤ 1 / (8*A^4) := by positivity
  have hb : (b:ℝ) ≤ (s:ℝ)^4/8 := by
    calc
      (b:ℝ) ≤ (1/(8*A^4))*(n.choose 4 : ℝ) := h
      _ ≤ (1/(8*A^4))*(A*(s:ℝ))^4 := mul_le_mul_of_nonneg_left (hc.trans hpow) hp
      _ = _ := by rw [mul_pow]; field_simp [hA.ne']; ring
  have sp : 0 < (s:ℝ)^4 := by positivity
  linarith

/-- A uniformly bounded vertex table with arbitrarily small error yields the exact
registered induced-removal statement. -/
theorem removal_of_boundedApproximation (approx : W390Approximation.BoundedApproximation) :
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ G : Finset (Finset (Fin n)), G ⊆ 𝒞.powersetCard           3 →
      ¬ G.ContainsCompleteHypergraph 3 4 →
      ((W390.singleFour G).card : ℝ) ≤ δ * (n.choose 4 : ℝ) →
      ∃ H : Finset (Finset (Fin n)), H ⊆ 𝒞.powersetCard           3 ∧
        ¬ H.ContainsCompleteHypergraph 3 4 ∧
        (∀ S : Finset (Fin n), S.card = 4 → (H.hypergraphInduce S).card ≠ 1) ∧
        (((G \ H).card : ℝ) + ((H \ G).card : ℝ)) ≤ η * (n.choose 3 : ℝ) := by
  classical
  intro η hη
  obtain ⟨K, δ₀, hδ₀, N, approximate⟩ := approx (η/32) (by positivity)
  obtain ⟨A, hA⟩ := exists_nat_gt (8*(9*(K:ℝ)+3)/η)
  let D := A + K + 1
  have hKD : K < D := by dsimp [D]; omega
  have hD : 0 < D := by omega
  have hAD : (A:ℝ) ≤ (D:ℝ) := by exact_mod_cast (show A ≤ D by dsimp [D]; omega)
  have scale : 9*(K:ℝ)+3 < (η/8)*(D:ℝ) := by
    have q := (div_lt_iff₀ hη).mp hA
    nlinarith only [q, mul_le_mul_of_nonneg_left hAD hη.le]
  let δ₁ : ℝ := 1 / (8*(2*(D:ℝ))^4)
  have hδ₁ : 0 < δ₁ := by dsimp [δ₁]; positivity
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (2*D),
    eventually_ge_atTop 6] with n hnN hnD hn6
  intro G hG hfree hbad
  have nonneg : 0 ≤ (n.choose 4 : ℝ) := by positivity
  have h0 := hbad.trans (mul_le_mul_of_nonneg_right (min_le_left δ₀ δ₁) nonneg)
  have h1 := hbad.trans (mul_le_mul_of_nonneg_right (min_le_right δ₀ δ₁) nonneg)
  obtain ⟨c, T, ht⟩ := approximate n hnN G hG hfree h0
  let s := n/D
  obtain ⟨hs, hKs, hsD, hns⟩ := block_scale K D n hKD hnD
  have hcard : 𝒜            (Fin K)*s < 𝒜            (Fin n) := by simpa [s] using hKs
  obtain ⟨P, f, old, E, he, same, bounds⟩ := W390Blocks.balanced_refinement c s hs hcard
  simp only [𝒯               ] at he bounds
  let table := fun i j k : ↥P => ((T (old i) (old j) (old k)).toNat : ℝ)
  apply W390CleanRepair.repair_of_balanced_table hn6 η hη G hG hfree f s (s+K*s) hs
    (fun i => (bounds i).1) (fun i => (bounds i).2) table
  · exact few_relative_to_block n D s _ hD hs hns h1
  · have hr := W390RefinedTable.refined_error G c f old T E same
    simp only [𝒯               ] at hr
    have eR : (E.card:ℝ) ≤ (K:ℝ)*(s:ℝ) := by exact_mod_cast he
    have nR : (s:ℝ)*(D:ℝ) ≤ (n:ℝ) := by exact_mod_cast hsD
    have snon : 0 ≤ (s:ℝ) := by positivity
    have errscale : (9*(K:ℝ)+3)*(s:ℝ) ≤ (η/8)*(n:ℝ) := by
      calc
        _ ≤ ((η/8)*(D:ℝ))*(s:ℝ) := mul_le_mul_of_nonneg_right scale.le snon
        _ = (η/8)*((s:ℝ)*(D:ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left nR (by positivity)
    have eCost := mul_le_mul_of_nonneg_left eR (show 0 ≤ 3*(n:ℝ)^2 by positivity)
    have fixed := mul_le_mul_of_nonneg_left errscale (show 0 ≤ (n:ℝ)^2 by positivity)
    have strict : 0 < η*(n:ℝ)^3 := by positivity
    dsimp only [table]
    push_cast
    nlinarith only [hr, ht, eCost, fixed, strict]

end W390RemovalProof

end

section

namespace W390Canonical

open Filter

/-- Simultaneous induced removal for tetrahedra and four-sets with one edge.
The edit distance counts both deleted and inserted triples. -/
theorem simultaneous_induced_removal :
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ G : Finset (Finset (Fin n)), G ⊆ 𝒞.powersetCard           3 →
      ¬ G.ContainsCompleteHypergraph 3 4 →
      ((((𝒞           : Finset (Fin n)).powersetCard 4).filter
        (fun S => (G.hypergraphInduce S).card = 1)).card : ℝ) ≤ δ * (n.choose 4 : ℝ) →
      ∃ H : Finset (Finset (Fin n)), H ⊆ 𝒞.powersetCard           3 ∧
        ¬ H.ContainsCompleteHypergraph 3 4 ∧
        (∀ S : Finset (Fin n), S.card = 4 → (H.hypergraphInduce S).card ≠ 1) ∧
        (((G \ H).card : ℝ) + ((H \ G).card : ℝ)) ≤ η * (n.choose 3 : ℝ) :=
  W390RemovalProof.removal_of_boundedApproximation W390Approximation.bounded_approximation

end W390Canonical

end

theorem OMA.solution : OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1.H2 :=
  W390Canonical.simultaneous_induced_removal
