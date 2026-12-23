import OMAReductions.R_opg_coloring_random_subgraphs_R2
import Mathlib

/-!
# Half-edge sampling on graphs of polynomial maximum degree

Write k for the chromatic number and d for 60 times its integer base-two logarithm.
A d-critical vertex set is a minimal induced subgraph requiring more than d colors.
Count the critical sets containing a fixed vertex by closed walks rooted there.
When the maximum degree is at most k squared, the sum over those sets of the
probabilities that quarter-edge sampling misses every internal edge is at most one third.

Sample edges with probability one quarter and independently mask vertices with
probability one third. Condition on the mask meeting every fully erased critical
set. On the support of this joint law, each color class of the sampled graph
restricted to the unmasked vertices splits into at most d host color classes.

Both marginal densities of the conditioned law decrease with inclusion, relative
to the respective uniform powerset laws. For the edge marginal, forcing one
endpoint into the mask compensates for removing an edge. For the mask marginal,
the rooted bound controls the obstruction cost of unmasking one vertex. The
four functions theorem transfers the pointwise coloring comparison to the two
uniform averages. Complementary vertex sets together need at least k colors,
so the uniform edge average is at least k divided by 2d.
-/

open private OMA.R_opg_coloring_random_subgraphs_R2.inside
  OMA.R_opg_coloring_random_subgraphs_R2.Critical
  OMA.R_opg_coloring_random_subgraphs_R2.witnesses
  OMA.R_opg_coloring_random_subgraphs_R2.witness_edge_ge
  OMA.R_opg_coloring_random_subgraphs_R2.witness_connected
  OMA.R_opg_coloring_random_subgraphs_R2.closed_spanning_walk
  OMA.R_opg_coloring_random_subgraphs_R2.closed_walk_card_le
  OMA.R_opg_coloring_random_subgraphs_R2.geometric_bound
  from OMAReductions.R_opg_coloring_random_subgraphs_R2

namespace OMA.ColoringHalfRooted
open SimpleGraph Finset R_opg_coloring_random_subgraphs_R2

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem rooted_sets_card_le (v : V) (D s : ℕ) (hD : ∀ v, G.degree v ≤ D)
    (F : Finset (Finset V))
    (hF : ∀ W ∈ F, v ∈ W ∧ W.card = s ∧ (G.induce (W : Set V)).Connected) :
    F.card ≤ D ^ (2 * (s - 1)) := by
  classical
  let l := 2*(s-1)
  let Walks := {p : G.Walk v v // p.length = l}
  have h (W : F) : ∃ p : Walks, p.val.support.toFinset = W.val := by
    obtain ⟨hv,hs,hconn⟩ := hF W.val W.property
    obtain ⟨p,hp,hl⟩ := OMA.R_opg_coloring_random_subgraphs_R2.closed_spanning_walk hconn ⟨v,hv⟩
    let e := Embedding.induce (G := G) (W.val : Set V)
    refine ⟨⟨p.map e.toHom, ?_⟩, ?_⟩
    · exact (p.length_map e.toHom).trans (hl.trans (by simp [l,hs]))
    · change (p.map e.toHom).support.toFinset = W.val
      ext x
      rw [List.mem_toFinset, show (p.map e.toHom).support = p.support.map e.toHom from
        p.support_map e.toHom, List.mem_map]
      constructor
      · rintro ⟨y,_,rfl⟩
        exact y.property
      · intro hx
        refine ⟨⟨x,hx⟩,?_,rfl⟩
        rw [← List.mem_toFinset, hp]
        exact mem_univ _
  choose code hcode using h
  have hinj : Function.Injective code := by
    intro A B hab
    apply Subtype.ext
    exact (hcode A).symm.trans ((congrArg (fun p : Walks => p.val.support.toFinset) hab).trans (hcode B))
  have hcount := Fintype.card_le_of_injective code hinj
  change Fintype.card F ≤ Fintype.card (↥{p : G.Walk v v | p.length = l}) at hcount
  rw [Fintype.card_coe, card_set_walk_length_eq] at hcount
  exact hcount.trans (OMA.R_opg_coloring_random_subgraphs_R2.closed_walk_card_le G D hD l v v)

theorem rooted_witness_mass (v : V) (D r : ℕ) (hD : 0 < D) (hdeg : ∀ v, G.degree v ≤ D)
    (hr : D^2 * 4 ≤ 2^r) :
    (∑ W ∈ (OMA.R_opg_coloring_random_subgraphs_R2.witnesses G (2*(3*r))).filter (fun W => v ∈ W),
      (3/4 : ℝ) ^ (OMA.R_opg_coloring_random_subgraphs_R2.inside G W).card) ≤ 1/3 := by
  classical
  let F := (OMA.R_opg_coloring_random_subgraphs_R2.witnesses G (2*(3*r))).filter (fun W => v ∈ W)
  let n := Fintype.card V
  let group (j : ℕ) := F.filter fun W => W.card-1 = j
  have hmem (W : Finset V) (hW : W ∈ F) : OMA.R_opg_coloring_random_subgraphs_R2.Critical G (2*(3*r)) W ∧ v ∈ W := by
    simpa [F,OMA.R_opg_coloring_random_subgraphs_R2.witnesses] using hW
  have hf (W : Finset V) (hW : W ∈ F) : W.card-1 ∈ range n := by
    have hp := card_pos.mpr ⟨v, (hmem W hW).2⟩
    have hn := card_le_univ W
    exact mem_range.mpr (by dsimp [n]; omega)
  have hblock (j : ℕ) :
      (∑ W ∈ group j, (3/4 : ℝ) ^ (OMA.R_opg_coloring_random_subgraphs_R2.inside G W).card) ≤ (4 : ℝ)⁻¹ ^ (j+1) := by
    let s := j+1
    have hW (W : Finset V) (hw : W ∈ group j) :
        OMA.R_opg_coloring_random_subgraphs_R2.Critical G (2*(3*r)) W ∧ v ∈ W ∧ W.card = s := by
      obtain ⟨hm,hj⟩ := mem_filter.mp hw
      obtain ⟨hc,hv⟩ := hmem W hm
      have hp := card_pos.mpr ⟨v,hv⟩
      exact ⟨hc,hv,by dsimp [s]; omega⟩
    have hc : (group j).card ≤ D^(2*s) :=
      (rooted_sets_card_le G v D s hdeg (group j) (fun W h => ⟨(hW W h).2.1,
        (hW W h).2.2, OMA.R_opg_coloring_random_subgraphs_R2.witness_connected G (hW W h).1⟩)).trans
        (Nat.pow_le_pow_right hD (by omega))
    have hcount : (group j).card * 4^s ≤ 2^(r*s) := calc
      _ ≤ D^(2*s) * 4^s := Nat.mul_le_mul_right _ hc
      _ = (D^2*4)^s := by rw [pow_mul, mul_pow]
      _ ≤ (2^r)^s := Nat.pow_le_pow_left hr _
      _ = _ := by rw [pow_mul]
    calc
      _ ≤ ∑ _ ∈ group j, (2 : ℝ)⁻¹ ^ (r*s) := by
        apply sum_le_sum
        intro W hw
        have he := OMA.R_opg_coloring_random_subgraphs_R2.witness_edge_ge G (hW W hw).1
        rw [(hW W hw).2.2, Nat.mul_assoc] at he
        calc
          _ ≤ (3/4 : ℝ)^(3*(r*s)) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) he
          _ = ((3/4 : ℝ)^3)^(r*s) := by rw [pow_mul]
          _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul, inv_pow]
        rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact_mod_cast hcount
  change (∑ W ∈ F, _) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hf]
  exact (Finset.sum_le_sum fun j _ => hblock j).trans (OMA.R_opg_coloring_random_subgraphs_R2.geometric_bound n)

theorem rooted_witness_mass_chromatic (v : V) (hχ : 2 ≤ G.chromaticNumber.toNat)
    (hdeg : ∀ v, G.degree v ≤ G.chromaticNumber.toNat ^ 2) :
    (∑ W ∈ (OMA.R_opg_coloring_random_subgraphs_R2.witnesses G (60 * Nat.log 2 G.chromaticNumber.toNat)).filter (fun W => v ∈ W),
      (3/4 : ℝ) ^ (OMA.R_opg_coloring_random_subgraphs_R2.inside G W).card) ≤ 1/3 := by
  let x := G.chromaticNumber.toNat
  let k := Nat.log 2 x
  have hk : 0 < k := Nat.log_pos (by decide) hχ
  have hx : 0 < x := by dsimp [x]; omega
  have hxp : x ≤ 2^(2*k) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hn : (x^2)^2 * 4 ≤ 2^(10*k) := calc
    _ ≤ ((2^(2*k))^2)^2 * 4 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left hxp _) _)
    _ = 2^(8*k+2) := by rw [← pow_mul, ← pow_mul, show (4 : ℕ) = 2^2 by decide, ← pow_add]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have h := rooted_witness_mass G v (x^2) (10*k) (pow_pos hx _) hdeg hn
  rwa [show 2*(3*(10*k)) = 60*k by ring] at h

end OMA.ColoringHalfRooted

namespace OMA.ColoringHalfMask

open SimpleGraph Finset
open scoped Sym2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The surviving host after removing the vertices in the mask. -/
noncomputable def siteChi (G : SimpleGraph V) (X : Finset V) : ℝ :=
  (G.induce {v | v ∉ X}).chromaticNumber.toNat

private lemma chr_nat_mono_hom {A B : Type*} [Fintype B] {J : SimpleGraph A} {K : SimpleGraph B}
    (f : J →g K) : J.chromaticNumber.toNat ≤ K.chromaticNumber.toNat :=
  ENat.toNat_le_toNat (chromaticNumber_mono_of_hom f) (K.chromaticNumber_le_card.trans_lt (by simp)).ne

private lemma chr_nat_le_of_colorable {A : Type*} (J : SimpleGraph A) {k : ℕ} (h : J.Colorable k) :
    J.chromaticNumber.toNat ≤ k := by
  simpa using ENat.toNat_le_toNat h.chromaticNumber_le (by simp)

/-- Masking more vertices only decreases the surviving chromatic number. -/
theorem siteChi_antitone (G : SimpleGraph V) : Antitone (siteChi G) := by
  classical
  intro X Y hXY
  let f : G.induce {v | v ∉ Y} →g G.induce {v | v ∉ X} :=
    ⟨fun v => ⟨v.val, fun hv => v.property (hXY hv)⟩, fun h => h⟩
  unfold siteChi
  exact_mod_cast chr_nat_mono_hom f

/-- Giving complementary induced subgraphs disjoint color palettes colors the whole graph. -/
theorem chromaticNumber_le_siteChi_add (G : SimpleGraph V) (X : Finset V) :
    (G.chromaticNumber.toNat : ℝ) ≤ siteChi G X + siteChi G Xᶜ := by
  classical
  let J := G.induce {v | v ∉ X}
  let K := G.induce {v | v ∉ Xᶜ}
  let q := J.chromaticNumber.toNat
  let r := K.chromaticNumber.toNat
  let A : J.Coloring (Fin q) := J.colorable_chromaticNumber_of_fintype.some
  let B : K.Coloring (Fin r) := K.colorable_chromaticNumber_of_fintype.some
  let f (v : V) : Fin q ⊕ Fin r :=
    if h : v ∈ X then Sum.inr (B ⟨v, by simpa using h⟩) else Sum.inl (A ⟨v,h⟩)
  have hproper : ∀ {u v}, G.Adj u v → f u ≠ f v := by
    intro u v huv
    by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
    · simpa [f, hu, hv] using B.valid (v := ⟨u, by simpa using hu⟩)
        (w := ⟨v, by simpa using hv⟩) huv
    · simp [f, hu, hv]
    · simp [f, hu, hv]
    · simpa [f, hu, hv] using A.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) huv
  have ht := chr_nat_le_of_colorable G (Coloring.mk f hproper).colorable
  simp only [Fintype.card_sum, Fintype.card_fin] at ht
  unfold siteChi
  exact_mod_cast ht

/-- A uniformly sampled half of the vertices has expected chromatic number at least half of
that of the host. -/
theorem half_le_mean_siteChi (G : SimpleGraph V) :
    (G.chromaticNumber.toNat : ℝ) / 2 ≤ (∑ X : Finset V, siteChi G X) / 2 ^ Fintype.card V := by
  classical
  have he : (∑ X : Finset V, siteChi G Xᶜ) = ∑ X : Finset V, siteChi G X :=
    Equiv.sum_comp (⟨Compl.compl, Compl.compl, compl_compl, compl_compl⟩ : Finset V ≃ Finset V) _
  have hs : ∑ _X : Finset V, (G.chromaticNumber.toNat : ℝ) ≤
      ∑ X : Finset V, (siteChi G X + siteChi G Xᶜ) :=
    sum_le_sum fun X _ => chromaticNumber_le_siteChi_add G X
  simp only [sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, sum_add_distrib, he] at hs
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith


open private inside
  witnesses
  pick_witness
  inside_disjoint_of_colorClass
  from OMAReductions.R_opg_coloring_random_subgraphs_R2
open OMA.R_opg_coloring_random_subgraphs_R2

/-- Refine a sampled coloring on the surviving vertices.  A surviving color class needing
more than `d` host colors would contain an erased critical witness disjoint from the mask. -/
theorem siteChi_le_of_good (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : d ≠ 0)
    (X : Finset V) (S : Finset (Sym2 V))
    (hgood : ∀ W ∈ witnesses G d, Disjoint W X → ¬ Disjoint S (inside G W)) :
    siteChi G X ≤ (d : ℝ) * ((fromEdgeSet (S : Set (Sym2 V))).chromaticNumber.toNat : ℝ) := by
  classical
  let J := G.induce {v | v ∉ X}
  let H := fromEdgeSet (S : Set (Sym2 V))
  let q := H.chromaticNumber.toNat
  obtain ⟨C⟩ : H.Colorable q := H.colorable_chromaticNumber_of_fintype
  let classes (i : Fin q) := Xᶜ.filter fun v => C v = i
  have hl (i : Fin q) : (G.induce (classes i : Set V)).Colorable d := by
    by_contra hn
    obtain ⟨W, hW, hsub⟩ := pick_witness G d (classes i) hn
    apply hgood W hW
    · exact Finset.disjoint_left.mpr fun v hv => mem_compl.mp (mem_filter.mp (hsub hv)).1
    · exact inside_disjoint_of_colorClass G q C i (fun v hv => (mem_filter.mp (hsub hv)).2)
  let A (i : Fin q) : (G.induce (classes i : Set V)).Coloring (Fin d) := (hl i).some
  let colorAt (i : Fin q) (v : V) : Fin d :=
    if h : v ∈ classes i then A i ⟨v,h⟩ else ⟨0,Nat.pos_of_ne_zero hd⟩
  let f (v : {v : V | v ∉ X}) : Fin q × Fin d := (C v.val, colorAt (C v.val) v.val)
  have hproper : ∀ {u v}, J.Adj u v → f u ≠ f v := by
    intro u v huv heq
    have hCv : C u.val = C v.val := congrArg Prod.fst heq
    have hev := congrArg Prod.snd heq
    have hu : u.val ∈ classes (C v.val) := mem_filter.mpr ⟨mem_compl.mpr u.property, hCv⟩
    have hv : v.val ∈ classes (C v.val) := mem_filter.mpr ⟨mem_compl.mpr v.property, rfl⟩
    apply (A (C v.val)).valid (v := ⟨u.val,hu⟩) (w := ⟨v.val,hv⟩) huv
    have hev' : colorAt (C v.val) u.val = colorAt (C v.val) v.val := by simpa only [f, hCv] using hev
    simpa only [colorAt, dif_pos hu, dif_pos hv] using hev'
  have ht := chr_nat_le_of_colorable J (Coloring.mk f hproper).colorable
  simp only [Fintype.card_prod, Fintype.card_fin] at ht
  rw [mul_comm]
  unfold siteChi
  exact_mod_cast ht

/-- Convert the base-two logarithmic count of host colors to the strict natural-log bound. -/
theorem strict_log_bound {n : ℕ} {a : ℝ} (hn : 2 ≤ n)
    (h : (n : ℝ) / 2 ≤ (60 * Nat.log 2 n : ℕ) * a) :
    (Real.log 2 / 240) * (n : ℝ) / Real.log (n : ℝ) < a := by
  have hn' : 0 < n := by omega
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn'
  have hb : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hk : 0 < (Nat.log 2 n : ℝ) := by exact_mod_cast Nat.log_pos (by decide : 1 < 2) hn
  have hkn : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hn'.ne')
  push_cast at h
  have ha : 0 ≤ a := by
    by_contra! hna
    have hz := mul_neg_of_pos_of_neg (mul_pos (by norm_num : (0:ℝ)<60) hk) hna
    linarith
  have h1 := mul_le_mul_of_nonneg_right h hb.le
  have h2 := mul_le_mul_of_nonneg_right hkn ha
  rw [div_lt_iff₀ hlog]
  nlinarith only [h1, h2, mul_pos hp hb]

end OMA.ColoringHalfMask

namespace ColorR2H2Joint

open Finset

variable {α V E : Type*}

noncomputable def bit (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

theorem bit_nonneg (P : Prop) : 0 ≤ bit P := by
  classical
  unfold bit
  split <;> norm_num

theorem bit_mono {P Q : Prop} (h : P → Q) : bit P ≤ bit Q := by
  classical
  by_cases hP : P <;> by_cases hQ : Q <;> simp_all [bit]

noncomputable def mass (b : ℝ) (U : Finset α) (f : Finset α → ℝ) : ℝ :=
  ∑ S ∈ U.powerset, b ^ (U.card - S.card) * f S

theorem mass_mono {b : ℝ} (hb : 0 ≤ b) {U : Finset α} {f g : Finset α → ℝ}
    (h : ∀ S ⊆ U, f S ≤ g S) : mass b U f ≤ mass b U g := by
  apply sum_le_sum
  exact fun S hS => mul_le_mul_of_nonneg_left (h S (mem_powerset.mp hS)) (pow_nonneg hb _)

theorem mass_nonneg {b : ℝ} (hb : 0 ≤ b) {U : Finset α} {f : Finset α → ℝ}
    (h : ∀ S, 0 ≤ f S) : 0 ≤ mass b U f := by
  exact sum_nonneg fun S _ => mul_nonneg (pow_nonneg hb _) (h S)

theorem mass_insert [DecidableEq α] (b : ℝ) {v : α} {U : Finset α} (hv : v ∉ U)
    (f : Finset α → ℝ) : mass b (insert v U) f =
      b * mass b U f + mass b U (fun S => f (insert v S)) := by
  unfold mass
  rw [sum_powerset_insert hv, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro S hS
    have hc := card_le_card (mem_powerset.mp hS)
    rw [card_insert_of_notMem hv, show U.card + 1 - S.card = U.card - S.card + 1 by omega,
      pow_succ]
    ring
  · apply sum_congr rfl
    intro S hS
    have hs : v ∉ S := fun h => hv (mem_powerset.mp hS h)
    simp only [card_insert_of_notMem hv, card_insert_of_notMem hs, Nat.add_sub_add_right]

theorem force_total_le [DecidableEq α] (U : Finset α) {v : α} (hv : v ∈ U)
    (f g : Finset α → ℝ) (hg : ∀ S, 0 ≤ g S)
    (h : ∀ S, f S ≤ g (insert v S)) : mass 2 U f ≤ 3 * mass 2 U g := by
  let T := U.erase v
  have hT : v ∉ T := notMem_erase _ _
  have he : insert v T = U := insert_erase hv
  rw [← he, mass_insert 2 hT, mass_insert 2 hT]
  have h1 : mass 2 T f ≤ mass 2 T (fun S => g (insert v S)) := mass_mono (by norm_num) (fun S _ => h S)
  have h2 : mass 2 T (fun S => f (insert v S)) ≤ mass 2 T (fun S => g (insert v S)) :=
    mass_mono (by norm_num) (fun S _ => by simpa using h (insert v S))
  have h3 := mass_nonneg (U := T) (b := 2) (by norm_num) hg
  linarith

def Good (family : Finset (Finset V)) (inside : Finset V → Finset E)
    (H : Finset E) (X : Finset V) : Prop :=
  ∀ W ∈ family, Disjoint W X → ¬ Disjoint (inside W) H

theorem good_mono {family : Finset (Finset V)} {inside : Finset V → Finset E}
    {H K : Finset E} {X Y : Finset V} (hHK : H ⊆ K) (hXY : X ⊆ Y) :
    Good family inside H X → Good family inside K Y := by
  intro hg W hw hd hmiss
  exact hg W hw (hd.mono_right hXY) (hmiss.mono_right hHK)

theorem edge_total_le [DecidableEq E] [DecidableEq V] (family : Finset (Finset V))
    (inside : Finset V → Finset E) (H : Finset E) (U : Finset V) (e : E) (v : V)
    (hv : v ∈ U) (hend : ∀ W ∈ family, e ∈ inside W → v ∈ W) :
    mass 2 U (fun X => bit (Good family inside (insert e H) X)) ≤
      3 * mass 2 U (fun X => bit (Good family inside H X)) := by
  apply force_total_le U hv _ _ (fun _ => bit_nonneg _)
  intro X
  apply bit_mono
  intro hg W hw hdis hmiss
  apply hg W hw (hdis.mono_right (subset_insert _ _))
  rw [Finset.disjoint_left] at hmiss ⊢
  intro t ht ht'
  rcases mem_insert.mp ht' with he | hh
  · subst t
    exact (Finset.disjoint_left.mp hdis) (hend W hw ht) (mem_insert_self _ _)
  · exact hmiss ht hh


theorem site_total_le [DecidableEq V] (family : Finset (Finset V))
    (inside : Finset V → Finset E) (U : Finset E) (X : Finset V) (v : V)
    (hw : ∀ W ∈ family.filter (v ∈ ·), mass 3 U
      (fun H => bit (Good family inside H (insert v X) ∧ Disjoint (inside W) H)) ≤
        (3/4 : ℝ)^(inside W).card * mass 3 U (fun H => bit (Good family inside H (insert v X))))
    (hsmall : (∑ W ∈ family.filter (v ∈ ·), (3/4 : ℝ)^(inside W).card) ≤ 1/2) :
    mass 3 U (fun H => bit (Good family inside H (insert v X))) ≤
      2 * mass 3 U (fun H => bit (Good family inside H X)) := by
  classical
  let K := family.filter (v ∈ ·)
  let P := fun H => Good family inside H (insert v X)
  let Q := fun H => Good family inside H X
  let f := fun W H => bit (P H ∧ Disjoint (inside W) H)
  have point (H : Finset E) :
      bit (P H) ≤ bit (Q H) + ∑ W ∈ K, f W H := by
    by_cases hP : P H
    · by_cases hQ : Q H
      · have z : 0 ≤ ∑ W ∈ K, f W H := sum_nonneg fun _ _ => bit_nonneg _
        simp [bit, hQ, hP, z]
      · obtain ⟨W, hW, hd, hm⟩ : ∃ W ∈ family, Disjoint W X ∧ Disjoint (inside W) H := by
          have hcontra := hQ
          simp only [Q, Good, not_forall, not_not] at hcontra
          obtain ⟨w, hw, hdx, hdh⟩ := hcontra
          exact ⟨w, hw, hdx, hdh⟩
        have hv : v ∈ W := by
          by_contra hn
          apply hP W hW _ hm
          exact Finset.disjoint_left.mpr fun x hx hx' => (mem_insert.mp hx').elim
            (fun he => hn (he ▸ hx)) (fun hh => Finset.disjoint_left.mp hd hx hh)
        have hk : W ∈ K := mem_filter.mpr ⟨hW,hv⟩
        have hle := single_le_sum (f := fun w => f w H) (fun _ _ => bit_nonneg _) hk
        simpa [f, bit, hQ, hP, hm] using hle
    · exact (by simp [bit, hP] : bit (P H) = 0) ▸
        add_nonneg (bit_nonneg _) (sum_nonneg fun _ _ => bit_nonneg _)
  have hm := mass_mono (U := U) (b := 3) (by norm_num) (fun H _ => point H)
  have hdist : mass 3 U (fun H => bit (Q H) + ∑ W ∈ K, f W H) =
      mass 3 U (fun H => bit (Q H)) + ∑ W ∈ K, mass 3 U (f W) := by
    unfold mass
    simp_rw [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    rw [sum_comm]
  rw [hdist] at hm
  have hsum : (∑ W ∈ K, mass 3 U (f W)) ≤
      (∑ W ∈ K, (3/4 : ℝ)^(inside W).card) * mass 3 U (fun H => bit (P H)) := by
    rw [Finset.sum_mul]
    exact sum_le_sum fun W hW => hw W hW
  have hpos := mass_nonneg (U := U) (b := 3) (by norm_num) (fun H => bit_nonneg (P H))
  have hh := mul_le_mul_of_nonneg_right hsmall hpos
  change mass 3 U (fun H => bit (P H)) ≤ 2 * mass 3 U (fun H => bit (Q H))
  change (∑ W ∈ K, _) * _ ≤ _ at hh
  linarith

/-- A bounded single-coordinate odds ratio makes the tilted density decrease on the Boolean cube. -/
theorem tilt_antitone [DecidableEq α] {b : ℝ} (hb : 0 ≤ b) (U : Finset α) (f : Finset α → ℝ)
    (h : ∀ x ∈ U, ∀ S ⊆ U, x ∉ S → f (insert x S) ≤ b * f S)
    {S T : Finset α} (hST : S ⊆ T) (hTU : T ⊆ U) :
    b ^ (U.card-T.card) * f T ≤ b ^ (U.card-S.card) * f S := by
  classical
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | h n ih =>
    by_cases eq : S = T
    · simp [eq, ← hn]
    · obtain ⟨x, hxT, hxS⟩ : ∃ x ∈ T, x ∉ S := by
        by_contra! ho
        exact eq (Subset.antisymm hST ho)
      have hs : S ⊆ T.erase x := fun y hy => mem_erase.mpr
        ⟨fun he => hxS (he ▸ hy), hST hy⟩
      have hcard := card_erase_add_one hxT
      have hlt : (T.erase x).card < n := by omega
      have hi := ih _ hlt hs ((erase_subset ..).trans hTU) rfl
      have hstep := h x (hTU hxT) (T.erase x) ((erase_subset ..).trans hTU) (notMem_erase _ _)
      rw [insert_erase hxT] at hstep
      have hcount := card_le_card hTU
      have hpow : U.card - (T.erase x).card = U.card - T.card + 1 := by omega
      apply le_trans _ hi
      rw [hpow, pow_succ, mul_assoc]
      simpa only [← hn] using mul_le_mul_of_nonneg_left hstep (pow_nonneg hb (U.card-T.card))


noncomputable def jointWeight (U : Finset E) (B : Finset V)
    (family : Finset (Finset V)) (inside : Finset V → Finset E) (H : Finset E) (X : Finset V) : ℝ :=
  (3 : ℝ)^(U.card-H.card) * ((2 : ℝ)^(B.card-X.card) * bit (Good family inside H X))

theorem jointWeight_nonneg (U : Finset E) (B : Finset V)
    (family : Finset (Finset V)) (inside : Finset V → Finset E) (H : Finset E) (X : Finset V) :
    0 ≤ jointWeight U B family inside H X :=
  mul_nonneg (by positivity) (mul_nonneg (by positivity) (bit_nonneg _))

theorem jointWeight_support (U : Finset E) (B : Finset V)
    (family : Finset (Finset V)) (inside : Finset V → Finset E) (H : Finset E) (X : Finset V)
    (h : 0 < jointWeight U B family inside H X) : Good family inside H X := by
  by_contra hn
  simp [jointWeight, bit, hn] at h

theorem joint_row (U : Finset E) (B : Finset V)
    (family : Finset (Finset V)) (inside : Finset V → Finset E) (H : Finset E) :
    ∑ X ∈ B.powerset, jointWeight U B family inside H X =
    (3 : ℝ)^(U.card-H.card) * mass 2 B (fun X => bit (Good family inside H X)) := by
  simp only [mass, mul_sum, jointWeight]

theorem joint_col (U : Finset E) (B : Finset V)
    (family : Finset (Finset V)) (inside : Finset V → Finset E) (X : Finset V) :
    ∑ H ∈ U.powerset, jointWeight U B family inside H X =
    (2 : ℝ)^(B.card-X.card) * mass 3 U (fun H => bit (Good family inside H X)) := by
  simp only [mass, mul_sum, jointWeight]
  apply sum_congr rfl
  intro S _
  ring

theorem joint_row_antitone [DecidableEq V] [DecidableEq E] (U : Finset E) (B : Finset V)
    (family : Finset (Finset V)) (inside : Finset V → Finset E)
    (hend : ∀ e ∈ U, ∃ v ∈ B, ∀ W ∈ family, e ∈ inside W → v ∈ W)
    {S T : Finset E} (hST : S ⊆ T) (hTU : T ⊆ U) :
    ∑ X ∈ B.powerset, jointWeight U B family inside T X ≤
    ∑ X ∈ B.powerset, jointWeight U B family inside S X := by
  rw [joint_row, joint_row]
  apply tilt_antitone (by norm_num) U _ _ hST hTU
  intro e hE H _ _
  obtain ⟨v,hv,he⟩ := hend e hE
  exact edge_total_le family inside H B e v hv he

theorem joint_col_antitone [DecidableEq V] (U : Finset E) (B : Finset V)
    (family : Finset (Finset V)) (inside : Finset V → Finset E)
    (hstep : ∀ v ∈ B, ∀ X ⊆ B, v ∉ X →
      mass 3 U (fun H => bit (Good family inside H (insert v X))) ≤
      2 * mass 3 U (fun H => bit (Good family inside H X)))
    {X Y : Finset V} (hXY : X ⊆ Y) (hYB : Y ⊆ B) :
    ∑ H ∈ U.powerset, jointWeight U B family inside H Y ≤
    ∑ H ∈ U.powerset, jointWeight U B family inside H X := by
  rw [joint_col, joint_col]
  exact tilt_antitone (b := 2) (by norm_num) B (fun X => mass 3 U (fun H => bit (Good family inside H X))) hstep hXY hYB

theorem joint_pos (U : Finset E) (B : Finset V) (family : Finset (Finset V))
    (inside : Finset V → Finset E) (hg : Good family inside U B) :
    0 < ∑ H ∈ U.powerset, ∑ X ∈ B.powerset, jointWeight U B family inside H X := by
  have hs : jointWeight U B family inside U B = 1 := by simp [jointWeight, bit, hg]
  have h1 : jointWeight U B family inside U B ≤
      ∑ X ∈ B.powerset, jointWeight U B family inside U X :=
    single_le_sum (f := fun X => jointWeight U B family inside U X)
      (fun _ _ => jointWeight_nonneg ..) (mem_powerset.mpr (Subset.rfl : B ⊆ B))
  have h2 : (∑ X ∈ B.powerset, jointWeight U B family inside U X) ≤
      ∑ H ∈ U.powerset, ∑ X ∈ B.powerset, jointWeight U B family inside H X :=
    single_le_sum (f := fun H => ∑ X ∈ B.powerset, jointWeight U B family inside H X)
      (fun _ _ => sum_nonneg (fun _ _ => jointWeight_nonneg ..)) (mem_powerset.mpr (Subset.rfl : U ⊆ U))
  exact lt_of_lt_of_le (by rw [hs]; norm_num) (h1.trans h2)

end ColorR2H2Joint
namespace ColorR2H2Joint

open Finset

theorem mass_avoids_le {α : Type*} [DecidableEq α] (U A : Finset α) (hAU : A ⊆ U)
    (f : Finset α → ℝ) (hmono : Monotone f) :
    mass 3 U (fun S => if Disjoint A S then f S else 0) ≤
      (3/4:ℝ)^A.card * mass 3 U f := by
  classical
  induction A using Finset.induction generalizing U with
  | empty => simp
  | @insert a A ha ih =>
    have haU : a ∈ U := hAU (mem_insert_self _ _)
    let T := U.erase a
    have haT : a ∉ T := notMem_erase _ _
    have heq : insert a T = U := insert_erase haU
    have hAT : A ⊆ T := by
      intro x hx
      exact mem_erase.mpr ⟨fun h => ha (h ▸ hx), hAU (mem_insert_of_mem hx)⟩
    have hreduce : mass 3 T (fun S => if Disjoint (insert a A) S then f S else 0)
        = mass 3 T (fun S => if Disjoint A S then f S else 0) := by
      unfold mass
      apply sum_congr rfl
      intro S hS
      have has : a ∉ S := fun h => haT (mem_powerset.mp hS h)
      simp [Finset.disjoint_insert_left, has]
    have hz : mass 3 T (fun S => if Disjoint (insert a A) (insert a S) then f (insert a S) else 0) = 0 := by
      simp [mass, Finset.disjoint_insert_left]
    have hup : mass 3 T f ≤ mass 3 T (fun S => f (insert a S)) :=
      mass_mono (by norm_num) fun S _ => hmono (subset_insert _ _)
    have hip := ih T hAT
    rw [← heq, mass_insert 3 haT, mass_insert 3 haT, hreduce, hz, add_zero, card_insert_of_notMem ha, pow_succ]
    have hscale := mul_le_mul_of_nonneg_left hup (show 0 ≤ (3/4:ℝ)^A.card by positivity)
    linarith only [hip, hscale]

theorem avoids_good (U A : Finset α) [DecidableEq α] (hAU : A ⊆ U)
    (P : Finset α → Prop) (hmono : ∀ S T, S ⊆ T → P S → P T) :
    mass 3 U (fun S => bit (P S ∧ Disjoint A S)) ≤
      (3/4:ℝ)^A.card * mass 3 U (fun S => bit (P S)) := by
  classical
  have h := mass_avoids_le U A hAU (fun S => bit (P S))
    (fun {S T} hST => bit_mono (hmono S T hST))
  convert h using 1
  apply congrArg (mass 3 U)
  funext S
  by_cases hd : Disjoint A S <;> simp [hd, bit]

end ColorR2H2Joint

namespace OMA.ColoringHalfCube

open Finset
open scoped FinsetFamily

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def total (U : Finset α) (f : Finset α → ℝ) : ℝ := ∑ S ∈ U.powerset, f S

noncomputable def avg (U : Finset α) (f : Finset α → ℝ) : ℝ := total U f / 2 ^ U.card

private theorem four (U : Finset α) (a b c d : Finset α → ℝ)
    (ha : ∀ X, 0 ≤ a X) (hb : ∀ X, 0 ≤ b X) (hc : ∀ X, 0 ≤ c X) (hd : ∀ X, 0 ≤ d X)
    (h : ∀ S ⊆ U, ∀ T ⊆ U, a S * b T ≤ c (S ∩ T) * d (S ∪ T)) :
    total U a * total U b ≤ total U c * total U d := by
  simpa only [total, powerset_sups_powerset_self, powerset_infs_powerset_self] using
    U.four_functions_theorem (f₁ := a) (f₂ := b) (f₃ := c) (f₄ := d)
      ha hb hc hd (fun {_} hs {_} ht => h _ hs _ ht)
      (Subset.rfl : U.powerset ⊆ _) (Subset.rfl : U.powerset ⊆ _)

theorem opposite (U : Finset α) (f w : Finset α → ℝ)
    (hf : ∀ X, 0 ≤ f X) (hw : ∀ X, 0 ≤ w X)
    (hinc : ∀ A B, A ⊆ B → B ⊆ U → f A ≤ f B)
    (hdec : ∀ A B, A ⊆ B → B ⊆ U → w B ≤ w A) :
    total U (fun S => w S * f S) ≤ total U w * avg U f := by
  have h := four U (fun S => w S * f S) (fun _ => 1) w f
    (fun S => mul_nonneg (hw S) (hf S)) (by simp) hw hf (by
      intro S hS T hT
      rw [mul_one]
      exact mul_le_mul (hdec _ _ inter_subset_left hS)
        (hinc _ _ subset_union_left (union_subset hS hT)) (hf _) (hw _))
  have h1 : total U (fun _ => 1) = (2:ℝ)^U.card := by simp [total]
  rw [h1] at h
  rw [avg, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact h

theorem same (U : Finset α) (f w : Finset α → ℝ)
    (hf : ∀ X, 0 ≤ f X) (hw : ∀ X, 0 ≤ w X)
    (hdec : ∀ A B, A ⊆ B → B ⊆ U → f B ≤ f A)
    (hwdec : ∀ A B, A ⊆ B → B ⊆ U → w B ≤ w A) :
    total U w * avg U f ≤ total U (fun S => w S * f S) := by
  have h := four U w f (fun S => w S * f S) (fun _ => 1)
    hw hf (fun S => mul_nonneg (hw S) (hf S)) (by simp) (by
      intro S hS T hT
      rw [mul_one]
      exact mul_le_mul (hwdec _ _ inter_subset_left hS)
        (hdec _ _ inter_subset_right hT) (hf _) (hw _))
  have h1 : total U (fun _ => 1) = (2:ℝ)^U.card := by simp [total]
  rw [h1] at h
  rw [avg, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  exact h

/-- Transfer a pointwise comparison on the support of a joint weight to two
uniform cube averages when both marginal weights decrease with inclusion. -/
theorem transfer (E : Finset α) (V : Finset β) (w : Finset α → Finset β → ℝ)
    (edge : Finset α → ℝ) (site : Finset β → ℝ) (d : ℝ)
    (hw : ∀ S X, 0 ≤ w S X) (he : ∀ S, 0 ≤ edge S) (hv : ∀ X, 0 ≤ site X)
    (hd : 0 ≤ d)
    (hpos : 0 < total E (fun S => total V (w S)))
    (heinc : ∀ A B, A ⊆ B → B ⊆ E → edge A ≤ edge B)
    (hvdec : ∀ A B, A ⊆ B → B ⊆ V → site B ≤ site A)
    (hrow : ∀ A B, A ⊆ B → B ⊆ E → total V (w B) ≤ total V (w A))
    (hcol : ∀ A B, A ⊆ B → B ⊆ V →
      total E (fun S => w S B) ≤ total E (fun S => w S A))
    (hpoint : ∀ S ⊆ E, ∀ X ⊆ V, 0 < w S X → site X ≤ d * edge S) :
    avg V site ≤ d * avg E edge := by
  let row S := total V (w S)
  let col X := total E (fun S => w S X)
  have hr S : 0 ≤ row S := Finset.sum_nonneg fun X _ => hw S X
  have hc X : 0 ≤ col X := Finset.sum_nonneg fun S _ => hw S X
  have htot : total V col = total E row := by
    unfold total col row total
    exact sum_comm
  have hcomp : total V (fun X => col X * site X) ≤ d * total E (fun S => row S * edge S) := by
    simp only [total, col, row, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro S hS
    apply sum_le_sum
    intro X hX
    by_cases hp : 0 < w S X
    · have hh := mul_le_mul_of_nonneg_left
        (hpoint _ (mem_powerset.mp hS) _ (mem_powerset.mp hX) hp) (hw S X)
      linarith only [hh]
    · simp [le_antisymm (le_of_not_gt hp) (hw S X)]
  have hs := same V site col hv hc hvdec hcol
  rw [htot] at hs
  have ht := opposite E edge row he hr heinc hrow
  have hh := hs.trans (hcomp.trans (mul_le_mul_of_nonneg_left ht hd))
  rw [← mul_left_comm] at hh
  exact (le_of_mul_le_mul_left hh hpos)

end OMA.ColoringHalfCube
namespace OMA.ColoringHalfConclusion

open Finset SimpleGraph ColorR2H2Joint ColoringHalfCube ColoringHalfMask ColoringHalfRooted
open scoped Sym2
open private OMA.R_opg_coloring_random_subgraphs_R2.inside
  OMA.R_opg_coloring_random_subgraphs_R2.inside_subset
  OMA.R_opg_coloring_random_subgraphs_R2.witnesses
  OMA.R_opg_coloring_random_subgraphs_R2.witness_card_gt
  from OMAReductions.R_opg_coloring_random_subgraphs_R2
open OMA.R_opg_coloring_random_subgraphs_R2

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private noncomputable def edgeChi (S : Finset (Sym2 V)) : ℝ :=
  ((fromEdgeSet (S : Set (Sym2 V))).chromaticNumber.toNat : ℝ)

omit [DecidableEq V] in
private theorem edgeChi_mono : Monotone (edgeChi (V := V)) := by
  classical
  intro S T hST
  have hh : fromEdgeSet (S : Set (Sym2 V)) ≤ fromEdgeSet (T : Set (Sym2 V)) :=
    fun _ _ h => (fromEdgeSet_adj _).mpr ⟨hST ((fromEdgeSet_adj _).mp h).1, h.ne⟩
  have hfin := (fromEdgeSet (T : Set (Sym2 V))).chromaticNumber_le_card.trans_lt
    (show (Fintype.card V : ENat) < ⊤ by simp)
  unfold edgeChi
  exact_mod_cast ENat.toNat_le_toNat (chromaticNumber_mono _ hh) hfin.ne

private theorem anchor_endpoint (e : Sym2 V) (d : ℕ) :
    ∃ v : V, v ∈ (univ : Finset V) ∧ ∀ W ∈ OMA.R_opg_coloring_random_subgraphs_R2.witnesses G d, e ∈ OMA.R_opg_coloring_random_subgraphs_R2.inside G W → v ∈ W := by
  induction e using Sym2.ind with
  | _ u v =>
    refine ⟨u, mem_univ _, ?_⟩
    intro W hW h
    exact (show ∀ x ∈ s(u,v), x ∈ W from (Finset.mem_filter.mp h).2) u (Sym2.mem_mk_left u v)

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem populated_witness (d : ℕ) (W : Finset V) (hW : W ∈ OMA.R_opg_coloring_random_subgraphs_R2.witnesses G d) :
    W.Nonempty := by
  classical
  apply card_pos.mp
  exact (Nat.zero_le d).trans_lt (OMA.R_opg_coloring_random_subgraphs_R2.witness_card_gt G (by simpa [OMA.R_opg_coloring_random_subgraphs_R2.witnesses] using hW))

private theorem bound (hχ : 2 ≤ G.chromaticNumber.toNat)
    (hdeg : ∀ v, G.degree v ≤ G.chromaticNumber.toNat ^ 2) :
    (G.chromaticNumber.toNat : ℝ) / 2 ≤
      (60 * Nat.log 2 G.chromaticNumber.toNat : ℕ) *
        S_opg_coloring_random_subgraphs.expectedChromaticHalf G := by
  classical
  let d := 60 * Nat.log 2 G.chromaticNumber.toNat
  have hd : d ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by decide) (Nat.log_pos (by decide) hχ))
  let F := OMA.R_opg_coloring_random_subgraphs_R2.witnesses G d
  let I := OMA.R_opg_coloring_random_subgraphs_R2.inside G
  let U : Finset V := univ
  let E := G.edgeFinset
  let w := jointWeight E U F I
  have havoid (v : V) (X W : Finset V) :
      mass 3 E (fun S => bit (Good F I S (insert v X) ∧ Disjoint (I W) S)) ≤
        (3/4:ℝ)^(I W).card * mass 3 E (fun S => bit (Good F I S (insert v X))) :=
    avoids_good E (I W) (OMA.R_opg_coloring_random_subgraphs_R2.inside_subset G W) _ (fun _ _ hST => good_mono hST Subset.rfl)
  have hsmall (v : V) : (∑ W ∈ F.filter (v ∈ ·), (3/4:ℝ)^(I W).card) ≤ 1/2 :=
    (rooted_witness_mass_chromatic G v hχ hdeg).trans (by norm_num)
  have htrans : avg U (siteChi G) ≤ (d : ℝ) * avg E (edgeChi (V := V)) := by
    apply transfer E U w
    · exact fun _ _ => jointWeight_nonneg ..
    · intro S
      simp [edgeChi]
    · intro X
      simp [siteChi]
    · positivity
    · apply joint_pos E U F I
      intro W hW hw
      obtain ⟨v,hv⟩ := populated_witness G d W hW
      exact False.elim ((Finset.disjoint_left.mp hw) hv (mem_univ v))
    · exact fun _ _ h _ => edgeChi_mono h
    · exact fun _ _ h _ => siteChi_antitone G h
    · exact fun _ _ h hU => joint_row_antitone E U F I (fun e _ => anchor_endpoint G e d) h hU
    · exact fun _ _ h hU => joint_col_antitone E U F I (fun v _ X _ _ =>
        site_total_le F I E X v (fun W _ => havoid v X W) (hsmall v)) h hU
    · intro S _ X _ hp
      have hg : Good F I S X := by
        by_contra hn
        simp [w, jointWeight, hn, bit] at hp
      exact siteChi_le_of_good G hd X S (fun W hw hx h => hg W hw hx h.symm)
  have hsite : (G.chromaticNumber.toNat : ℝ) / 2 ≤ avg U (siteChi G) := by
    simpa [avg, total, U] using half_le_mean_siteChi G
  exact hsite.trans htrans

end OMA.ColoringHalfConclusion

theorem OMA.solution : OMA.R_opg_coloring_random_subgraphs_R2.H2 := by
  refine ⟨Real.log 2 / 240, by positivity, ?_⟩
  intro V _ _ G _ hχ hdeg _
  have hf : G.chromaticNumber ≠ ⊤ :=
    (G.chromaticNumber_le_card.trans_lt (by simp)).ne
  have hn : 2 ≤ G.chromaticNumber.toNat := by
    apply ENat.natCast_le_natCast.mp
    rw [ENat.natCast_toNat hf]
    exact hχ
  exact OMA.ColoringHalfMask.strict_log_bound hn (OMA.ColoringHalfConclusion.bound G hn hdeg)
