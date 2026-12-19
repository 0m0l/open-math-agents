import OMAReductions.R_Erdos654_erdos_654_variants_general_position_R2
import Mathlib

/-!
# A common pin for all sufficiently large denominators

We retain the ordered-pair count and geometric energy estimates from the
merged general-position proof in PR #286393, including its adaptations of
the first reduction (#16499) and the bisector bound (#53031).

The energy contradiction gives a quadratic lower bound on the number of
pairs with at most one apex. Keeping that count in the integer inequality
gives a finite sufficient condition and a simultaneous bound at one pin.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/88b34d8a2fbade5183c1a1119a6c27006a3119f2/proofs/Erdos654.erdos_654.variants.general_position.lean (via LTS Wiki)
namespace Erdos654GP

open Filter Finset EuclideanGeometry

lemma four_mul_le (s : ℕ) : 4 * s ≤ (s * s - s) + 6 := by
  rcases Nat.lt_or_ge s 6 with h | h
  · interval_cases s <;> simp
  · have h6 : 6 * s ≤ s * s := Nat.mul_le_mul_right s h
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/88b34d8a2fbade5183c1a1119a6c27006a3119f2/proofs/Erdos654.erdos_654.variants.general_position.lean#L34-L78 (via LTS Wiki)
/-- A point `x` of `A` is an apex of at least `4 (n - 1) - 6 d(x)` ordered pairs. -/
lemma point_count (A : Finset ℝ²) (x : ℝ²) (hx : x ∈ A) :
    4 * (#A - 1) ≤ #(A.offDiag.filter fun p => dist x p.1 = dist x p.2)
      + 6 * distinctDistancesFrom A x := by
  classical
  unfold distinctDistancesFrom
  have hE : #(A.erase x) = #A - 1 := Finset.card_erase_of_mem hx
  have h1 : #(A.erase x) = ∑ t ∈ (A.erase x).image (fun y => dist y x),
      #((A.erase x).filter fun y => dist y x = t) :=
    Finset.card_eq_sum_card_image _ _
  have hmaps : ∀ p ∈ A.offDiag.filter (fun p => dist x p.1 = dist x p.2),
      dist p.1 x ∈ (A.erase x).image (fun y => dist y x) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_offDiag] at hp
    obtain ⟨⟨h1A, h2A, hne⟩, hd⟩ := hp
    refine Finset.mem_image.2 ⟨p.1, Finset.mem_erase.2 ⟨?_, h1A⟩, rfl⟩
    intro h
    rw [h, dist_self] at hd
    exact hne (h.trans (dist_eq_zero.1 hd.symm))
  have h2 := Finset.card_eq_sum_card_fiberwise hmaps
  have h3 : ∀ t ∈ (A.erase x).image (fun y => dist y x),
      #(((A.erase x).filter fun y => dist y x = t).offDiag)
        ≤ #((A.offDiag.filter fun p => dist x p.1 = dist x p.2).filter
            fun p => dist p.1 x = t) := by
    intro t _
    apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_erase] at hp ⊢
    obtain ⟨⟨⟨_, h1A⟩, h1t⟩, ⟨⟨_, h2A⟩, h2t⟩, hne⟩ := hp
    refine ⟨⟨⟨h1A, h2A, hne⟩, ?_⟩, h1t⟩
    rw [dist_comm x p.1, dist_comm x p.2, h1t, h2t]
  rw [← hE, h1, h2, Finset.mul_sum]
  calc ∑ t ∈ (A.erase x).image (fun y => dist y x),
        4 * #((A.erase x).filter fun y => dist y x = t)
      ≤ ∑ t ∈ (A.erase x).image (fun y => dist y x),
        (#((A.offDiag.filter fun p => dist x p.1 = dist x p.2).filter
            fun p => dist p.1 x = t) + 6) := by
        apply Finset.sum_le_sum
        intro t ht
        have h4 := four_mul_le #((A.erase x).filter fun y => dist y x = t)
        have h5 := h3 t ht
        rw [Finset.offDiag_card] at h5
        omega
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
        congr!

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/88b34d8a2fbade5183c1a1119a6c27006a3119f2/proofs/Erdos654.erdos_654.variants.general_position.lean#L81-L107 (via LTS Wiki)
/-- Double counting of the pairs (apex, ordered pair). -/
lemma global_count (A : Finset ℝ²)
    (hb : ∀ p ∈ A.offDiag, #(A.filter fun x => dist x p.1 = dist x p.2) ≤ 2) :
    4 * (#A * (#A - 1))
        + #(A.offDiag.filter fun p => #(A.filter fun x => dist x p.1 = dist x p.2) ≤ 1)
      ≤ 2 * (#A * #A - #A) + 6 * ∑ x ∈ A, distinctDistancesFrom A x := by
  have h1 : ∑ _x ∈ A, 4 * (#A - 1)
      ≤ ∑ x ∈ A, (#(A.offDiag.filter fun p => dist x p.1 = dist x p.2)
        + 6 * distinctDistancesFrom A x) :=
    Finset.sum_le_sum fun x hx => point_count A x hx
  have h2 : ∑ x ∈ A, #(A.offDiag.filter fun p => dist x p.1 = dist x p.2)
      = ∑ p ∈ A.offDiag, #(A.filter fun x => dist x p.1 = dist x p.2) := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h3 : ∑ p ∈ A.offDiag, #(A.filter fun x => dist x p.1 = dist x p.2)
      + #(A.offDiag.filter fun p => #(A.filter fun x => dist x p.1 = dist x p.2) ≤ 1)
      ≤ ∑ _p ∈ A.offDiag, 2 := by
    rw [Finset.card_filter (fun p : ℝ² × ℝ² => #(A.filter fun x => dist x p.1 = dist x p.2) ≤ 1),
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have := hb p hp
    split_ifs <;> omega
  rw [Finset.sum_const, smul_eq_mul, Finset.offDiag_card] at h3
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, h2, ← Finset.mul_sum] at h1
  have e : 4 * (#A * (#A - 1)) = #A * (4 * (#A - 1)) := by ring
  rw [e]
  omega

theorem e654_collinear_perpBisector (y z : EuclideanSpace ℝ (Fin 2)) (hyz : y ≠ z) :
    Collinear ℝ (AffineSubspace.perpBisector y z : Set (EuclideanSpace ℝ (Fin 2))) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  rw [collinear_iff_rank_le_one]
  have h1 : vectorSpan ℝ (AffineSubspace.perpBisector y z : Set (EuclideanSpace ℝ (Fin 2))) =
      (ℝ ∙ (z -ᵥ y))ᗮ := by
    rw [← AffineSubspace.direction_perpBisector]
    rfl
  rw [h1, ← Module.finrank_eq_rank, Submodule.finrank_orthogonal_span_singleton (n := 1)]
  · simp
  · exact vsub_ne_zero.mpr hyz.symm

lemma bisector_bound {A : Finset ℝ²} (hA : NonTrilinear (A : Set ℝ²))
    {y z : ℝ²} (hyz : y ≠ z) : #(A.filter fun x => dist x y = dist x z) ≤ 2 := by
  by_contra hlt
  rw [not_le, Finset.two_lt_card] at hlt
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := hlt
  simp only [Finset.mem_filter] at ha hb hc
  apply hA (Finset.mem_coe.mpr ha.1) (Finset.mem_coe.mpr hb.1) (Finset.mem_coe.mpr hc.1) hab hbc hac
  apply (e654_collinear_perpBisector y z hyz).subset
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact AffineSubspace.mem_perpBisector_iff_dist_eq.mpr ha.2
  · exact AffineSubspace.mem_perpBisector_iff_dist_eq.mpr hb.2
  · exact AffineSubspace.mem_perpBisector_iff_dist_eq.mpr hc.2

noncomputable section
open scoped RealInnerProductSpace

lemma gp_subset {A B : Finset ℝ²} (h : InGeneralPosition A) (s : B ⊆ A) :
    InGeneralPosition B := by
  refine ⟨?_, fun T ht => h.2 T (fun _ hp => s (ht hp))⟩
  intro x hx y hy z hz
  exact h.1 (s hx) (s hy) (s hz)

def sphereClass (A : Finset ℝ²) (x y : ℝ²) :=
  A.filter fun z => dist x z = dist x y

lemma class_bound {A : Finset ℝ²} (h : InGeneralPosition A) (x y : ℝ²) :
    #(sphereClass A x y) ≤ 3 := by
  by_contra! h4
  obtain ⟨T, hT, he⟩ := exists_subset_card_eq h4
  refine h.2 (T : Set ℝ²) (fun _ hp => (mem_filter.mp (hT hp)).1)
    (by rw [Set.ncard_coe_finset, he]) ⟨x, dist x y, ?_⟩
  intro z hz
  rw [dist_comm]
  exact (mem_filter.mp (hT hz)).2

lemma sq_dist (x y : ℝ²) :
    dist x y ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := by
  rw [dist_eq_norm, norm_sub_sq_real]

lemma ortho {x w y z : ℝ²} (hx : dist x y = dist x z) (hw : dist w y = dist w z) :
    ⟪w - x, y⟫ = ⟪w - x, z⟫ := by
  rw [inner_sub_left, inner_sub_left]
  linarith only [sq_dist x y, sq_dist x z, sq_dist w y, sq_dist w z,
    congrArg (fun t : ℝ => t^2) hx, congrArg (fun t : ℝ => t^2) hw]

lemma line_bound {A : Finset ℝ²} (h : InGeneralPosition A) {a : ℝ²} (ha : a ≠ 0)
    (y : ℝ²) : #(A.filter fun u => ⟪a, u⟫ = ⟪a, y⟫) ≤ 2 := by
  have ne : y + a ≠ y - a := by
    intro he
    have e : a + a = 0 := by linear_combination (norm := abel) he
    exact ha (by simpa [← two_smul ℝ] using e)
  apply le_trans _ (bisector_bound h.1 ne)
  apply card_le_card
  intro u hu
  obtain ⟨hu, he⟩ := mem_filter.mp hu
  refine mem_filter.mpr ⟨hu, ?_⟩
  rw [dist_comm u, dist_comm u, ← sq_eq_sq₀ dist_nonneg dist_nonneg, sq_dist, sq_dist,
    norm_add_sq_real, norm_sub_sq_real, inner_add_left, inner_sub_left, real_inner_comm a y, he]
  ring

lemma along {x w y z : ℝ²} (hx : dist x y = dist x z) (hw : dist w y = dist w z)
    (t : ℝ) : dist (x + t • (w - x)) y = dist (x + t • (w - x)) z := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, sq_dist, sq_dist, inner_add_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, ortho hx hw]
  linarith only [sq_dist x y, sq_dist x z, congrArg (fun r : ℝ => r^2) hx]

lemma cross_center (x w y u : ℝ²) (hne : ⟪w - x, y⟫ ≠ ⟪w - x, u⟫) :
    ∃ t : ℝ, dist (x + t • (w - x)) y = dist (x + t • (w - x)) u := by
  let t := (dist x y ^ 2 - dist x u ^ 2) / (2 * (⟪w - x, y⟫ - ⟪w - x, u⟫))
  have ht : t * (2 * (⟪w - x, y⟫ - ⟪w - x, u⟫)) = dist x y ^ 2 - dist x u ^ 2 :=
    div_mul_cancel₀ _ (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hne))
  refine ⟨t, ?_⟩
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, sq_dist, sq_dist, inner_add_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left]
  linarith only [ht, sq_dist x y, sq_dist x u]

lemma same_level {A : Finset ℝ²} (h : InGeneralPosition A)
    {x w y z u v : ℝ²} (hy : y ∈ A) (hz : z ∈ A) (hu : u ∈ A) (hv : v ∈ A)
    (hyz : y ≠ z) (huv : u ≠ v) (hxy : dist x y = dist x z) (hwy : dist w y = dist w z)
    (hxu : dist x u = dist x v) (hwu : dist w u = dist w v) :
    ⟪w - x, y⟫ = ⟪w - x, u⟫ := by
  by_contra he
  obtain ⟨t, ht⟩ := cross_center x w y u he
  let p := x + t • (w - x)
  have cy : y ∈ sphereClass A p y := mem_filter.mpr ⟨hy, rfl⟩
  have cz : z ∈ sphereClass A p y := mem_filter.mpr ⟨hz, (along hxy hwy t).symm⟩
  have cu : u ∈ sphereClass A p y := mem_filter.mpr ⟨hu, ht.symm⟩
  have cv : v ∈ sphereClass A p y :=
    mem_filter.mpr ⟨hv, (along hxu hwu t).symm.trans ht.symm⟩
  have e := ortho hxy hwy
  have f := ortho hxu hwu
  have hn : y ≠ u ∧ y ≠ v ∧ z ≠ u ∧ z ≠ v := by grind
  have hs : ({y, z, u, v} : Finset ℝ²) ⊆ sphereClass A p y := by
    intro r hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact cy
    · exact cz
    · exact cu
    · exact cv
  have hc := (card_le_card hs).trans (class_bound h p y)
  simp [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2, hyz, huv] at hc

abbrev Pair := ℝ² × ℝ²
abbrev Quad := Pair × Pair

def apices (A : Finset ℝ²) (p : Pair) := A.filter fun x => dist x p.1 = dist x p.2

def quads (A : Finset ℝ²) : Finset Quad :=
  (A.offDiag ×ˢ A.offDiag).filter fun q =>
    dist q.1.1 q.2.1 = dist q.1.1 q.2.2 ∧ dist q.1.2 q.2.1 = dist q.1.2 q.2.2

lemma mem_quads {A : Finset ℝ²} {x w y z : ℝ²} :
    ((x,w),y,z) ∈ quads A ↔ x ∈ A ∧ w ∈ A ∧ x ≠ w ∧ y ∈ A ∧ z ∈ A ∧ y ≠ z ∧
      dist x y = dist x z ∧ dist w y = dist w z := by
  simp only [quads, mem_filter, mem_product, mem_offDiag, and_assoc]

lemma base_fiber (A : Finset ℝ²) (p : Pair) (hp : p ∈ A.offDiag) :
    #((quads A).filter fun q => q.2 = p) = #(apices A p).offDiag := by
  have e : ((quads A).filter fun q => q.2 = p) = (apices A p).offDiag ×ˢ {p} := by
    ext ⟨⟨x,w⟩,y,z⟩
    simp only [mem_filter, mem_quads, mem_product, mem_singleton, mem_offDiag, apices]
    by_cases he : (y,z) = p
    · subst p
      rw [mem_offDiag] at hp
      simp only [and_true, true_and, hp.1, hp.2.1]
      tauto
    · simp [he]
  rw [e, card_product, card_singleton, mul_one]

def Marginal (A : Finset ℝ²) (π : Quad → Pair) : Prop :=
  (∀ q ∈ quads A, π q ∈ A ×ˢ A) ∧ ∀ p : Pair, #((quads A).filter fun q => π q = p) ≤ 2

variable {A : Finset ℝ²}

lemma small_offdiag {B : Finset ℝ²} (hb : #B ≤ 2) : #B.offDiag ≤ 2 := by
  rw [offDiag_card]
  interval_cases #B <;> decide

lemma base_marginal (h : InGeneralPosition A) : Marginal A Prod.snd := by
  constructor
  · rintro ⟨⟨x,w⟩,y,z⟩ hq
    obtain ⟨_,_,_,hy,hz,_⟩ := mem_quads.mp hq
    exact mem_product.mpr ⟨hy,hz⟩
  intro p
  by_cases hp : p ∈ A.offDiag
  · rw [base_fiber A p hp]
    exact small_offdiag (bisector_bound h.1 (mem_offDiag.mp hp).2.2)
  · suffices ((quads A).filter fun q => q.2 = p) = ∅ by simp [this]
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hm, he⟩ := mem_filter.mp hq
    apply hp
    rw [← he]
    exact (mem_product.mp (mem_filter.mp hm).1).2

lemma apex_marginal (h : InGeneralPosition A) : Marginal A Prod.fst := by
  constructor
  · rintro ⟨⟨x,w⟩,y,z⟩ hq
    obtain ⟨hx,hw,_⟩ := mem_quads.mp hq
    exact mem_product.mpr ⟨hx,hw⟩
  rintro ⟨x,w⟩
  let B := (quads A).filter fun q => q.1 = (x,w)
  change #B ≤ 2
  rcases B.eq_empty_or_nonempty with he | ⟨⟨⟨a,b⟩,y,z⟩,hp⟩
  · simp [he]
  simp only [B, mem_filter, Prod.mk.injEq] at hp
  obtain ⟨hq,rfl,rfl⟩ := hp
  obtain ⟨_,_,hne,hy,hz,hyz,hxy,hwy⟩ := mem_quads.mp hq
  apply le_trans _ (small_offdiag (line_bound h (sub_ne_zero.mpr hne.symm) y))
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨⟨c,d⟩,u,v⟩ hp
    change ((c,d),u,v) ∈ B at hp
    simp only [B, mem_filter, Prod.mk.injEq] at hp
    obtain ⟨hm,rfl,rfl⟩ := hp
    obtain ⟨_,_,_,hu,hv,huv,hxu,hwu⟩ := mem_quads.mp hm
    have e := same_level h hy hz hu hv hyz huv hxy hwy hxu hwu
    exact mem_offDiag.mpr ⟨mem_filter.mpr ⟨hu,e.symm⟩,
      mem_filter.mpr ⟨hv,(ortho hxu hwu).symm.trans e.symm⟩, huv⟩
  · intro q hq r hr he
    exact Prod.ext ((mem_filter.mp hq).2.trans (mem_filter.mp hr).2.symm) he

def xy (q : Quad) : Pair := (q.1.1,q.2.1)
def xz (q : Quad) : Pair := (q.1.1,q.2.2)
def wy (q : Quad) : Pair := (q.1.2,q.2.1)
def wz (q : Quad) : Pair := (q.1.2,q.2.2)

lemma mixed_marginal (h : InGeneralPosition A) : Marginal A xy := by
  constructor
  · rintro ⟨⟨x,w⟩,y,z⟩ hq
    obtain ⟨hx,_,_,hy,_⟩ := mem_quads.mp hq
    exact mem_product.mpr ⟨hx,hy⟩
  rintro ⟨x,y⟩
  let B := (quads A).filter fun q => xy q = (x,y)
  have key (q : Quad) (hq : q ∈ B) :
      q.1.1 = x ∧ q.2.1 = y ∧ x ∈ A ∧ y ∈ A ∧ q.1.2 ∈ A ∧ q.2.2 ∈ A ∧
      x ≠ q.1.2 ∧ y ≠ q.2.2 ∧ dist x y = dist x q.2.2 ∧ dist q.1.2 y = dist q.1.2 q.2.2 := by
    simp only [B, mem_filter, xy, Prod.mk.injEq] at hq
    obtain ⟨hm,rfl,rfl⟩ := hq
    obtain ⟨hx,hw,hxw,hy,hz,hyz,e,f⟩ := mem_quads.mp hm
    exact ⟨rfl,rfl,hx,hy,hw,hz,hxw,hyz,e,f⟩
  change #B ≤ 2
  rcases B.eq_empty_or_nonempty with he | ⟨q,hq⟩
  · simp [he]
  have hy := (key q hq).2.2.2.1
  have he : #((sphereClass A x y).erase y) ≤ 2 := by
    rw [card_erase_of_mem (show y ∈ sphereClass A x y from mem_filter.mpr ⟨hy,rfl⟩)]
    have := class_bound h x y
    omega
  apply le_trans _ he
  apply card_le_card_of_injOn (fun q : Quad => q.2.2)
  · intro r hr
    obtain ⟨_,_,_,_,_,hz,_,ne,e,_⟩ := key r hr
    exact mem_erase.mpr ⟨ne.symm,mem_filter.mpr ⟨hz,e.symm⟩⟩
  · intro r hr s hs e
    obtain ⟨er,fr,hx,_,hw,_,ne,ny,d,f⟩ := key r hr
    obtain ⟨es,fs,_,_,hv,_,nv,_,_,g⟩ := key s hs
    change r.2.2 = s.2.2 at e
    have eq : r.1.2 = s.1.2 := by
      by_contra hn
      apply (not_lt_of_ge (bisector_bound h.1 ny))
      rw [two_lt_card]
      rw [← e] at g
      exact ⟨x,mem_filter.mpr ⟨hx,d⟩,r.1.2,mem_filter.mpr ⟨hw,f⟩,s.1.2,
        mem_filter.mpr ⟨hv,g⟩,ne,nv,hn⟩
    exact Prod.ext (Prod.ext (er.trans es.symm) eq) (Prod.ext (fr.trans fs.symm) e)

lemma Marginal.swapLeft {π : Quad → Pair} (h : Marginal A π) :
    Marginal A (fun q => π (q.1.swap,q.2)) := by
  have hm : ∀ q ∈ quads A, (q.1.swap,q.2) ∈ quads A := by
    rintro ⟨⟨x,w⟩,y,z⟩ hq
    obtain ⟨hx,hw,ne,hy,hz,n,e,f⟩ := mem_quads.mp hq
    exact mem_quads.mpr ⟨hw,hx,ne.symm,hy,hz,n,f,e⟩
  refine ⟨fun q hq => h.1 _ (hm q hq), fun p => le_trans ?_ (h.2 p)⟩
  apply card_le_card_of_injOn (fun q : Quad => (q.1.swap,q.2))
  · intro q hq
    exact mem_filter.mpr ⟨hm q (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩
  · intro q _ r _ he
    exact congrArg (fun a : Quad => (a.1.swap,a.2)) he

lemma Marginal.swapRight {π : Quad → Pair} (h : Marginal A π) :
    Marginal A (fun q => π (q.1,q.2.swap)) := by
  have hm : ∀ q ∈ quads A, (q.1,q.2.swap) ∈ quads A := by
    rintro ⟨⟨x,w⟩,y,z⟩ hq
    obtain ⟨hx,hw,ne,hy,hz,n,e,f⟩ := mem_quads.mp hq
    exact mem_quads.mpr ⟨hx,hw,ne,hz,hy,n.symm,e.symm,f.symm⟩
  refine ⟨fun q hq => h.1 _ (hm q hq), fun p => le_trans ?_ (h.2 p)⟩
  apply card_le_card_of_injOn (fun q : Quad => (q.1,q.2.swap))
  · intro q hq
    exact mem_filter.mpr ⟨hm q (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩
  · intro q _ r _ he
    exact congrArg (fun a : Quad => (a.1,a.2.swap)) he

lemma all_mixed (h : InGeneralPosition A) :
    Marginal A xy ∧ Marginal A xz ∧ Marginal A wy ∧ Marginal A wz :=
  ⟨mixed_marginal h, (mixed_marginal h).swapRight, (mixed_marginal h).swapLeft,
    (mixed_marginal h).swapLeft.swapRight⟩

def bad (A : Finset ℝ²) := A.offDiag.filter fun p => #(apices A p) ≤ 1

lemma quad_count (A : Finset ℝ²) :
    2 * (#A * #A - #A) ≤ #(quads A) + 2 * #(bad A) := by
  have hm : (quads A : Set Quad).MapsTo Prod.snd A.offDiag :=
    fun _ hq => (mem_product.mp (mem_filter.mp hq).1).2
  rw [card_eq_sum_card_fiberwise hm, ← offDiag_card, bad, card_filter,
    mul_sum, ← sum_add_distrib, mul_comm 2, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro p hp
  rw [base_fiber A p hp, offDiag_card]
  split_ifs with he
  · omega
  · have hs : 2 * #(apices A p) ≤ #(apices A p) * #(apices A p) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

lemma Marginal.bound {π : Quad → Pair} (hm : Marginal A π) (f : Pair → ℝ)
    (hf : ∀ p ∈ A ×ˢ A, 0 ≤ f p) :
    ∑ q ∈ quads A, f (π q) ≤ 2 * ∑ p ∈ A ×ˢ A, f p := by
  rw [← sum_fiberwise_of_maps_to hm.1, mul_sum]
  apply sum_le_sum
  intro p hp
  calc
    _ = ∑ _q ∈ (quads A).filter (fun q => π q = p), f p :=
      sum_congr rfl fun q hq => congrArg f (mem_filter.mp hq).2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm.2 p) (hf p hp)

def avg {α : Type} (T : Finset α) (d : ℝ) (f : α → ℝ) := (∑ a ∈ T, f a) / d
abbrev E (A : Finset ℝ²) := avg A (#A : ℝ)
abbrev P (A : Finset ℝ²) := avg (A ×ˢ A) ((#A : ℝ)^2)
abbrev S (A : Finset ℝ²) := avg (quads A) (2 * (#A : ℝ)^2)

section
variable {α : Type} {T : Finset α} {d : ℝ} {f g : α → ℝ}

lemma avg_mono (hd : 0 ≤ d) (h : ∀ a ∈ T, f a ≤ g a) :
    avg T d f ≤ avg T d g := div_le_div_of_nonneg_right (sum_le_sum h) hd

lemma avg_add : avg T d (fun a => f a + g a) = avg T d f + avg T d g := by
  simp only [avg, sum_add_distrib, add_div]

lemma avg_sub : avg T d (fun a => f a - g a) = avg T d f - avg T d g := by
  simp only [avg, sum_sub_distrib, sub_div]

lemma avg_mul (c : ℝ) : avg T d (fun a => c * f a) = c * avg T d f := by
  simp only [avg, ← mul_sum, mul_div_assoc]

lemma avg_const (c : ℝ) : avg T d (fun _ => c) = c * avg T d (fun _ => 1) := by
  simp only [avg, sum_const, nsmul_eq_mul]
  ring

end

lemma P_one (ha : A.Nonempty) : P A (fun _ => 1) = 1 := by
  have hn : (0 : ℝ) < #A := by exact_mod_cast card_pos.mpr ha
  simp [P, avg, sq, hn.ne']

lemma Marginal.upper {π : Quad → Pair} (hm : Marginal A π) (f : Pair → ℝ)
    (hf : ∀ p ∈ A ×ˢ A, 0 ≤ f p) : S A (fun q => f (π q)) ≤ P A f := by
  apply le_trans (div_le_div_of_nonneg_right (hm.bound f hf)
    (show 0 ≤ 2 * (#A : ℝ)^2 by positivity))
  exact le_of_eq (mul_div_mul_left _ _ two_ne_zero)

def Dense (A : Finset ℝ²) (ε : ℝ) := 1 - ε ≤ S A (fun _ => 1)

lemma Marginal.lower {π : Quad → Pair} {ε c : ℝ} (hm : Marginal A π)
    (ha : A.Nonempty) (hd : Dense A ε) (hc : 0 ≤ c) (f : Pair → ℝ)
    (hf : ∀ p ∈ A ×ˢ A, f p ≤ c) :
    P A f - c * ε ≤ S A (fun q => f (π q)) := by
  have h := hm.upper (fun p => c - f p) (fun p hp => sub_nonneg.mpr (hf p hp))
  unfold S P at h
  have h1 := P_one ha
  unfold P at h1
  rw [avg_sub, avg_sub, avg_const c, avg_const c, h1] at h
  unfold Dense at hd
  linarith only [h, mul_le_mul_of_nonneg_left hd hc]

lemma dense_of_bad {δ : ℝ} (ha : A.Nonempty) (hb : (#(bad A) : ℝ) < δ * (#A : ℝ)^2) :
    Dense A (δ + 1 / (#A : ℝ)) := by
  have hn : (0 : ℝ) < #A := by exact_mod_cast card_pos.mpr ha
  have h := (Nat.cast_le (α := ℝ)).mpr (quad_count A)
  push_cast [Nat.cast_sub (Nat.le_mul_self #A)] at h
  simp only [Dense, S, avg, sum_const, nsmul_eq_mul, mul_one]
  rw [le_div_iff₀ (by positivity)]
  have e : 1 / (#A : ℝ) * (#A : ℝ)^2 = (#A : ℝ) := by field_simp
  linarith only [e,h,hb]

/- ## Trimming -/

def disk (A : Finset ℝ²) (o : ℝ²) (r : ℝ) := A.filter fun y => dist o y ≤ r

lemma radius_exists (ha : 2 ≤ #A) :
    ∃ o ∈ A, ∃ R > (0 : ℝ), 3 * #A ≤ 4 * #(disk A o R) ∧
      ∀ x ∈ A, 4 * #(A.filter fun y => dist x y < R) ≤ 3 * #A := by
  have hn : A.Nonempty := card_pos.mp (by omega)
  let ds := (A ×ˢ A).image fun p => dist p.1 p.2
  let good := ds.filter fun r => ∃ x ∈ A, 3 * #A ≤ 4 * #(disk A x r)
  have hg : good.Nonempty := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨y,hy,hm⟩ := exists_max_image A (dist x) ⟨x,hx⟩
    refine ⟨dist x y,mem_filter.mpr ⟨mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩,
      x,hx,?_⟩⟩
    have e : disk A x (dist x y) = A := filter_true_of_mem hm
    rw [e]
    omega
  let R := good.min' hg
  obtain ⟨_,o,ho,hc⟩ := mem_filter.mp (show R ∈ good from min'_mem _ hg)
  refine ⟨o,ho,R,?_,hc,?_⟩
  · by_contra! h
    have hs : disk A o R ⊆ {o} := by
      intro y hy
      rw [mem_singleton]
      exact (dist_eq_zero.mp (le_antisymm ((mem_filter.mp hy).2.trans h) dist_nonneg)).symm
    have := card_le_card hs
    rw [card_singleton] at this
    omega
  · intro x hx
    let B := A.filter fun y => dist x y < R
    by_contra! h
    have hb : B.Nonempty := card_pos.mp (by change 3 * #A < 4 * #B at h; omega)
    obtain ⟨y,hy,hm⟩ := exists_max_image B (dist x) hb
    apply not_lt_of_ge (show R ≤ dist x y from min'_le _ _ ?_) (mem_filter.mp hy).2
    refine mem_filter.mpr ⟨mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,(mem_filter.mp hy).1⟩,
      rfl⟩,x,hx,?_⟩
    have hs : B ⊆ disk A x (dist x y) :=
      fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,hm z hz⟩
    have := card_le_card hs
    change 3 * #A < 4 * #B at h
    omega

def pre (A : Finset ℝ²) (π : Quad → Pair) (U : Finset Pair) :=
  (quads A).filter fun q => π q ∈ U

lemma Marginal.pre_card {π : Quad → Pair} (hm : Marginal A π) (U : Finset Pair) :
    #(pre A π U) ≤ 2 * #U := by
  have h : (pre A π U : Set Quad).MapsTo π U := fun _ hq => (mem_filter.mp hq).2
  rw [card_eq_sum_card_fiberwise h, mul_comm, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro p _
  apply le_trans _ (hm.2 p)
  exact card_le_card fun _ hq => mem_filter.mpr
    ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩

lemma cover3 {α : Type} [DecidableEq α] {T U V W : Finset α}
    (h : ∀ q ∈ T, q ∈ U ∨ q ∈ V ∨ q ∈ W) : #T ≤ #U + #V + #W := by
  have hs : T ⊆ U ∪ (V ∪ W) := fun q hq =>
    mem_union.mpr ((h q hq).imp_right mem_union.mpr)
  have h₁ := card_le_card hs
  have h₂ := card_union_le U (V ∪ W)
  have h₃ := card_union_le V W
  omega

lemma outside_count (h : InGeneralPosition A) (o : ℝ²) (R : ℝ)
    (hc : 3 * #A ≤ 4 * #(disk A o R)) :
    #(quads A) + #A * (#A - #(disk A o (3 * R))) ≤ 2 * (#A * #A) := by
  let C := disk A o R
  let B := disk A o (3 * R)
  have hC : C ⊆ A := filter_subset _ _
  have hB : B ⊆ A := filter_subset _ _
  have hq : #(quads A) ≤ #(pre A Prod.snd (B ×ˢ A)) +
      #(pre A xy ((A \ C) ×ˢ (A \ B))) + #(pre A Prod.snd ((A \ B) ×ˢ (A \ C))) := by
    apply cover3
    rintro ⟨⟨x,w⟩,y,z⟩ hm
    obtain ⟨hx,_,_,hy,hz,_,he,_⟩ := mem_quads.mp hm
    by_cases hyb : y ∈ B
    · exact Or.inl (mem_filter.mpr ⟨hm, mem_product.mpr ⟨hyb,hz⟩⟩)
    have hy' := mem_sdiff.mpr ⟨hy,hyb⟩
    by_cases hxc : x ∈ C
    · have hzc : z ∉ C := by
        intro hz'
        apply hyb
        apply mem_filter.mpr
        refine ⟨hy, ?_⟩
        have ht := dist_triangle x o z
        rw [dist_comm x o] at ht
        linarith only [dist_triangle o x y,ht,(mem_filter.mp hxc).2,(mem_filter.mp hz').2,he]
      exact Or.inr (Or.inr (mem_filter.mpr ⟨hm,mem_product.mpr ⟨hy',mem_sdiff.mpr ⟨hz,hzc⟩⟩⟩))
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨hm,mem_product.mpr ⟨mem_sdiff.mpr ⟨hx,hxc⟩,hy'⟩⟩))
  have b := hq.trans (Nat.add_le_add (Nat.add_le_add ((base_marginal h).pre_card _)
    ((mixed_marginal h).pre_card _)) ((base_marginal h).pre_card _))
  simp only [card_product, card_sdiff_of_subset hC, card_sdiff_of_subset hB] at b
  have hc' : 4 * (#A - #C) ≤ #A := by change 3 * #A ≤ 4 * #C at hc; omega
  have e : #A = #B + (#A - #B) := by have := card_le_card hB; omega
  change #(quads A) + #A * (#A - #B) ≤ _
  nlinarith only [b, Nat.mul_le_mul_right (#A - #B) hc', congrArg (fun n => n * #A) e]

lemma trim_count (h : InGeneralPosition A) {B : Finset ℝ²} (s : B ⊆ A) :
    #(quads A) ≤ #(quads B) + 4 * (#A * #A - #B * #B) := by
  let U := (A ×ˢ A) \ (B ×ˢ B)
  have hc : #(quads A) ≤ #(quads B) + #(pre A Prod.fst U) + #(pre A Prod.snd U) := by
    apply cover3
    rintro ⟨⟨x,w⟩,y,z⟩ hq
    obtain ⟨hx,hw,ne,hy,hz,n,e,f⟩ := mem_quads.mp hq
    by_cases ha : (x,w) ∈ B ×ˢ B
    · by_cases hb : (y,z) ∈ B ×ˢ B
      · exact Or.inl (mem_quads.mpr ⟨(mem_product.mp ha).1,(mem_product.mp ha).2,ne,
          (mem_product.mp hb).1,(mem_product.mp hb).2,n,e,f⟩)
      · exact Or.inr (Or.inr (mem_filter.mpr ⟨hq,mem_sdiff.mpr ⟨mem_product.mpr ⟨hy,hz⟩,hb⟩⟩))
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨hq,mem_sdiff.mpr ⟨mem_product.mpr ⟨hx,hw⟩,ha⟩⟩))
  have hu : #U = #A * #A - #B * #B := by
    have ss : B ×ˢ B ⊆ A ×ˢ A := product_subset_product s s
    unfold U
    rw [card_sdiff_of_subset ss, card_product, card_product]
  have := (apex_marginal h).pre_card U
  have := (base_marginal h).pre_card U
  omega

lemma dense_iff {ε : ℝ} (ha : A.Nonempty) :
    Dense A ε ↔ (1 - ε) * (2 * (#A : ℝ)^2) ≤ (#(quads A) : ℝ) := by
  have hn : (0 : ℝ) < #A := by exact_mod_cast card_pos.mpr ha
  simp only [Dense, S, avg, sum_const, nsmul_eq_mul, mul_one, le_div_iff₀ (by positivity :
    0 < 2 * (#A : ℝ)^2)]

lemma trim_dense {B : Finset ℝ²} {ε : ℝ} (ha : A.Nonempty) (hb : B.Nonempty)
    (h : InGeneralPosition A) (s : B ⊆ A) (hd : Dense A ε) (he : ε ≤ 1 / 10000)
    (hc : #(quads A) + #A * (#A - #B) ≤ 2 * (#A * #A)) :
    (1 - 2 * ε) * (#A : ℝ) ≤ (#B : ℝ) ∧ Dense B (9 * ε) := by
  have hn : (0 : ℝ) < #A := by exact_mod_cast card_pos.mpr ha
  have hm : (#B : ℝ) ≤ #A := by exact_mod_cast card_le_card s
  have hq := (dense_iff ha).mp hd
  have hout := (Nat.cast_le (α := ℝ)).mpr hc
  push_cast [Nat.cast_sub (card_le_card s)] at hout
  have hsize : (1 - 2 * ε) * (#A : ℝ) ≤ (#B : ℝ) := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [hout,hq]
  refine ⟨hsize,(dense_iff hb).mpr ?_⟩
  have ht := (Nat.cast_le (α := ℝ)).mpr (trim_count h s)
  push_cast [Nat.cast_sub (Nat.mul_le_mul (card_le_card s) (card_le_card s))] at ht
  have hs : (#A : ℝ)^2 - (#B : ℝ)^2 ≤ 4 * ε * (#A : ℝ)^2 := by
    linarith only [mul_le_mul_of_nonneg_left hsize hn.le, sq_nonneg ((#A : ℝ) - #B)]
  have hg := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 2)
    (show 0 ≤ 1 - 9 * ε by linarith)
  linarith only [ht,hq,hs,hg]

open scoped Classical

def hit (p : Prop) : ℝ := if p then 1 else 0

lemma hit_nn (p : Prop) : 0 ≤ hit p := by unfold hit; split <;> norm_num
lemma hit_le (p : Prop) : hit p ≤ 1 := by unfold hit; split <;> norm_num

lemma tail_bound {B : Finset ℝ²} {R ε : ℝ} (s : B ⊆ A) (hb : B.Nonempty)
    (he : ε ≤ 1 / 10000) (hs : (1 - 2 * ε) * (#A : ℝ) ≤ #B)
    (h : ∀ x ∈ A, 4 * #(A.filter fun y => dist x y < R) ≤ 3 * #A) :
    1 / 4 - 4 * ε ≤ P B (fun p => hit (R ≤ dist p.1 p.2)) := by
  have hn : (0 : ℝ) < #B := by exact_mod_cast card_pos.mpr hb
  have hmn : (#B : ℝ) ≤ #A := by exact_mod_cast card_le_card s
  have ha : 0 ≤ (#A : ℝ) := by positivity
  have hsize : 3 * (#A : ℝ) / 4 ≤ (3 / 4 + 4 * ε) * #B := by
    have hε : 0 ≤ ε := by
      by_contra! hl
      nlinarith
    have half : (#A : ℝ) / 2 ≤ #B := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left half hε]
  unfold P avg
  rw [le_div_iff₀ (by positivity), sum_product]
  calc
    _ = ∑ _x ∈ B, (1 / 4 - 4 * ε) * (#B : ℝ) := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := by
      apply sum_le_sum
      intro x hx
      have hc := (Nat.cast_le (α := ℝ)).mpr (h x (s hx))
      push_cast at hc
      have hsub : (B.filter fun y => dist x y < R) ⊆ (A.filter fun y => dist x y < R) :=
        filter_subset_filter _ s
      have hle := (Nat.cast_le (α := ℝ)).mpr (card_le_card hsub)
      have e : ∑ y ∈ B, hit (R ≤ dist x y) =
          (#B : ℝ) - #(B.filter fun y => dist x y < R) := by
        have eq : (#B : ℝ) = ∑ _y ∈ B, (1 : ℝ) := by simp
        rw [eq, card_filter, Nat.cast_sum, ← sum_sub_distrib]
        apply sum_congr rfl
        intro y _
        by_cases hy : R ≤ dist x y
        · simp [hit, hy, not_lt.mpr hy]
        · simp [hit, hy, lt_of_not_ge hy]
      change _ ≤ ∑ y ∈ B, hit (R ≤ dist x y)
      rw [e]
      linarith only [hsize,hc,hle]

structure Model (A : Finset ℝ²) (η : ℝ) where
  gp : InGeneralPosition A
  ne : A.Nonempty
  dense : Dense A η
  small : η ≤ 1 / 10000
  u : ℝ² → ℝ²
  center : ∑ x ∈ A, u x = 0
  bound : ∀ x ∈ A, ‖u x‖ ≤ 6
  diam : ∀ x ∈ A, ∀ y ∈ A, dist (u x) (u y) ≤ 6
  equid : ∀ {x y z}, dist x y = dist x z → dist (u x) (u y) = dist (u x) (u z)
  tail : 1 / 5 ≤ P A (fun p => hit (1 ≤ dist (u p.1) (u p.2)))

lemma norm_of_centered {u : ℝ² → ℝ²} (ha : A.Nonempty) (hc : ∑ x ∈ A, u x = 0)
    (hd : ∀ x ∈ A, ∀ y ∈ A, dist (u x) (u y) ≤ 6) (x : ℝ²) (hx : x ∈ A) :
    ‖u x‖ ≤ 6 := by
  have hn : (0 : ℝ) < #A := by exact_mod_cast card_pos.mpr ha
  have h := norm_sum_le A (fun y => u x - u y)
  rw [sum_sub_distrib, hc, sub_zero, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
    Real.norm_of_nonneg hn.le] at h
  apply le_of_mul_le_mul_left _ hn
  refine h.trans ?_
  calc
    _ ≤ ∑ _y ∈ A, (6 : ℝ) := sum_le_sum fun y hy => by rw [← dist_eq_norm]; exact hd x hx y hy
    _ = _ := by rw [sum_const,nsmul_eq_mul]

lemma make_model {ε : ℝ} (ha : 2 ≤ #A) (h : InGeneralPosition A)
    (hd : Dense A ε) (he : 9 * ε ≤ 1 / 10000) :
    ∃ B : Finset ℝ², Nonempty (Model B (9 * ε)) := by
  obtain ⟨o,ho,R,hr,hc,ht⟩ := radius_exists ha
  let B := disk A o (3 * R)
  have s : B ⊆ A := filter_subset _ _
  have hb : B.Nonempty := ⟨o,mem_filter.mpr ⟨ho, by rw [dist_self]; positivity⟩⟩
  have hn : (0 : ℝ) < #B := by exact_mod_cast card_pos.mpr hb
  have he' : ε ≤ 1 / 10000 := by linarith
  obtain ⟨hs,hd'⟩ := trim_dense ⟨o,ho⟩ hb h s hd he' (outside_count h o R hc)
  let m := (#B : ℝ)⁻¹ • ∑ x ∈ B, x
  let u := fun x : ℝ² => R⁻¹ • (x - m)
  have hu (x y : ℝ²) : dist (u x) (u y) = dist x y / R := by
    simp only [u,dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le),div_eq_inv_mul]
  have hz : ∑ x ∈ B, u x = 0 := by
    simp only [u, ← smul_sum, sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, m,
      smul_smul, inv_mul_cancel₀ hn.ne', one_smul, sub_self, smul_zero]
  have hdiam : ∀ x ∈ B, ∀ y ∈ B, dist (u x) (u y) ≤ 6 := by
    intro x hx y hy
    rw [hu,div_le_iff₀ hr]
    have ht' := dist_triangle x o y
    rw [dist_comm x o] at ht'
    linarith only [ht',(mem_filter.mp hx).2,(mem_filter.mp hy).2]
  refine ⟨B,⟨⟨gp_subset h s,hb,hd',he,u,hz,norm_of_centered hb hz hdiam,hdiam,?_,?_⟩⟩⟩
  · intro x y z e
    rw [hu, hu, e]
  · simp only [hu, le_div_iff₀ hr, one_mul]
    exact le_trans (by linarith : 1 / 5 ≤ 1 / 4 - 4 * ε) (tail_bound s hb he' hs ht)

/- ## Separation and covariance -/

lemma scale_step (F : ℝ → ℝ) (hf : ∀ r, 0 ≤ F r) (e : ℝ) (J : ℕ) (t : ℝ) (ht : 0 < t) :
    (J : ℝ) * e ≤ F t ∨ ∃ s, t / 2 ^ J ≤ s ∧ s ≤ t ∧ F s - F (s / 2) ≤ e := by
  induction J generalizing t with
  | zero => exact Or.inl (by simpa using hf t)
  | succ j ih =>
    by_cases h : F t - F (t / 2) ≤ e
    · refine Or.inr ⟨t,div_le_self ht.le ?_,le_rfl,h⟩
      exact one_le_pow₀ (by norm_num)
    rcases ih (t / 2) (by positivity) with hl | ⟨s,hs,hs',hf'⟩
    · left
      push_cast
      linarith
    · refine Or.inr ⟨s,?_,by linarith,hf'⟩
      convert hs using 1
      rw [pow_succ']
      ring

lemma scale_uniform {e t : ℝ} (he : 0 < e) (ht : 0 < t) :
    ∃ ρ > (0 : ℝ), ρ ≤ t ∧ ∀ F : ℝ → ℝ, (∀ r, 0 ≤ F r) → (∀ r, F r ≤ 1) →
      ∃ s, ρ ≤ s ∧ s ≤ t ∧ F s - F (s / 2) ≤ e := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (1 / e)
  rw [div_lt_iff₀ he] at hJ
  refine ⟨t / 2 ^ J,by positivity,div_le_self ht.le (one_le_pow₀ (by norm_num)),?_⟩
  intro F hn hb
  exact (scale_step F hn e J t ht).resolve_left (not_le.mpr (lt_of_le_of_lt (hb t) hJ))

namespace Model
variable {η : ℝ} (m : Model A η)

def len (p : Pair) := dist (m.u p.1) (m.u p.2)
def near (r : ℝ) (p : Pair) := hit (m.len p ≤ r)
def exc (s : ℝ) (q : Quad) := hit (m.len q.2 ≤ s ∧ s < m.len q.1)

lemma near_bounds (r : ℝ) : 0 ≤ P A (m.near r) ∧ P A (m.near r) ≤ 1 := by
  constructor
  · exact div_nonneg (sum_nonneg fun _ _ => hit_nn _) (sq_nonneg _)
  · exact (avg_mono (sq_nonneg _) (fun _ _ => hit_le _)).trans_eq (P_one m.ne)

lemma sep_point (s : ℝ) (q : Quad) (hq : q ∈ quads A) :
    m.exc s q ≤ 2 * m.near s q.2 - m.near (s / 2) (xy q) - m.near (s / 2) (wy q) := by
  obtain ⟨⟨x,w⟩,y,z⟩ := q
  obtain ⟨_,_,_,_,_,_,hx,hw⟩ := mem_quads.mp hq
  have h₁ := dist_triangle (m.u y) (m.u x) (m.u z)
  have h₂ := dist_triangle (m.u y) (m.u w) (m.u z)
  have h₃ := dist_triangle (m.u x) (m.u y) (m.u w)
  rw [dist_comm (m.u y) (m.u x), ← m.equid hx] at h₁
  rw [dist_comm (m.u y) (m.u w), ← m.equid hw] at h₂
  rw [dist_comm (m.u y) (m.u w)] at h₃
  simp only [exc,near,hit,len,xy,wy]
  split_ifs <;> grind

lemma separation (s e : ℝ) (hs : P A (m.near s) - P A (m.near (s / 2)) ≤ e) :
    S A (m.exc s) ≤ 2 * e + 2 * η := by
  have hm := avg_mono (show 0 ≤ 2 * (#A : ℝ)^2 by positivity) (m.sep_point s)
  rw [avg_sub,avg_sub,avg_mul] at hm
  have hb := (base_marginal m.gp).upper (m.near s) (fun _ _ => hit_nn _)
  have hx := (mixed_marginal m.gp).lower m.ne m.dense zero_le_one (m.near (s/2))
    (fun _ _ => hit_le _)
  have hw := (all_mixed m.gp).2.2.1.lower m.ne m.dense zero_le_one (m.near (s/2))
    (fun _ _ => hit_le _)
  unfold S at hb hx hw ⊢
  linarith only [hm,hb,hx,hw,hs]

end Model

lemma E_mono {f g : ℝ² → ℝ} (h : ∀ x ∈ A, f x ≤ g x) : E A f ≤ E A g :=
  avg_mono (by positivity) h

lemma P_mono {f g : Pair → ℝ} (h : ∀ x ∈ A ×ˢ A, f x ≤ g x) : P A f ≤ P A g :=
  avg_mono (sq_nonneg _) h

lemma S_mono {f g : Quad → ℝ} (h : ∀ x ∈ quads A, f x ≤ g x) : S A f ≤ S A g :=
  avg_mono (by positivity) h

lemma E_const (ha : A.Nonempty) (c : ℝ) : E A (fun _ => c) = c := by
  have hn : (0 : ℝ) < #A := by exact_mod_cast card_pos.mpr ha
  simp only [E,avg,sum_const,nsmul_eq_mul]
  field_simp

lemma P_iter (f : Pair → ℝ) : P A f = E A (fun x => E A (fun y => f (x,y))) := by
  unfold P E avg
  rw [sum_product, ← sum_div, div_div, sq]

lemma P_left (ha : A.Nonempty) (f : ℝ² → ℝ) : P A (fun p => f p.1) = E A f := by
  simp only [P_iter,E_const ha]

lemma P_right (ha : A.Nonempty) (f : ℝ² → ℝ) : P A (fun p => f p.2) = E A f := by
  simp only [P_iter,E_const ha]

lemma diff_bound (ha : A.Nonempty) (f : ℝ² → ℝ) :
    P A (fun p => (f p.1 - f p.2)^2) ≤ 4 * E A (fun x => (f x)^2) := by
  calc
    _ ≤ P A (fun p => 2 * (f p.1)^2 + 2 * (f p.2)^2) := by
      apply P_mono
      intro p _
      linarith only [sq_nonneg (f p.1 + f p.2)]
    _ = _ := by
      unfold P
      rw [avg_add,avg_mul,avg_mul]
      have h₁ := P_left ha (fun x => (f x)^2)
      have h₂ := P_right ha (fun x => (f x)^2)
      unfold P at h₁ h₂
      rw [h₁,h₂]
      ring

def rot (b : ℝ²) : ℝ² := !₂[-b 1, b 0]

lemma inner2 (x y : ℝ²) : ⟪x,y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two,mul_comm]

lemma norm2 (x : ℝ²) : ‖x‖^2 = (x 0)^2 + (x 1)^2 := by
  simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]

lemma rot_norm (x : ℝ²) : ‖rot x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm2,norm2]
  simp [rot,add_comm]

lemma pyth (a b : ℝ²) : ⟪b,a⟫^2 + ⟪rot b,a⟫^2 = ‖a‖^2 * ‖b‖^2 := by
  simp [inner2,norm2,rot]
  ring

lemma cross_identity {a v : ℝ²} (ho : ⟪a,v⟫ = 0) (b : ℝ²) :
    ⟪rot b,a⟫^2 * ‖v‖^2 = ‖a‖^2 * ⟪b,v⟫^2 := by
  have h : ⟪rot b,a⟫^2 * ‖v‖^2 - ‖a‖^2 * ⟪b,v⟫^2 =
      ⟪a,v⟫ * (‖b‖^2 * ⟪a,v⟫ - 2 * ⟪b,a⟫ * ⟪b,v⟫) := by
    simp [inner2,norm2,rot]
    ring
  rw [ho,zero_mul] at h
  exact sub_eq_zero.mp h

namespace Model
variable {η : ℝ} (m : Model A η)

def V := E A (fun x => ‖m.u x‖^2)
def plane (b : ℝ²) (x : ℝ²) := ⟪b,m.u x⟫
def vec (p : Pair) := m.u p.1 - m.u p.2
def proj (b : ℝ²) (p : Pair) := ⟪b,m.vec p⟫^2

lemma norm_vec (p : Pair) : ‖m.vec p‖ = m.len p := (dist_eq_norm _ _).symm

lemma len_le {p : Pair} (hp : p ∈ A ×ˢ A) : m.len p ≤ 6 :=
  m.diam _ (mem_product.mp hp).1 _ (mem_product.mp hp).2

lemma mean_zero (b : ℝ²) : E A (m.plane b) = 0 := by
  simp only [E,avg,plane,← inner_sum,m.center,inner_zero_right,zero_div]

lemma second : P A (fun p => m.len p ^ 2) = 2 * m.V := by
  rw [P_iter]
  simp only [len,sq_dist]
  have hm (b : ℝ²) : avg A (#A : ℝ) (fun x => ⟪b,m.u x⟫) = 0 := m.mean_zero b
  have hc (c : ℝ) : avg A (#A : ℝ) (fun _ => c) = c := E_const m.ne c
  unfold E V
  simp only [E,avg_add,avg_sub,avg_mul,hm,hc,mul_zero,sub_zero]
  ring

lemma V_lower : 1 / 10 ≤ m.V := by
  have h : P A (fun p => hit (1 ≤ m.len p)) ≤ P A (fun p => m.len p^2) := by
    apply P_mono
    intro p _
    unfold hit
    split
    · exact one_le_pow₀ (by assumption)
    · exact sq_nonneg _
  have ht : 1 / 5 ≤ P A (fun p => hit (1 ≤ m.len p)) := m.tail
  rw [m.second] at h
  linarith

lemma orthogonal {q : Quad} (hq : q ∈ quads A) : ⟪m.vec q.1,m.vec q.2⟫ = 0 := by
  obtain ⟨_,_,_,_,_,_,hx,hw⟩ := mem_quads.mp hq
  rw [vec,vec,inner_sub_right,ortho (m.equid hw) (m.equid hx),sub_self]

lemma projected_bound (b : ℝ²) : P A (m.proj b) ≤ 4 * E A (fun x => (m.plane b x)^2) := by
  unfold proj
  simpa only [vec,inner_sub_right,plane] using diff_bound m.ne (m.plane b)

lemma plane_identity (b : ℝ²) {q : Quad} (hq : q ∈ quads A) :
    m.len q.1^2 * m.len q.2^2 * ‖b‖^2 =
      m.len q.1^2 * m.proj b q.2 + m.len q.2^2 * m.proj b q.1 := by
  unfold proj
  rw [← m.norm_vec,← m.norm_vec]
  have e := cross_identity (m.orthogonal hq) b
  linear_combination e - ‖m.vec q.2‖^2 * pyth (m.vec q.1) b

lemma plane_point (b : ℝ²) {ρ s : ℝ} (hp : 0 < ρ) (hs : ρ ≤ s) (ht : s ≤ 1/2)
    (q : Quad) (hq : q ∈ quads A) :
    ρ^2 * ‖b‖^2 * (hit (1 ≤ m.len q.1) - m.exc s q) ≤
      36 * (m.proj b q.1 + m.proj b q.2) := by
  have hp₁ : 0 ≤ m.proj b q.1 := sq_nonneg _
  have hp₂ : 0 ≤ m.proj b q.2 := sq_nonneg _
  by_cases h : 1 ≤ m.len q.1 ∧ s < m.len q.2
  · have h₁ := m.len_le ((apex_marginal m.gp).1 q hq)
    have h₂ := m.len_le ((base_marginal m.gp).1 q hq)
    have e₁ : m.len q.1^2 ≤ 36 := by nlinarith [h.1]
    have e₂ : m.len q.2^2 ≤ 36 := by nlinarith [h.2]
    have lo := mul_le_mul (one_le_pow₀ h.1 (n := 2))
      (pow_le_pow_left₀ hp.le (hs.trans h.2.le) 2) (sq_nonneg _) (sq_nonneg _)
    simp only [exc,hit,if_pos h.1,not_le.mpr h.2,false_and,if_false,sub_zero,mul_one]
    linarith only [mul_le_mul_of_nonneg_right lo (sq_nonneg ‖b‖),m.plane_identity b hq,
      mul_le_mul_of_nonneg_right e₁ hp₂,mul_le_mul_of_nonneg_right e₂ hp₁]
  · have he : hit (1 ≤ m.len q.1) - m.exc s q ≤ 0 := by
      unfold exc hit
      split_ifs <;> grind
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) he) (by positivity)

end Model

namespace Model
variable {η : ℝ} (m : Model A η)

def Planar (κ : ℝ) : Prop :=
  ∀ b : ℝ², κ * ‖b‖^2 ≤ E A (fun x => (m.plane b x)^2)

lemma planar_of_scale {ρ s : ℝ} (hp : 0 < ρ) (hs : ρ ≤ s) (ht : s ≤ 1/2)
    (he : P A (m.near s) - P A (m.near (s/2)) ≤ 1 / 100) :
    m.Planar (ρ^2 / 3000) := by
  intro b
  let far := fun p => hit (1 ≤ m.len p)
  have hf := (apex_marginal m.gp).lower m.ne m.dense zero_le_one far (fun _ _ => hit_le _)
  have hl : 1 / 5 ≤ P A far := m.tail
  have he' : 1 / 8 ≤ S A (fun q => far q.1) - S A (m.exc s) := by
    linarith only [m.small,m.separation s _ he,hf,hl]
  have hb := (base_marginal m.gp).upper (m.proj b) (fun _ _ => sq_nonneg _)
  have ha := (apex_marginal m.gp).upper (m.proj b) (fun _ _ => sq_nonneg _)
  have h := S_mono (m.plane_point b hp hs ht)
  unfold S at h he' ha hb
  rw [avg_mul,avg_sub,avg_mul,avg_add] at h
  unfold far at he'
  linarith only [mul_le_mul_of_nonneg_left he' (show 0 ≤ ρ^2 * ‖b‖^2 by positivity),
    h,hb,ha,m.projected_bound b,mul_nonneg (sq_nonneg ρ) (sq_nonneg ‖b‖)]

theorem planar_uniform :
    ∃ κ > (0 : ℝ), κ ≤ 1 ∧ ∀ {B : Finset ℝ²} {θ : ℝ} (n : Model B θ), n.Planar κ := by
  obtain ⟨ρ,hp,ht,hu⟩ := scale_uniform (by norm_num : (0 : ℝ) < 1/100) (by norm_num : (0 : ℝ) < 1/2)
  refine ⟨ρ^2 / 3000,by positivity,by nlinarith,?_⟩
  intro B θ n
  obtain ⟨s,hs,hs',he⟩ := hu (fun r => P B (n.near r))
    (fun r => (n.near_bounds r).1) (fun r => (n.near_bounds r).2)
  exact n.planar_of_scale hp hs hs' he

end Model

namespace Model
variable {η : ℝ} (m : Model A η)

def lift (b : ℝ²) (c : ℝ) (x : ℝ²) := m.plane b x + c * (‖m.u x‖^2 - m.V)
def tilt (b : ℝ²) (c : ℝ) (x : ℝ²) := b + (2 * c) • m.u x
def detSq (b : ℝ²) (c : ℝ) (p : Pair) := ⟪rot (m.tilt b c p.1),m.vec p⟫^2

lemma tilt_mean (b : ℝ²) (c : ℝ) :
    E A (fun x => ‖m.tilt b c x‖^2) = ‖b‖^2 + 4 * c^2 * m.V := by
  have e (x : ℝ²) : ‖m.tilt b c x‖^2 =
      ‖b‖^2 + (4 * c) * m.plane b x + (4 * c^2) * ‖m.u x‖^2 := by
    rw [tilt,norm_add_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
      plane]
    ring
  have hc := E_const m.ne (‖b‖^2)
  have hz := m.mean_zero b
  unfold E at hc hz ⊢
  simp only [e,avg_add,avg_mul,hc,hz,mul_zero,add_zero]
  rfl

lemma shifted (b : ℝ²) (r : ℝ) :
    E A (fun y => (r - m.plane b y)^2) = r^2 + E A (fun y => (m.plane b y)^2) := by
  have e (y : ℝ²) : (r - m.plane b y)^2 = r^2 - (2 * r) * m.plane b y + (m.plane b y)^2 := by ring
  have hc := E_const m.ne (r^2)
  have hz := m.mean_zero b
  unfold E at hc hz ⊢
  simp only [e,avg_add,avg_sub,avg_mul,hc,hz,mul_zero,sub_zero]

lemma det_lower {κ : ℝ} (hk : 0 < κ) (hp : m.Planar κ) (b : ℝ²) (c : ℝ) :
    κ / 4 * (‖b‖^2 + c^2) ≤ P A (m.detSq b c) := by
  rw [P_iter]
  calc
    _ ≤ κ * E A (fun x => ‖m.tilt b c x‖^2) := by
      rw [m.tilt_mean,div_mul_eq_mul_div, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ hk.le
      linarith only [mul_le_mul_of_nonneg_left m.V_lower (sq_nonneg c), sq_nonneg c, sq_nonneg ‖b‖]
    _ = E A (fun x => κ * ‖m.tilt b c x‖^2) := avg_mul κ |>.symm
    _ ≤ _ := by
      apply E_mono
      intro x _
      let a := rot (m.tilt b c x)
      have h := hp a
      rw [show ‖a‖ = ‖m.tilt b c x‖ from rot_norm _] at h
      simp only [detSq,vec,inner_sub_right]
      change _ ≤ E A (fun y => (m.plane a x - m.plane a y)^2)
      rw [m.shifted]
      exact h.trans (le_add_of_nonneg_left (sq_nonneg _))

end Model

namespace Model
variable {η : ℝ} (m : Model A η)

lemma tilt_upper (b : ℝ²) (c : ℝ) {x : ℝ²} (hx : x ∈ A) :
    ‖m.tilt b c x‖^2 ≤ 300 * (‖b‖^2 + c^2) := by
  have h := norm_add_le b ((2*c) • m.u x)
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  have h' : ‖m.tilt b c x‖ ≤ ‖b‖ + 12 * |c| := by
    unfold tilt
    linarith only [h,mul_le_mul_of_nonneg_left (m.bound x hx) (abs_nonneg c)]
  have e := pow_le_pow_left₀ (norm_nonneg _) h' 2
  linarith only [e,sq_nonneg (‖b‖ - 12 * |c|),sq_abs c,sq_nonneg c,sq_nonneg ‖b‖]

lemma det_bound (b : ℝ²) (c : ℝ) {p : Pair} (hp : p ∈ A ×ˢ A) :
    m.detSq b c p ≤ 300 * (‖b‖^2 + c^2) * m.len p^2 := by
  have h := pyth (m.vec p) (m.tilt b c p.1)
  rw [m.norm_vec] at h
  unfold detSq
  linarith only [h,sq_nonneg ⟪m.tilt b c p.1,m.vec p⟫,
    mul_le_mul_of_nonneg_right (m.tilt_upper b c (mem_product.mp hp).1) (sq_nonneg (m.len p))]

lemma det_max (b : ℝ²) (c : ℝ) {p : Pair} (hp : p ∈ A ×ˢ A) :
    m.detSq b c p ≤ 11000 * (‖b‖^2 + c^2) := by
  have he : m.len p^2 ≤ 36 := by
    have hn : 0 ≤ m.len p := dist_nonneg
    nlinarith [m.len_le hp]
  linarith only [m.det_bound b c hp,
    mul_le_mul_of_nonneg_left he (add_nonneg (sq_nonneg ‖b‖) (sq_nonneg c)),
    sq_nonneg ‖b‖,sq_nonneg c]

lemma lift_identity (b : ℝ²) (c : ℝ) {q : Quad} (hq : q ∈ quads A) :
    m.detSq b c q.1 * m.len q.2^2 =
      m.len q.1^2 * (m.lift b c q.2.1 - m.lift b c q.2.2)^2 := by
  have he := m.equid (mem_quads.mp hq).2.2.2.2.2.2.1
  have h : ⟪m.tilt b c q.1.1,m.vec q.2⟫ = m.lift b c q.2.1 - m.lift b c q.2.2 := by
    rw [tilt,vec,inner_add_left,real_inner_smul_left,inner_sub_right,inner_sub_right,
      lift,lift,plane,plane]
    have e := congrArg (fun r : ℝ => r^2) he
    rw [sq_dist,sq_dist] at e
    linear_combination -c * e
  rw [← h,← m.norm_vec,← m.norm_vec]
  exact cross_identity (m.orthogonal hq) _

end Model

namespace Model
variable {η : ℝ} (m : Model A η)

def diffSq (b : ℝ²) (c : ℝ) (p : Pair) := (m.lift b c p.1 - m.lift b c p.2)^2

lemma det_point (b : ℝ²) (c : ℝ) {ρ s t : ℝ} (hr : 0 < ρ) (hs : ρ ≤ s) (ht : s ≤ t)
    (q : Quad) (hq : q ∈ quads A) :
    m.detSq b c q.1 ≤ (36 / ρ^2) * m.diffSq b c q.2 +
      300 * (‖b‖^2 + c^2) * t^2 + (11000 * (‖b‖^2 + c^2)) * m.exc s q := by
  have ha := (apex_marginal m.gp).1 q hq
  have hd : 0 ≤ m.diffSq b c q.2 := sq_nonneg _
  have he : 0 ≤ m.exc s q := hit_nn _
  by_cases h : m.len q.2 ≤ s
  · by_cases hl : m.len q.1 ≤ s
    · have hm := m.det_bound b c ha
      have hn : 0 ≤ m.len q.1 := dist_nonneg
      exact le_trans (hm.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hn (hl.trans ht) 2) (by positivity)))
        ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
    · rw [show m.exc s q = 1 by simp [exc,hit,h,lt_of_not_ge hl]]
      rw [mul_one]
      exact (m.det_max b c ha).trans (le_add_of_nonneg_left (by positivity))
  · refine le_trans ?_ ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity)))
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have hn : 0 ≤ m.len q.1 := dist_nonneg
    have hl : m.len q.1^2 ≤ 36 := by nlinarith [m.len_le ha]
    calc
      _ ≤ m.detSq b c q.1 * m.len q.2^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (hs.trans (lt_of_not_ge h).le) 2)
          (sq_nonneg _)
      _ = m.len q.1^2 * m.diffSq b c q.2 := m.lift_identity b c hq
      _ ≤ _ := mul_le_mul_of_nonneg_right hl hd

end Model

namespace Model
variable {η : ℝ} (m : Model A η)

include m in
lemma total_le : S A (fun _ => 1) ≤ 1 :=
  ((base_marginal m.gp).upper (fun _ => 1) (fun _ _ => zero_le_one)).trans_eq (P_one m.ne)

lemma det_upper (b : ℝ²) (c : ℝ) {ρ s t e : ℝ} (hr : 0 < ρ) (hs : ρ ≤ s) (ht : s ≤ t)
    (he : P A (m.near s) - P A (m.near (s/2)) ≤ e) :
    P A (m.detSq b c) ≤ 144 / ρ^2 * E A (fun x => (m.lift b c x)^2) +
      (300 * t^2 + 11000 * (2 * e + 3 * η)) * (‖b‖^2 + c^2) := by
  let L := ‖b‖^2 + c^2
  have hL : 0 ≤ L := by unfold L; positivity
  have hl := (apex_marginal m.gp).lower m.ne m.dense (show 0 ≤ 11000 * L by positivity)
    (m.detSq b c) (fun _ hp => m.det_max b c hp)
  have hu := (base_marginal m.gp).upper (m.diffSq b c) (fun _ _ => sq_nonneg _)
  have hd : P A (m.diffSq b c) ≤ 4 * E A (fun x => (m.lift b c x)^2) :=
    diff_bound m.ne (m.lift b c)
  have h₁ := mul_le_mul_of_nonneg_left (hu.trans hd) (show 0 ≤ 36 / ρ^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left m.total_le (show 0 ≤ 300 * L * t^2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (m.separation s e he) (show 0 ≤ 11000 * L by positivity)
  have h := S_mono (m.det_point b c hr hs ht)
  unfold S at h hl h₁ h₂ h₃
  rw [avg_add,avg_add,avg_mul (36 / ρ^2),avg_const (300 * (‖b‖^2 + c^2) * t^2),
    avg_mul (11000 * (‖b‖^2 + c^2))] at h
  unfold L at hl h₂ h₃
  rw [div_eq_mul_inv (144 : ℝ)]
  simp only [div_eq_mul_inv (36 : ℝ)] at h h₁
  linarith only [hl,h,h₁,h₂,h₃]

def Lifted (γ : ℝ) : Prop := ∀ b : ℝ², ∀ c : ℝ,
  γ * (‖b‖^2 + c^2) ≤ E A (fun x => (m.lift b c x)^2)

lemma lifted_of_scale {κ ρ s : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1) (hp : m.Planar κ)
    (hr : 0 < ρ) (hs : ρ ≤ s) (ht : s ≤ κ / 100) (hη : η ≤ κ / 1000000)
    (he : P A (m.near s) - P A (m.near (s/2)) ≤ κ / 1000000) :
    m.Lifted (κ * ρ^2 / 1000) := by
  intro b c
  have h := (m.det_lower hk hp b c).trans (m.det_upper b c hr hs ht he)
  have herror : 300 * (κ / 100)^2 + 11000 * (2 * (κ / 1000000) + 3 * η) ≤ κ / 10 := by
    nlinarith
  have hL : 0 ≤ ‖b‖^2 + c^2 := by positivity
  have h' : (κ / 4 - κ / 10) * (‖b‖^2 + c^2) ≤
      144 / ρ^2 * E A (fun x => (m.lift b c x)^2) := by
    linarith only [h,mul_le_mul_of_nonneg_right herror hL]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h'
  linarith only [h',mul_nonneg (mul_nonneg hk.le (sq_nonneg ρ)) hL]

theorem lifted_uniform :
    ∃ ε > (0 : ℝ), ∃ γ > (0 : ℝ), γ ≤ 1 ∧
      ∀ {B : Finset ℝ²} {θ : ℝ} (n : Model B θ), θ ≤ ε → n.Lifted γ := by
  obtain ⟨κ,hk,hk',hp⟩ := planar_uniform
  obtain ⟨ρ,hr,ht,hu⟩ := scale_uniform (by positivity : 0 < κ / 1000000) (by positivity : 0 < κ / 100)
  refine ⟨κ / 1000000,by positivity,κ * ρ^2 / 1000,by positivity,?_,?_⟩
  · have hρ : ρ^2 ≤ 1 := by nlinarith
    nlinarith
  intro B θ n hθ
  obtain ⟨s,hs,hs',he⟩ := hu (fun r => P B (n.near r))
    (fun r => (n.near_bounds r).1) (fun r => (n.near_bounds r).2)
  exact n.lifted_of_scale hk hk' (hp n) hr hs hs' hθ he

end Model

/- ## Equal-distance classes and energy -/

def size (A : Finset ℝ²) (p : Pair) : ℝ := #(sphereClass A p.1 p.2)
def circles (A : Finset ℝ²) (f : ℝ² → ℝ) (p : Pair) : ℝ :=
  (∑ z ∈ sphereClass A p.1 p.2, f z) / size A p
def mult (A : Finset ℝ²) (p : Pair) : ℝ :=
  if p.1 = p.2 then 0 else #(apices A p)

lemma self_mem {x y : ℝ²} (hy : y ∈ A) : y ∈ sphereClass A x y := mem_filter.mpr ⟨hy,rfl⟩

lemma size_ge {p : Pair} (hp : p ∈ A ×ˢ A) : 1 ≤ size A p := by
  have h : 1 ≤ #(sphereClass A p.1 p.2) := card_pos.mpr ⟨_,self_mem (mem_product.mp hp).2⟩
  unfold size
  exact_mod_cast h

lemma size_le (h : InGeneralPosition A) (p : Pair) : size A p ≤ 3 := by
  unfold size
  exact_mod_cast class_bound h p.1 p.2

lemma mult_le (h : InGeneralPosition A) (p : Pair) : mult A p ≤ 2 := by
  unfold mult
  split
  · norm_num
  next he => exact_mod_cast (show #(apices A p) ≤ 2 from bisector_bound h.1 he)

lemma mult_lower {η : ℝ} (h : InGeneralPosition A) (hd : Dense A η) :
    2 * (1 - η) ≤ P A (mult A) := by
  have hm : ∀ q ∈ quads A, q.2 ∈ A ×ˢ A := (base_marginal h).1
  have hb : ∑ q ∈ quads A, (1:ℝ) ≤ ∑ p ∈ A ×ˢ A, mult A p := by
    rw [← sum_fiberwise_of_maps_to hm]
    apply sum_le_sum
    intro p hp
    rw [sum_const,nsmul_eq_mul,mul_one]
    unfold mult
    split
    next he =>
      have h0 : ((quads A).filter fun q => q.2 = p) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro q hq
        obtain ⟨hq',eq⟩ := mem_filter.mp hq
        have e : q.2 ∈ A.offDiag := (mem_product.mp (mem_filter.mp hq').1).2
        rw [eq,mem_offDiag] at e
        exact e.2.2 he
      simp [h0]
    next he =>
      obtain ⟨hx,hy⟩ := mem_product.mp hp
      rw [base_fiber A p (mem_offDiag.mpr ⟨hx,hy,he⟩)]
      have hc : #(apices A p) ≤ 2 := bisector_bound h.1 he
      apply Nat.cast_le.mpr
      rw [offDiag_card]
      interval_cases #(apices A p) <;> decide
  have he : 2 * S A (fun _ => 1) = (∑ _q ∈ quads A, (1:ℝ)) / (#A : ℝ)^2 := by
    unfold S avg
    rw [← div_div, ← mul_div_assoc, mul_div_cancel₀ _ two_ne_zero]
  exact (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2)).trans
    (he.le.trans (div_le_div_of_nonneg_right hb (sq_nonneg _)))

lemma circles_mul (f : ℝ² → ℝ) {p : Pair} (hp : p ∈ A ×ˢ A) :
    size A p * circles A f p = ∑ z ∈ sphereClass A p.1 p.2, f z := by
  unfold circles
  exact mul_div_cancel₀ _ (ne_of_gt (lt_of_lt_of_le zero_lt_one (size_ge hp)))

lemma class_exchange (x : ℝ²) (F : ℝ² → ℝ² → ℝ) :
    ∑ y ∈ A, ∑ z ∈ sphereClass A x y, F y z =
    ∑ z ∈ A, ∑ y ∈ sphereClass A x z, F y z := by
  simp only [sphereClass,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  by_cases h : dist x y = dist x z <;> simp [h, eq_comm]

lemma energy_row (f : ℝ² → ℝ) (x : ℝ²) (hx : x ∈ A) :
    ∑ y ∈ A, size A (x,y) * (circles A f (x,y))^2 =
    ∑ y ∈ A, ∑ z ∈ sphereClass A x y, f y * f z := by
  calc
    _ = ∑ y ∈ A, ∑ z ∈ sphereClass A x y, circles A f (x,y) * f z := by
      apply sum_congr rfl
      intro y hy
      have h := circles_mul f (p := (x,y)) (mem_product.mpr ⟨hx,hy⟩)
      dsimp only at h
      rw [← mul_sum, ← h]
      ring
    _ = ∑ z ∈ A, ∑ y ∈ sphereClass A x z, circles A f (x,y) * f z :=
      class_exchange x (fun y z => circles A f (x,y) * f z)
    _ = _ := by
      apply sum_congr rfl
      intro z hz
      calc
        _ = ∑ _y ∈ sphereClass A x z, circles A f (x,z) * f z := by
          apply sum_congr rfl
          intro y hy
          simp only [circles,size,sphereClass,(mem_filter.mp hy).2]
        _ = _ := by
          rw [sum_const,nsmul_eq_mul,← mul_sum]
          have h := circles_mul f (p := (x,z)) (mem_product.mpr ⟨hx,hz⟩)
          dsimp only at h
          change size A (x,z) * _ = _
          rw [← h]
          ring

lemma apex_sum (A : Finset ℝ²) (F : Pair → ℝ) :
    ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ sphereClass A x y, F (y,z) =
      (#A : ℝ) * ∑ y ∈ A, F (y,y) + ∑ p ∈ A ×ˢ A, mult A p * F p := by
  simp only [sphereClass,sum_filter]
  rw [sum_comm, mul_sum, sum_product, ← sum_add_distrib]
  apply sum_congr rfl
  intro y hy
  rw [sum_comm]
  have diag : (#A : ℝ) * F (y,y) =
      ∑ z ∈ A, if y = z then (#A : ℝ) * F (y,z) else 0 := by simp [hy]
  rw [diag,← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  by_cases he : y = z
  · subst z
    simp [mult]
  · simp only [mult,if_neg he,zero_add]
    rw [show apices A (y,z) = A.filter (fun x => dist x z = dist x y) by
      simp [apices,eq_comm]]
    rw [← nsmul_eq_mul,← sum_const,sum_filter]

lemma energy_id (f : ℝ² → ℝ) (ha : A.Nonempty) :
    P A (fun p => size A p * (circles A f p)^2) =
      E A (fun y => (f y)^2) + P A (fun p => mult A p * (f p.1 * f p.2)) := by
  have hn : (0 : ℝ) < #A := by exact_mod_cast card_pos.mpr ha
  unfold P E avg
  rw [sum_product, sum_congr rfl (fun x hx => energy_row f x hx),
    apex_sum A (fun p => f p.1 * f p.2),add_div]
  congr 1
  simp only [sq]
  field_simp

lemma circles_const_on (f : ℝ² → ℝ) (c : ℝ) {p : Pair} (hp : p ∈ A ×ˢ A)
    (h : ∀ z ∈ sphereClass A p.1 p.2, f z = c) : circles A f p = c := by
  have hpos : (0 : ℝ) < size A p := lt_of_lt_of_le zero_lt_one (size_ge hp)
  unfold circles
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul]
  change size A p * c / size A p = c
  field_simp [hpos.ne']

lemma circles_add (f g : ℝ² → ℝ) (p : Pair) :
    circles A (fun z => f z + g z) p = circles A f p + circles A g p := by
  simp only [circles, sum_add_distrib, add_div]

lemma circles_smul (c : ℝ) (f : ℝ² → ℝ) (p : Pair) :
    circles A (fun z => c * f z) p = c * circles A f p := by
  simp only [circles, ← mul_sum, mul_div_assoc]

lemma circles_ge (f : ℝ² → ℝ) (c : ℝ) {p : Pair} (hp : p ∈ A ×ˢ A)
    (h : ∀ z ∈ sphereClass A p.1 p.2, c ≤ f z) : c ≤ circles A f p := by
  have hpos : (0 : ℝ) < size A p := lt_of_lt_of_le zero_lt_one (size_ge hp)
  unfold circles
  rw [le_div_iff₀ hpos]
  calc
    c * size A p = ∑ _z ∈ sphereClass A p.1 p.2, c := by
      rw [sum_const, nsmul_eq_mul, mul_comm]; rfl
    _ ≤ _ := sum_le_sum h

lemma size_mean (ha : A.Nonempty) : P A (size A) = 1 + P A (mult A) := by
  have h := energy_id (fun _ => (1 : ℝ)) ha
  have h1 : P A (fun p => size A p * (circles A (fun _ => (1 : ℝ)) p)^2) = P A (size A) := by
    unfold P avg
    congr 1
    refine sum_congr rfl fun p hp => ?_
    dsimp only
    rw [circles_const_on _ 1 hp (fun _ _ => rfl)]
    ring
  rw [h1, E_const ha] at h
  simpa using h

lemma size_deficit {η : ℝ} (h : InGeneralPosition A) (ha : A.Nonempty) (hd : Dense A η) :
    P A (fun p => 3 - size A p) ≤ 2 * η := by
  have h1 : P A (fun p => 3 - size A p) = 3 - P A (size A) := by
    unfold P
    rw [avg_sub, avg_const 3]
    have hP := P_one ha
    unfold P at hP
    rw [hP, mul_one]
  linarith only [h1, size_mean ha, mult_lower h hd]

lemma P_mul_indep (f : ℝ² → ℝ) (hf : E A f = 0) :
    P A (fun p => f p.1 * f p.2) = 0 := by
  rw [P_iter]
  have h (x : ℝ²) : E A (fun y => f x * f y) = 0 := by
    unfold E at hf ⊢
    rw [avg_mul, hf, mul_zero]
  rw [show (fun x => E A (fun y => f x * f y)) = fun _ => 0 from funext h]
  simp [E, avg]

/- ## Orthonormal frame and energy bounds -/

namespace Model
variable {η : ℝ} (m : Model A η)

lemma V_le : m.V ≤ 36 := by
  calc
    m.V ≤ E A (fun _ => (36 : ℝ)) :=
      E_mono fun x hx => by nlinarith [m.bound x hx, norm_nonneg (m.u x)]
    _ = 36 := E_const m.ne 36

lemma lift_mean (b : ℝ²) (c : ℝ) : E A (m.lift b c) = 0 := by
  have hc := E_const m.ne m.V
  have hm := m.mean_zero b
  unfold E at hm hc ⊢
  unfold lift
  rw [avg_add, avg_mul, avg_sub, hm, hc]
  change 0 + c * (m.V - m.V) = 0
  ring

lemma lift_add (b₁ b₂ : ℝ²) (c₁ c₂ : ℝ) (x : ℝ²) :
    m.lift (b₁ + b₂) (c₁ + c₂) x = m.lift b₁ c₁ x + m.lift b₂ c₂ x := by
  unfold lift plane
  rw [inner_add_left]
  ring

lemma lift_sub (b₁ b₂ : ℝ²) (c₁ c₂ : ℝ) (x : ℝ²) :
    m.lift (b₁ - b₂) (c₁ - c₂) x = m.lift b₁ c₁ x - m.lift b₂ c₂ x := by
  unfold lift plane
  rw [inner_sub_left]
  ring

lemma lift_smul (r : ℝ) (b : ℝ²) (c : ℝ) (x : ℝ²) :
    m.lift (r • b) (r * c) x = r * m.lift b c x := by
  unfold lift plane
  rw [real_inner_smul_left]
  ring

lemma lift_sq_bound {γ : ℝ} (hγ : 0 < γ) (hl : m.Lifted γ) (b : ℝ²) (c : ℝ)
    (hn : E A (fun x => (m.lift b c x)^2) = 1) {x : ℝ²} (hx : x ∈ A) :
    (m.lift b c x)^2 ≤ 2600 / γ := by
  have hb : ‖b‖^2 + c^2 ≤ 1 / γ := (le_div_iff₀ hγ).mpr (by linarith [hl b c, hn])
  have hinner : ⟪b, m.u x⟫^2 ≤ 36 * ‖b‖^2 := by
    have h1 := abs_real_inner_le_norm b (m.u x)
    have h2 : ‖b‖ * ‖m.u x‖ ≤ 6 * ‖b‖ := by nlinarith [m.bound x hx, norm_nonneg b]
    have h3 := pow_le_pow_left₀ (abs_nonneg _) (h1.trans h2) 2
    rw [sq_abs] at h3
    linarith
  have hu2 : (‖m.u x‖^2 - m.V)^2 ≤ 1296 := by
    have h1 : ‖m.u x‖^2 ≤ 36 := by nlinarith [m.bound x hx, norm_nonneg (m.u x)]
    nlinarith [m.V_lower, m.V_le, sq_nonneg ‖m.u x‖]
  have hsum : (m.lift b c x)^2 ≤ 2 * ⟪b, m.u x⟫^2 + 2 * c^2 * (‖m.u x‖^2 - m.V)^2 := by
    unfold lift plane
    linarith [sq_nonneg (⟪b, m.u x⟫ - c * (‖m.u x‖^2 - m.V))]
  have h2600 : (m.lift b c x)^2 ≤ 2600 * (‖b‖^2 + c^2) := by
    nlinarith [hinner, mul_le_mul_of_nonneg_left hu2 (sq_nonneg c), sq_nonneg ‖b‖, sq_nonneg c]
  have hmul := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2600)
  linarith [h2600, hmul, show 2600 * (1 / γ) = 2600 / γ by ring]

lemma lift_lip {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hl : m.Lifted γ) (b : ℝ²) (c : ℝ)
    (hn : E A (fun x => (m.lift b c x)^2) = 1) {x y : ℝ²} (hx : x ∈ A) (hy : y ∈ A) :
    |m.lift b c x - m.lift b c y| ≤ (100 / γ) * dist (m.u x) (m.u y) := by
  have hb : ‖b‖^2 + c^2 ≤ 1 / γ := (le_div_iff₀ hγ).mpr (by linarith [hl b c, hn])
  have hdiff : m.lift b c x - m.lift b c y =
      ⟪b, m.u x - m.u y⟫ + c * (‖m.u x‖^2 - ‖m.u y‖^2) := by
    unfold lift plane
    rw [inner_sub_right]
    ring
  have h1 : ⟪b, m.u x - m.u y⟫^2 ≤ ‖b‖^2 * dist (m.u x) (m.u y)^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm b (m.u x - m.u y)) 2
    rw [sq_abs, mul_pow, ← dist_eq_norm] at h
    exact h
  have h2 : (‖m.u x‖^2 - ‖m.u y‖^2)^2 ≤ 144 * dist (m.u x) (m.u y)^2 := by
    have habs : |‖m.u x‖ - ‖m.u y‖| ≤ dist (m.u x) (m.u y) := by
      rw [dist_eq_norm]
      exact abs_norm_sub_norm_le _ _
    have hsq : (‖m.u x‖ - ‖m.u y‖)^2 ≤ dist (m.u x) (m.u y)^2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hadd : (‖m.u x‖ + ‖m.u y‖)^2 ≤ 144 := by
      nlinarith [m.bound x hx, m.bound y hy, norm_nonneg (m.u x), norm_nonneg (m.u y)]
    have hfac : (‖m.u x‖^2 - ‖m.u y‖^2)^2 = (‖m.u x‖ - ‖m.u y‖)^2 * (‖m.u x‖ + ‖m.u y‖)^2 := by
      ring
    rw [hfac]
    nlinarith [mul_le_mul hsq hadd (sq_nonneg _) (sq_nonneg _)]
  have h3 : (m.lift b c x - m.lift b c y)^2 ≤
      2 * ⟪b, m.u x - m.u y⟫^2 + 2 * c^2 * (‖m.u x‖^2 - ‖m.u y‖^2)^2 := by
    rw [hdiff]
    linarith [sq_nonneg (⟪b, m.u x - m.u y⟫ - c * (‖m.u x‖^2 - ‖m.u y‖^2))]
  have h4 : (m.lift b c x - m.lift b c y)^2 ≤ 288 * (‖b‖^2 + c^2) * dist (m.u x) (m.u y)^2 := by
    nlinarith [h1, h2, h3, sq_nonneg ‖b‖, sq_nonneg c, sq_nonneg (dist (m.u x) (m.u y))]
  have h5 : 288 * (‖b‖^2 + c^2) ≤ (100 / γ)^2 := by
    have h288 : 288 / γ ≤ (100 / γ)^2 := by
      rw [div_pow, div_le_div_iff₀ hγ (sq_pos_of_pos hγ)]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 288)
    linarith [hmul, h288, show 288 * (1 / γ) = 288 / γ by ring]
  have hsq : |m.lift b c x - m.lift b c y|^2 ≤ ((100 / γ) * dist (m.u x) (m.u y))^2 := by
    rw [sq_abs, mul_pow]
    exact h4.trans (mul_le_mul_of_nonneg_right h5 (sq_nonneg _))
  nlinarith [abs_nonneg (m.lift b c x - m.lift b c y),
    show 0 ≤ (100 / γ) * dist (m.u x) (m.u y) by positivity, hsq]

structure Frame (M : ℝ) where
  f₁ : ℝ² → ℝ
  f₂ : ℝ² → ℝ
  f₃ : ℝ² → ℝ
  zero₁ : E A f₁ = 0
  zero₂ : E A f₂ = 0
  zero₃ : E A f₃ = 0
  norm₁ : E A (fun x => (f₁ x)^2) = 1
  norm₂ : E A (fun x => (f₂ x)^2) = 1
  norm₃ : E A (fun x => (f₃ x)^2) = 1
  orth₁₂ : E A (fun x => f₁ x * f₂ x) = 0
  orth₁₃ : E A (fun x => f₁ x * f₃ x) = 0
  orth₂₃ : E A (fun x => f₂ x * f₃ x) = 0
  bound : ∀ x ∈ A, (f₁ x)^2 + (f₂ x)^2 + (f₃ x)^2 ≤ M^2
  lip₃ : ∀ x ∈ A, ∀ y ∈ A, |f₃ x - f₃ y| ≤ M * dist (m.u x) (m.u y)
  proj : ∀ x ∈ A, ∃ q₁ q₂ q₃ : ℝ, q₁^2 + q₂^2 + q₃^2 = 1 ∧ 0 < q₃ ∧
    ∃ r > (0 : ℝ), ∀ y, q₁ * f₁ y + q₂ * f₂ y + q₃ * f₃ y =
      (dist (m.u x) (m.u y)^2 - (‖m.u x‖^2 + m.V)) / r

lemma make_frame {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hl : m.Lifted γ) :
    Nonempty (m.Frame (100 / γ)) := by
  let e₀ : ℝ² := !₂[1, 0]
  let e₁ : ℝ² := !₂[0, 1]
  have he₀ : ‖e₀‖^2 = 1 := by simp [norm2, e₀]
  have h1pos : 0 < E A (fun x => (m.lift e₀ 0 x)^2) := by
    have := hl e₀ 0
    rw [he₀] at this
    linarith
  let n₁ := Real.sqrt (E A (fun x => (m.lift e₀ 0 x)^2))
  have hn₁ : 0 < n₁ := Real.sqrt_pos.mpr h1pos
  have hn₁_sq : n₁^2 = E A (fun x => (m.lift e₀ 0 x)^2) := Real.sq_sqrt h1pos.le
  let b₁ : ℝ² := n₁⁻¹ • e₀
  let f₁ := m.lift b₁ 0
  have hf₁_eq (x : ℝ²) : f₁ x = n₁⁻¹ * m.lift e₀ 0 x := by
    simpa [f₁, b₁] using m.lift_smul n₁⁻¹ e₀ 0 x
  have hnorm₁ : E A (fun x => (f₁ x)^2) = 1 := by
    have h : E A (fun x => (f₁ x)^2) = (n₁⁻¹)^2 * E A (fun x => (m.lift e₀ 0 x)^2) := by
      simp only [hf₁_eq, mul_pow]
      exact avg_mul _
    rw [h, ← hn₁_sq]
    field_simp [hn₁.ne']
  let α₂₁ := E A (fun x => m.lift e₁ 0 x * f₁ x)
  let b₂' : ℝ² := e₁ - α₂₁ • b₁
  have hb₂'_1 : b₂' 1 = 1 := by simp [b₂', b₁, e₁, e₀]
  have hb₂'_norm : 1 ≤ ‖b₂'‖^2 := by
    rw [norm2, hb₂'_1]
    nlinarith [sq_nonneg (b₂' 0)]
  have h2pos : 0 < E A (fun x => (m.lift b₂' 0 x)^2) := by
    have := hl b₂' 0
    nlinarith
  let n₂ := Real.sqrt (E A (fun x => (m.lift b₂' 0 x)^2))
  have hn₂ : 0 < n₂ := Real.sqrt_pos.mpr h2pos
  have hn₂_sq : n₂^2 = E A (fun x => (m.lift b₂' 0 x)^2) := Real.sq_sqrt h2pos.le
  let b₂ : ℝ² := n₂⁻¹ • b₂'
  let f₂ := m.lift b₂ 0
  have hf₂_eq (x : ℝ²) : f₂ x = n₂⁻¹ * m.lift b₂' 0 x := by
    simpa [f₂, b₂] using m.lift_smul n₂⁻¹ b₂' 0 x
  have hb₂'_lift (x : ℝ²) : m.lift b₂' 0 x = m.lift e₁ 0 x - α₂₁ * f₁ x := by
    have h := m.lift_sub e₁ (α₂₁ • b₁) 0 0 x
    have hs := m.lift_smul α₂₁ b₁ 0 x
    simp only [sub_zero, mul_zero] at h hs
    rw [← hs]
    exact h
  have hnorm₂ : E A (fun x => (f₂ x)^2) = 1 := by
    have h : E A (fun x => (f₂ x)^2) = (n₂⁻¹)^2 * E A (fun x => (m.lift b₂' 0 x)^2) := by
      simp only [hf₂_eq, mul_pow]
      exact avg_mul _
    rw [h, ← hn₂_sq]
    field_simp [hn₂.ne']
  have horth₁₂ : E A (fun x => f₁ x * f₂ x) = 0 := by
    have e (x : ℝ²) : f₁ x * f₂ x = n₂⁻¹ * (m.lift e₁ 0 x * f₁ x - α₂₁ * (f₁ x)^2) := by
      rw [hf₂_eq, hb₂'_lift]
      ring
    simp only [e]
    unfold E at hnorm₁ ⊢
    rw [avg_mul, avg_sub, avg_mul, hnorm₁]
    change n₂⁻¹ * (α₂₁ - α₂₁ * 1) = 0
    ring
  let α₃₁ := E A (fun x => m.lift 0 1 x * f₁ x)
  let α₃₂ := E A (fun x => m.lift 0 1 x * f₂ x)
  let b₃' : ℝ² := -(α₃₁ • b₁ + α₃₂ • b₂)
  have h3pos : 0 < E A (fun x => (m.lift b₃' 1 x)^2) := by
    have := hl b₃' 1
    nlinarith [sq_nonneg ‖b₃'‖]
  let n₃ := Real.sqrt (E A (fun x => (m.lift b₃' 1 x)^2))
  have hn₃ : 0 < n₃ := Real.sqrt_pos.mpr h3pos
  have hn₃_sq : n₃^2 = E A (fun x => (m.lift b₃' 1 x)^2) := Real.sq_sqrt h3pos.le
  let b₃ : ℝ² := n₃⁻¹ • b₃'
  let f₃ := m.lift b₃ n₃⁻¹
  have hf₃_eq (x : ℝ²) : f₃ x = n₃⁻¹ * m.lift b₃' 1 x := by
    simpa [f₃, b₃] using m.lift_smul n₃⁻¹ b₃' 1 x
  have hb₃'_lift (x : ℝ²) : m.lift b₃' 1 x = m.lift 0 1 x - α₃₁ * f₁ x - α₃₂ * f₂ x := by
    have h0 := m.lift_sub 0 (α₃₁ • b₁ + α₃₂ • b₂) 1 0 x
    have h1 := m.lift_add (α₃₁ • b₁) (α₃₂ • b₂) 0 0 x
    have hs1 := m.lift_smul α₃₁ b₁ 0 x
    have hs2 := m.lift_smul α₃₂ b₂ 0 x
    simp only [zero_sub, sub_zero, add_zero, mul_zero] at h0 h1 hs1 hs2
    rw [h0, h1, hs1, hs2]
    ring
  have hnorm₃ : E A (fun x => (f₃ x)^2) = 1 := by
    have h : E A (fun x => (f₃ x)^2) = (n₃⁻¹)^2 * E A (fun x => (m.lift b₃' 1 x)^2) := by
      simp only [hf₃_eq, mul_pow]
      exact avg_mul _
    rw [h, ← hn₃_sq]
    field_simp [hn₃.ne']
  have horth₁₃ : E A (fun x => f₁ x * f₃ x) = 0 := by
    have e (x : ℝ²) : f₁ x * f₃ x =
        n₃⁻¹ * (m.lift 0 1 x * f₁ x - α₃₁ * (f₁ x)^2 - α₃₂ * (f₁ x * f₂ x)) := by
      rw [hf₃_eq, hb₃'_lift]
      ring
    simp only [e]
    unfold E at hnorm₁ horth₁₂ ⊢
    rw [avg_mul, avg_sub, avg_sub, avg_mul, avg_mul, hnorm₁, horth₁₂]
    change n₃⁻¹ * (α₃₁ - α₃₁ * 1 - α₃₂ * 0) = 0
    ring
  have horth₂₃ : E A (fun x => f₂ x * f₃ x) = 0 := by
    have e (x : ℝ²) : f₂ x * f₃ x =
        n₃⁻¹ * (m.lift 0 1 x * f₂ x - α₃₁ * (f₁ x * f₂ x) - α₃₂ * (f₂ x)^2) := by
      rw [hf₃_eq, hb₃'_lift]
      ring
    simp only [e]
    unfold E at hnorm₂ horth₁₂ ⊢
    rw [avg_mul, avg_sub, avg_sub, avg_mul, avg_mul, horth₁₂, hnorm₂]
    change n₃⁻¹ * (α₃₂ - α₃₁ * 0 - α₃₂ * 1) = 0
    ring
  refine ⟨⟨f₁, f₂, f₃, m.lift_mean b₁ 0, m.lift_mean b₂ 0, m.lift_mean b₃ n₃⁻¹,
    hnorm₁, hnorm₂, hnorm₃, horth₁₂, horth₁₃, horth₂₃, ?_, ?_, ?_⟩⟩
  · intro x hx
    have h1 := m.lift_sq_bound hγ hl b₁ 0 hnorm₁ hx
    have h2 := m.lift_sq_bound hγ hl b₂ 0 hnorm₂ hx
    have h3 := m.lift_sq_bound hγ hl b₃ n₃⁻¹ hnorm₃ hx
    have hle : 7800 / γ ≤ (100 / γ)^2 := by
      rw [div_pow, div_le_div_iff₀ hγ (sq_pos_of_pos hγ)]
      nlinarith
    dsimp only [f₁, f₂, f₃]
    linarith only [h1, h2, h3, hle, show 2600 / γ + 2600 / γ + 2600 / γ = 7800 / γ by ring]
  · intro x hx y hy
    exact m.lift_lip hγ hγ1 hl b₃ n₃⁻¹ hnorm₃ hx hy
  · intro x _
    let w : ℝ² := (-2 : ℝ) • m.u x
    let d₂ : ℝ := n₂ * w 1
    let d₁ : ℝ := n₁ * (w 0 - d₂ * b₂ 0)
    have hw : d₁ • b₁ + d₂ • b₂ = w := by
      ext i
      fin_cases i
      · change d₁ * b₁ 0 + d₂ * b₂ 0 = w 0
        have hb10 : b₁ 0 = n₁⁻¹ := by simp [b₁, e₀]
        rw [hb10]
        dsimp only [d₁]
        field_simp [hn₁.ne']
        ring
      · change d₁ * b₁ 1 + d₂ * b₂ 1 = w 1
        have hb11 : b₁ 1 = 0 := by simp [b₁, e₀]
        have hb21 : b₂ 1 = n₂⁻¹ := by simp [b₂, hb₂'_1]
        rw [hb11, hb21]
        dsimp only [d₂]
        field_simp [hn₂.ne']
        ring
    let p₁ := d₁ + α₃₁
    let p₂ := d₂ + α₃₂
    let p₃ := n₃
    let r := Real.sqrt (p₁^2 + p₂^2 + p₃^2)
    have hrpos : 0 < p₁^2 + p₂^2 + p₃^2 := by nlinarith [sq_nonneg p₁, sq_nonneg p₂, hn₃]
    have hr : 0 < r := Real.sqrt_pos.mpr hrpos
    have hrsq : r^2 = p₁^2 + p₂^2 + p₃^2 := Real.sq_sqrt hrpos.le
    refine ⟨p₁ / r, p₂ / r, p₃ / r, ?_, div_pos hn₃ hr, r, hr, ?_⟩
    · field_simp [hr.ne']
      linarith [hrsq]
    · intro y
      have hlin : p₁ * f₁ y + p₂ * f₂ y + p₃ * f₃ y = m.lift w 1 y := by
        have h3 : p₃ * f₃ y = m.lift 0 1 y - α₃₁ * f₁ y - α₃₂ * f₂ y := by
          rw [hf₃_eq, hb₃'_lift]
          simp only [p₃]
          field_simp [hn₃.ne']
        have h12 : d₁ * f₁ y + d₂ * f₂ y = m.lift w 0 y := by
          have hs1 := m.lift_smul d₁ b₁ 0 y
          have hs2 := m.lift_smul d₂ b₂ 0 y
          have ha := m.lift_add (d₁ • b₁) (d₂ • b₂) 0 0 y
          simp only [mul_zero, add_zero] at hs1 hs2 ha
          rw [← hs1, ← hs2, ← ha, hw]
        have hadd := m.lift_add w 0 0 1 y
        simp only [add_zero, zero_add] at hadd
        linarith [h3, h12, hadd]
      have hH : m.lift w 1 y = dist (m.u x) (m.u y)^2 - (‖m.u x‖^2 + m.V) := by
        rw [sq_dist, lift, plane]
        simp only [w, real_inner_smul_left]
        ring
      rw [← hH, ← hlin]
      ring

end Model

namespace Model
section FrameOps
variable {η : ℝ} {m : Model A η}

def Frame.T {M : ℝ} (F : m.Frame M) : ℝ :=
  P A (fun p => size A p / 3 *
    ((circles A F.f₁ p)^2 + (circles A F.f₂ p)^2 + (circles A F.f₃ p)^2))

lemma Frame.energy_upper {M : ℝ} (F : m.Frame M) :
    F.T ≤ 1 + 2 / 3 * η * M^2 := by
  let dot (p : Pair) := F.f₁ p.1 * F.f₁ p.2 + F.f₂ p.1 * F.f₂ p.2 + F.f₃ p.1 * F.f₃ p.2
  have h3T : 3 * F.T =
      P A (fun p => size A p * (circles A F.f₁ p)^2) +
      P A (fun p => size A p * (circles A F.f₂ p)^2) +
      P A (fun p => size A p * (circles A F.f₃ p)^2) := by
    unfold Frame.T P
    rw [← avg_add, ← avg_add, ← avg_mul]
    congr 1
    ext p
    ring
  have hid : 3 * F.T = 3 + P A (fun p => mult A p * dot p) := by
    rw [h3T, energy_id F.f₁ m.ne, energy_id F.f₂ m.ne, energy_id F.f₃ m.ne,
      F.norm₁, F.norm₂, F.norm₃]
    have hsum : P A (fun p => mult A p * dot p) =
        P A (fun p => mult A p * (F.f₁ p.1 * F.f₁ p.2)) +
        P A (fun p => mult A p * (F.f₂ p.1 * F.f₂ p.2)) +
        P A (fun p => mult A p * (F.f₃ p.1 * F.f₃ p.2)) := by
      unfold P
      rw [← avg_add, ← avg_add]
      congr 1
      ext p
      simp only [dot]
      ring
    linarith
  have hdot0 : P A dot = 0 := by
    unfold dot P
    rw [avg_add, avg_add]
    have h1 := P_mul_indep F.f₁ F.zero₁
    have h2 := P_mul_indep F.f₂ F.zero₂
    have h3 := P_mul_indep F.f₃ F.zero₃
    unfold P at h1 h2 h3
    linarith
  have hshift : P A (fun p => mult A p * dot p) = P A (fun p => (mult A p - 2) * dot p) := by
    have h : P A (fun p => (mult A p - 2) * dot p) =
        P A (fun p => mult A p * dot p) - 2 * P A dot := by
      unfold P
      rw [← avg_mul, ← avg_sub]
      congr 1
      ext p
      ring
    linarith
  have hpt : ∀ p ∈ A ×ˢ A, (mult A p - 2) * dot p ≤ M^2 * (2 - mult A p) := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    have hml : 0 ≤ 2 - mult A p := sub_nonneg.mpr (mult_le m.gp p)
    have hneg : -dot p ≤ M^2 := by
      unfold dot
      linarith [F.bound p.1 h1, F.bound p.2 h2,
        sq_nonneg (F.f₁ p.1 + F.f₁ p.2),
        sq_nonneg (F.f₂ p.1 + F.f₂ p.2),
        sq_nonneg (F.f₃ p.1 + F.f₃ p.2)]
    nlinarith
  have havg : P A (fun p => (mult A p - 2) * dot p) ≤ 2 * η * M^2 := by
    calc
      P A (fun p => (mult A p - 2) * dot p) ≤ P A (fun p => M^2 * (2 - mult A p)) :=
        P_mono hpt
      _ = M^2 * (2 - P A (mult A)) := by
        unfold P
        rw [avg_mul, avg_sub, avg_const 2]
        have hP := P_one m.ne
        unfold P at hP
        rw [hP, mul_one]
      _ ≤ 2 * η * M^2 := by
        have hm := mult_lower m.gp m.dense
        nlinarith [sq_nonneg M]
  linarith

/- ## Good set, grid partition, and strictly positive surplus -/

def Frame.goodSet {M : ℝ} (F : m.Frame M) : Finset ℝ² :=
  A.filter fun z => 1 / (4 * M) ≤ F.f₃ z

def Frame.goodPair {M : ℝ} (F : m.Frame M) (p : Pair) : ℝ :=
  hit (p.1 ∈ F.goodSet ∧ p.2 ∈ F.goodSet ∧ dist (m.u p.1) (m.u p.2) ≤ 1 / (8 * M^2))

lemma Frame.good_card {M : ℝ} (F : m.Frame M) (hM : 0 < M) :
    1 / (4 * M^2) ≤ (#(F.goodSet) : ℝ) / (#A : ℝ) := by
  let a := 1 / (4 * M)
  let G := F.goodSet
  have habs_le : ∀ x ∈ A, |F.f₃ x| ≤ M := by
    intro x hx
    have hsq : |F.f₃ x|^2 ≤ M^2 := by
      rw [sq_abs]
      linarith [F.bound x hx, sq_nonneg (F.f₁ x), sq_nonneg (F.f₂ x)]
    nlinarith [abs_nonneg (F.f₃ x)]
  have hL1 : 1 ≤ M * E A (fun x => |F.f₃ x|) := by
    have h1 : E A (fun x => (F.f₃ x)^2) ≤ E A (fun x => M * |F.f₃ x|) :=
      E_mono fun x hx => by
        have h := mul_le_mul_of_nonneg_right (habs_le x hx) (abs_nonneg (F.f₃ x))
        simpa [sq_abs, sq] using h
    rw [F.norm₃] at h1
    unfold E at h1 ⊢
    rw [avg_mul] at h1
    exact h1
  have hpos_eq : E A (fun x => max (F.f₃ x) 0) = (1 / 2) * E A (fun x => |F.f₃ x|) := by
    have e (x : ℝ²) : max (F.f₃ x) 0 = (1 / 2) * |F.f₃ x| + (1 / 2) * F.f₃ x := by
      rcases le_total 0 (F.f₃ x) with h | h
      · rw [max_eq_left h, abs_of_nonneg h]; ring
      · rw [max_eq_right h, abs_of_nonpos h]; ring
    simp only [e]
    have hz := F.zero₃
    unfold E at hz ⊢
    rw [avg_add, avg_mul, avg_mul, hz, mul_zero, add_zero]
  have hpt : ∀ x ∈ A, max (F.f₃ x) 0 ≤ a + M * hit (x ∈ G) := by
    intro x hx
    by_cases hg : x ∈ G
    · rw [show hit (x ∈ G) = 1 by simp [hit, hg], mul_one]
      have h1 : F.f₃ x ≤ M := (le_abs_self _).trans (habs_le x hx)
      have ha : 0 ≤ a := by unfold a; positivity
      exact max_le (by linarith) (by linarith)
    · rw [show hit (x ∈ G) = 0 by simp [hit, hg], mul_zero, add_zero]
      have hlt : F.f₃ x < a := by
        by_contra hge
        exact hg (mem_filter.mpr ⟨hx, not_lt.mp hge⟩)
      exact max_le hlt.le (by unfold a; positivity)
  have hup : E A (fun x => max (F.f₃ x) 0) ≤ a + M * E A (fun x => hit (x ∈ G)) := by
    calc
      E A (fun x => max (F.f₃ x) 0) ≤ E A (fun x => a + M * hit (x ∈ G)) := E_mono hpt
      _ = a + M * E A (fun x => hit (x ∈ G)) := by
        have hc := E_const m.ne a
        unfold E at hc ⊢
        rw [avg_add, avg_mul, hc]
  have hG : E A (fun x => hit (x ∈ G)) = (#G : ℝ) / (#A : ℝ) := by
    unfold E avg
    congr 1
    have hsum : ∑ x ∈ A, hit (x ∈ G) = ∑ x ∈ A, if 1 / (4 * M) ≤ F.f₃ x then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun x hx => ?_
      simp [hit, G, Frame.goodSet, hx]
    rw [hsum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl
  rw [hG] at hup
  have h12 : 1 / (2 * M) ≤ a + M * ((#G : ℝ) / (#A : ℝ)) := by
    have h2 : 1 / M ≤ E A (fun x => |F.f₃ x|) := (div_le_iff₀ hM).mpr (by linarith)
    linarith [hpos_eq, hup, h2, show 1 / (2 * M) = 1 / 2 * (1 / M) by ring]
  have h14 : 1 / (4 * M) ≤ M * ((#G : ℝ) / (#A : ℝ)) := by
    unfold a at h12
    linarith [h12, show 1 / (2 * M) - 1 / (4 * M) = 1 / (4 * M) by ring]
  rw [show 1 / (4 * M^2) = 1 / (4 * M) / M by field_simp [hM.ne']]
  exact (div_le_iff₀ hM).mpr (by linarith)

lemma grid_pairs {G : Finset ℝ²} (hG : G ⊆ A) {r : ℝ} (hr : 0 < r)
    (K : ℕ) (hK : 24 / r < (K : ℝ)) :
    (#G : ℝ)^2 / (((K + 1 : ℕ) : ℝ)^2 * (#A : ℝ)^2) ≤
      P A (fun p => hit (p.1 ∈ G ∧ p.2 ∈ G ∧ dist (m.u p.1) (m.u p.2) ≤ r)) := by
  have hKpos : (0 : ℝ) < K := lt_trans (by positivity) hK
  let bin (t : ℝ) : ℕ := Nat.floor ((t + 6) * (K : ℝ) / 12)
  let cell (x : ℝ²) : ℕ × ℕ := (bin (m.u x 0), bin (m.u x 1))
  let I : Finset (ℕ × ℕ) := range (K + 1) ×ˢ range (K + 1)
  have hI_card : (#I : ℝ) = ((K + 1 : ℕ) : ℝ)^2 := by
    simp [I, card_product, sq]
  have hcoord : ∀ x ∈ A, ∀ i : Fin 2, -6 ≤ m.u x i ∧ m.u x i ≤ 6 := by
    intro x hx i
    have hnorm := m.bound x hx
    have hsq : (m.u x i)^2 ≤ 36 := by
      have hn : ‖m.u x‖^2 ≤ 36 := by nlinarith [norm_nonneg (m.u x)]
      rw [norm2] at hn
      fin_cases i
      · change (m.u x 0)^2 ≤ 36; nlinarith only [hn, sq_nonneg (m.u x 1)]
      · change (m.u x 1)^2 ≤ 36; nlinarith only [hn, sq_nonneg (m.u x 0)]
    constructor <;> nlinarith
  have hmaps : ∀ x ∈ G, cell x ∈ I := by
    intro x hx
    have hxA := hG hx
    have hbin (i : Fin 2) : bin (m.u x i) < K + 1 := by
      have hc := hcoord x hxA i
      have hle : (m.u x i + 6) * (K : ℝ) / 12 ≤ (K : ℝ) := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 12)]
        nlinarith [hc.2]
      exact Nat.lt_succ_of_le (Nat.floor_le_of_le hle)
    exact mem_product.mpr ⟨mem_range.mpr (hbin 0), mem_range.mpr (hbin 1)⟩
  have hclose : ∀ x ∈ G, ∀ y ∈ G, cell x = cell y → dist (m.u x) (m.u y) ≤ r := by
    intro x hx y hy heq
    have hdiff (i : Fin 2) : |m.u x i - m.u y i| ≤ 12 / (K : ℝ) := by
      have hcx := hcoord x (hG hx) i
      have hcy := hcoord y (hG hy) i
      have hnnx : 0 ≤ (m.u x i + 6) * (K : ℝ) / 12 := by
        apply div_nonneg (mul_nonneg (by linarith [hcx.1]) hKpos.le) (by norm_num)
      have hnny : 0 ≤ (m.u y i + 6) * (K : ℝ) / 12 := by
        apply div_nonneg (mul_nonneg (by linarith [hcy.1]) hKpos.le) (by norm_num)
      have hbe : bin (m.u x i) = bin (m.u y i) := by
        fin_cases i
        · exact congrArg Prod.fst heq
        · exact congrArg Prod.snd heq
      have hx1 : (bin (m.u x i) : ℝ) ≤ (m.u x i + 6) * (K : ℝ) / 12 := Nat.floor_le hnnx
      have hx2 : (m.u x i + 6) * (K : ℝ) / 12 < (bin (m.u x i) : ℝ) + 1 := Nat.lt_floor_add_one _
      have hy1 : (bin (m.u y i) : ℝ) ≤ (m.u y i + 6) * (K : ℝ) / 12 := Nat.floor_le hnny
      have hy2 : (m.u y i + 6) * (K : ℝ) / 12 < (bin (m.u y i) : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [hbe] at hx1 hx2
      have hmul : |m.u x i - m.u y i| * (K : ℝ) ≤ 12 := by
        have h1 : (m.u x i - m.u y i) * (K : ℝ) ≤ 12 := by linarith only [hx2, hy1]
        have h2 : -(m.u x i - m.u y i) * (K : ℝ) ≤ 12 := by linarith only [hx1, hy2]
        rcases le_total 0 (m.u x i - m.u y i) with h | h
        · rw [abs_of_nonneg h]; exact h1
        · rw [abs_of_nonpos h]; linarith only [h2]
      exact (le_div_iff₀ hKpos).mpr hmul
    have hKr : 12 / (K : ℝ) ≤ r / 2 := by
      rw [div_le_div_iff₀ hKpos (by norm_num : (0 : ℝ) < 2)]
      have := (div_lt_iff₀ hr).mp hK
      linarith
    have hd0 : (m.u x 0 - m.u y 0)^2 ≤ (r / 2)^2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ((hdiff 0).trans hKr) 2
    have hd1 : (m.u x 1 - m.u y 1)^2 ≤ (r / 2)^2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ((hdiff 1).trans hKr) 2
    have hsq : dist (m.u x) (m.u y)^2 ≤ r^2 := by
      rw [dist_eq_norm, norm2]
      simp only [PiLp.sub_apply]
      nlinarith
    nlinarith [dist_nonneg (x := m.u x) (y := m.u y), hsq]
  let cnt (c : ℕ × ℕ) : ℝ := #(G.filter fun x => cell x = c)
  have hsum_cnt : ∑ c ∈ I, cnt c = (#G : ℝ) := by
    have h := card_eq_sum_card_fiberwise (f := cell) (s := G) (t := I) (fun x hx => hmaps x hx)
    have hR := congrArg (fun n : ℕ => (n : ℝ)) h
    simpa [cnt] using hR.symm
  have hcs : (#G : ℝ)^2 ≤ (#I : ℝ) * ∑ c ∈ I, (cnt c)^2 := by
    rw [← hsum_cnt]
    have h0 : 0 ≤ ∑ c ∈ I, ∑ d ∈ I, (cnt c - cnt d)^2 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ c ∈ I, ∑ d ∈ I, (cnt c - cnt d)^2 =
        2 * ((#I : ℝ) * ∑ c ∈ I, (cnt c)^2 - (∑ c ∈ I, cnt c)^2) := by
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
        ← mul_sum, ← sum_mul]
      ring
    linarith
  have hsq_eq : ∑ c ∈ I, (cnt c)^2 = ∑ p ∈ G ×ˢ G, hit (cell p.1 = cell p.2) := by
    have hcell (c : ℕ × ℕ) : (cnt c)^2 = ∑ p ∈ G ×ˢ G, hit (cell p.1 = c ∧ cell p.2 = c) := by
      rw [sum_product]
      have h1 : ∀ x ∈ G, ∑ y ∈ G, hit (cell x = c ∧ cell y = c) =
          hit (cell x = c) * cnt c := by
        intro x _
        by_cases hx : cell x = c
        · simp only [hit, hx, true_and, if_true, one_mul, cnt]
          rw [card_filter, Nat.cast_sum]
          refine sum_congr rfl fun y _ => ?_
          split_ifs <;> simp
        · simp [hit, hx]
      rw [sum_congr rfl h1, ← sum_mul]
      have h2 : ∑ x ∈ G, hit (cell x = c) = cnt c := by
        simp only [cnt, card_filter, Nat.cast_sum]
        refine sum_congr rfl fun x _ => ?_
        unfold hit
        split_ifs <;> simp
      rw [h2, sq]
    rw [sum_congr rfl (fun c _ => hcell c), sum_comm]
    refine sum_congr rfl fun p hp => ?_
    have hc1 : cell p.1 ∈ I := hmaps p.1 (mem_product.mp hp).1
    rw [sum_eq_single (cell p.1)]
    · by_cases he : cell p.1 = cell p.2 <;> simp [hit, he, eq_comm]
    · intro c _ hne
      simp [hit, hne.symm]
    · intro hna
      exact absurd hc1 hna
  have hle_A : ∑ p ∈ G ×ˢ G, hit (cell p.1 = cell p.2) ≤
      ∑ p ∈ A ×ˢ A, hit (p.1 ∈ G ∧ p.2 ∈ G ∧ dist (m.u p.1) (m.u p.2) ≤ r) := by
    calc
      ∑ p ∈ G ×ˢ G, hit (cell p.1 = cell p.2) ≤
          ∑ p ∈ G ×ˢ G, hit (p.1 ∈ G ∧ p.2 ∈ G ∧ dist (m.u p.1) (m.u p.2) ≤ r) := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨h1, h2⟩ := mem_product.mp hp
        by_cases he : cell p.1 = cell p.2
        · simp [hit, he, h1, h2, hclose p.1 h1 p.2 h2 he]
        · rw [show hit (cell p.1 = cell p.2) = 0 by simp [hit, he]]
          exact hit_nn _
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (product_subset_product hG hG)
          (fun _ _ _ => hit_nn _)
  have hApos : (0 : ℝ) < (#A : ℝ)^2 := by
    have : (0 : ℝ) < #A := by exact_mod_cast card_pos.mpr m.ne
    positivity
  have hIpos : (0 : ℝ) < (#I : ℝ) := by rw [hI_card]; positivity
  have h1 : (#G : ℝ)^2 ≤ (#I : ℝ) *
      ∑ p ∈ A ×ˢ A, hit (p.1 ∈ G ∧ p.2 ∈ G ∧ dist (m.u p.1) (m.u p.2) ≤ r) := by
    calc
      (#G : ℝ)^2 ≤ (#I : ℝ) * ∑ c ∈ I, (cnt c)^2 := hcs
      _ = (#I : ℝ) * ∑ p ∈ G ×ˢ G, hit (cell p.1 = cell p.2) := by rw [hsq_eq]
      _ ≤ _ := mul_le_mul_of_nonneg_left hle_A hIpos.le
  rw [← hI_card]
  unfold P avg
  rw [div_le_div_iff₀ (mul_pos hIpos hApos) hApos]
  exact (mul_le_mul_of_nonneg_right h1 hApos.le).trans_eq (by ring)

lemma Frame.energy_row_lower {M : ℝ} (F : m.Frame M) (hM : 100 ≤ M)
    {x : ℝ²} (hx : x ∈ A) :
    1 - E A (fun y => (3 - size A (x, y)) / 3 * M^2) +
      (1 / (192 * M^2)) * E A (fun y => F.goodPair (x, y)) ≤
    E A (fun y => size A (x, y) / 3 *
      ((circles A F.f₁ (x, y))^2 + (circles A F.f₂ (x, y))^2 + (circles A F.f₃ (x, y))^2)) := by
  have hMpos : 0 < M := by linarith only [hM]
  let a := 1 / (4 * M)
  let r := 1 / (8 * M^2)
  have hr : 0 < r := by unfold r; positivity
  let G := F.goodSet
  let good := F.goodPair
  obtain ⟨q₁, q₂, q₃, hqnorm, hq3, r₀, hr₀, hqeq⟩ := F.proj x hx
  let s (y : ℝ²) := q₁ * F.f₁ y + q₂ * F.f₂ y + q₃ * F.f₃ y
  have hs_var : E A (fun y => (s y)^2) = 1 := by
    have hexp (y : ℝ²) : (s y)^2 =
        q₁^2 * (F.f₁ y)^2 + q₂^2 * (F.f₂ y)^2 + q₃^2 * (F.f₃ y)^2 +
        (2 * q₁ * q₂) * (F.f₁ y * F.f₂ y) + (2 * q₁ * q₃) * (F.f₁ y * F.f₃ y) +
        (2 * q₂ * q₃) * (F.f₂ y * F.f₃ y) := by
      unfold s
      ring
    simp only [hexp]
    have h1 := F.norm₁
    have h2 := F.norm₂
    have h3 := F.norm₃
    have h12 := F.orth₁₂
    have h13 := F.orth₁₃
    have h23 := F.orth₂₃
    unfold E at h1 h2 h3 h12 h13 h23 ⊢
    simp only [avg_add, avg_mul, h1, h2, h3, h12, h13, h23]
    linarith only [hqnorm]
  have hpt : ∀ y ∈ A,
      (s y)^2 - (3 - size A (x, y)) / 3 * M^2 + (1 / (192 * M^2)) * good (x, y) ≤
      size A (x, y) / 3 *
        ((circles A F.f₁ (x, y))^2 + (circles A F.f₂ (x, y))^2 + (circles A F.f₃ (x, y))^2) := by
    intro y hy
    have hxy : (x, y) ∈ A ×ˢ A := mem_product.mpr ⟨hx, hy⟩
    have hsize1 : 1 ≤ size A (x, y) := size_ge hxy
    have hsize3 : size A (x, y) ≤ 3 := size_le m.gp (x, y)
    let g₁ := circles A F.f₁ (x, y)
    let g₂ := circles A F.f₂ (x, y)
    let g₃ := circles A F.f₃ (x, y)
    have hqg : q₁ * g₁ + q₂ * g₂ + q₃ * g₃ = s y := by
      have hlin : q₁ * g₁ + q₂ * g₂ + q₃ * g₃ = circles A s (x, y) := by
        unfold g₁ g₂ g₃ s
        rw [circles_add, circles_add, circles_smul, circles_smul, circles_smul]
      rw [hlin]
      refine circles_const_on s (s y) hxy fun z hz => ?_
      have hd : dist x z = dist x y := (mem_filter.mp hz).2
      dsimp only [s]
      rw [hqeq z, hqeq y, m.equid hd]
    have hdecomp : (s y)^2 + (g₃ - s y * q₃)^2 ≤ g₁^2 + g₂^2 + g₃^2 := by
      have hid : g₁^2 + g₂^2 + g₃^2 - (s y)^2 -
          ((g₁ - s y * q₁)^2 + (g₂ - s y * q₂)^2 + (g₃ - s y * q₃)^2) =
          2 * s y * (q₁ * g₁ + q₂ * g₂ + q₃ * g₃ - s y) -
            (s y)^2 * (q₁^2 + q₂^2 + q₃^2 - 1) := by
        ring
      rw [hqnorm, hqg] at hid
      linarith only [hid, sq_nonneg (g₁ - s y * q₁), sq_nonneg (g₂ - s y * q₂)]
    have hs_le : (s y)^2 ≤ M^2 := by
      have hcs : (s y)^2 ≤ (q₁^2 + q₂^2 + q₃^2) * ((F.f₁ y)^2 + (F.f₂ y)^2 + (F.f₃ y)^2) := by
        have hid : (q₁^2 + q₂^2 + q₃^2) * ((F.f₁ y)^2 + (F.f₂ y)^2 + (F.f₃ y)^2) - (s y)^2 =
            (q₁ * F.f₂ y - q₂ * F.f₁ y)^2 + (q₁ * F.f₃ y - q₃ * F.f₁ y)^2 +
            (q₂ * F.f₃ y - q₃ * F.f₂ y)^2 := by
          dsimp only [s]
          ring
        linarith only [hid, sq_nonneg (q₁ * F.f₂ y - q₂ * F.f₁ y),
          sq_nonneg (q₁ * F.f₃ y - q₃ * F.f₁ y),
          sq_nonneg (q₂ * F.f₃ y - q₃ * F.f₂ y)]
      rw [hqnorm, one_mul] at hcs
      exact hcs.trans (F.bound y hy)
    have hsurplus : (1 / (192 * M^2)) * good (x, y) ≤
        size A (x, y) / 3 * (g₃ - s y * q₃)^2 := by
      by_cases hgd : x ∈ G ∧ y ∈ G ∧ dist (m.u x) (m.u y) ≤ r
      · rw [show good (x, y) = 1 from if_pos hgd, mul_one]
        have hfx : a ≤ F.f₃ x := (mem_filter.mp hgd.1).2
        have hg3 : a / 2 ≤ g₃ := by
          refine circles_ge F.f₃ (a / 2) hxy fun z hz => ?_
          have hzA : z ∈ A := (mem_filter.mp hz).1
          have hdz : dist (m.u x) (m.u z) ≤ r := by
            rw [m.equid (mem_filter.mp hz).2]
            exact hgd.2.2
          have hlip := F.lip₃ x hx z hzA
          have hMr : M * r = a / 2 := by
            unfold a r
            field_simp [hMpos.ne']
            ring
          have hMz : M * dist (m.u x) (m.u z) ≤ M * r :=
            mul_le_mul_of_nonneg_left hdz hMpos.le
          have habs : F.f₃ x - F.f₃ z ≤ a / 2 :=
            (le_abs_self _).trans (hlip.trans (hMz.trans_eq hMr))
          linarith only [hfx, habs]
        have hsneg : s y < 0 := by
          dsimp only [s]
          rw [hqeq y]
          apply div_neg_of_neg_of_pos _ hr₀
          have hM2 : (10000 : ℝ) ≤ M^2 := by nlinarith only [hM]
          have hrle : r ≤ 1 / 80000 := by
            unfold r
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith only [hM2]
          have hr2 : r^2 < 1 / 10 := by nlinarith only [hr, hrle]
          have hdist2 : dist (m.u x) (m.u y)^2 ≤ r^2 :=
            pow_le_pow_left₀ dist_nonneg hgd.2.2 2
          linarith only [hdist2, hr2, m.V_lower, sq_nonneg ‖m.u x‖]
        have hdiff : a / 2 ≤ g₃ - s y * q₃ := by
          linarith only [hg3, mul_neg_of_neg_of_pos hsneg hq3]
        have hsq : (a / 2)^2 ≤ (g₃ - s y * q₃)^2 :=
          pow_le_pow_left₀ (by unfold a; positivity) hdiff 2
        have ha2 : (a / 2)^2 = 1 / (64 * M^2) := by
          unfold a
          field_simp [hMpos.ne']
          ring
        have hthird : 1 / 3 ≤ size A (x, y) / 3 := by linarith only [hsize1]
        calc
          1 / (192 * M^2) = (1 / 3) * (1 / (64 * M^2)) := by ring
          _ ≤ (size A (x, y) / 3) * (g₃ - s y * q₃)^2 :=
            mul_le_mul hthird (ha2 ▸ hsq) (by positivity) (by positivity)
      · rw [show good (x, y) = 0 from if_neg hgd, mul_zero]
        positivity
    have hmain : (s y)^2 - (3 - size A (x, y)) / 3 * M^2 ≤ size A (x, y) / 3 * (s y)^2 := by
      have h1 : (3 - size A (x, y)) / 3 * (s y)^2 ≤ (3 - size A (x, y)) / 3 * M^2 :=
        mul_le_mul_of_nonneg_left hs_le (by linarith only [hsize3])
      linarith only [h1]
    have hstep : size A (x, y) / 3 * ((s y)^2 + (g₃ - s y * q₃)^2) ≤
        size A (x, y) / 3 * (g₁^2 + g₂^2 + g₃^2) :=
      mul_le_mul_of_nonneg_left hdecomp (by linarith only [hsize1])
    linarith only [hmain, hsurplus, hstep]
  calc
    1 - E A (fun y => (3 - size A (x, y)) / 3 * M^2) +
        (1 / (192 * M^2)) * E A (fun y => good (x, y))
      = E A (fun y => (s y)^2 - (3 - size A (x, y)) / 3 * M^2 +
          (1 / (192 * M^2)) * good (x, y)) := by
        unfold E at hs_var ⊢
        rw [avg_add, avg_sub, avg_mul, hs_var]
    _ ≤ _ := E_mono hpt

lemma Frame.goodPair_lower {M : ℝ} (F : m.Frame M) (hMpos : 0 < M)
    (K : ℕ) (hK : 24 / (1 / (8 * M^2)) < (K : ℝ)) :
    1 / (16 * M^4 * ((K + 1 : ℕ) : ℝ)^2) ≤ P A F.goodPair := by
  have hr : (0 : ℝ) < 1 / (8 * M^2) := by positivity
  have hLpos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ)^2 := by positivity
  have hGcard : 1 / (4 * M^2) ≤ (#(F.goodSet) : ℝ) / (#A : ℝ) := F.good_card hMpos
  have hsq : 1 / (16 * M^4) ≤ (#(F.goodSet) : ℝ)^2 / (#A : ℝ)^2 := by
    have h := pow_le_pow_left₀ (by positivity) hGcard 2
    rw [div_pow, one_pow, div_pow] at h
    have e : (4 * M^2)^2 = 16 * M^4 := by ring
    rwa [e] at h
  have hdiv : 1 / (16 * M^4 * ((K + 1 : ℕ) : ℝ)^2) ≤
      (#(F.goodSet) : ℝ)^2 / (((K + 1 : ℕ) : ℝ)^2 * (#A : ℝ)^2) := by
    have h := div_le_div_of_nonneg_right hsq hLpos.le
    rw [div_div, div_div, mul_comm ((#A : ℝ)^2)] at h
    exact h
  have hsub : F.goodSet ⊆ A := filter_subset _ _
  exact hdiv.trans (grid_pairs (m := m) hsub hr K hK)

lemma Frame.energy_lower {M : ℝ} (F : m.Frame M) (hM : 100 ≤ M)
    (K : ℕ) (hK : 24 / (1 / (8 * M^2)) < (K : ℝ)) :
    1 - 2 / 3 * η * M^2 + 1 / (3072 * M^6 * ((K + 1 : ℕ) : ℝ)^2) ≤ F.T := by
  have hMpos : 0 < M := by linarith only [hM]
  have hT := E_mono fun x hx => F.energy_row_lower hM hx
  have hLHS : E A (fun x => 1 - E A (fun y => (3 - size A (x, y)) / 3 * M^2) +
        (1 / (192 * M^2)) * E A (fun y => F.goodPair (x, y))) =
      1 - (M^2 / 3) * P A (fun p => 3 - size A p) + (1 / (192 * M^2)) * P A F.goodPair := by
    have h1 := E_const m.ne 1
    have hdef : E A (fun x => E A (fun y => (3 - size A (x, y)) / 3 * M^2)) =
        (M^2 / 3) * P A (fun p => 3 - size A p) := by
      rw [← P_iter (fun p => (3 - size A p) / 3 * M^2)]
      unfold P
      rw [← avg_mul]
      congr 1
      ext p
      ring
    have hgd : E A (fun x => E A (fun y => F.goodPair (x, y))) = P A F.goodPair :=
      (P_iter F.goodPair).symm
    unfold E at h1 hdef hgd ⊢
    rw [avg_add, avg_sub, avg_mul, h1, hdef, hgd]
  have hRHS : E A (fun x => E A (fun y => size A (x, y) / 3 *
      ((circles A F.f₁ (x, y))^2 + (circles A F.f₂ (x, y))^2 + (circles A F.f₃ (x, y))^2))) = F.T :=
    (P_iter (fun p => size A p / 3 *
      ((circles A F.f₁ p)^2 + (circles A F.f₂ p)^2 + (circles A F.f₃ p)^2))).symm
  rw [hLHS, hRHS] at hT
  have hdef := size_deficit m.gp m.ne m.dense
  have hterm1 : (M^2 / 3) * P A (fun p => 3 - size A p) ≤ 2 / 3 * η * M^2 :=
    (mul_le_mul_of_nonneg_left hdef (by positivity)).trans_eq (by ring)
  have hterm2 : 1 / (3072 * M^6 * ((K + 1 : ℕ) : ℝ)^2) ≤ (1 / (192 * M^2)) * P A F.goodPair := by
    have h := mul_le_mul_of_nonneg_left (F.goodPair_lower hMpos K hK)
      (show 0 ≤ 1 / (192 * M^2) by positivity)
    have e : 1 / (192 * M^2) * (1 / (16 * M^4 * ((K + 1 : ℕ) : ℝ)^2)) =
        1 / (3072 * M^6 * ((K + 1 : ℕ) : ℝ)^2) := by
      rw [one_div_mul_one_div]
      congr 1
      ring
    rwa [e] at h
  calc
    1 - 2 / 3 * η * M^2 + 1 / (3072 * M^6 * ((K + 1 : ℕ) : ℝ)^2)
        ≤ 1 - (M^2 / 3) * P A (fun p => 3 - size A p) + (1 / (192 * M^2)) * P A F.goodPair :=
          add_le_add (sub_le_sub_left hterm1 1) hterm2
    _ ≤ F.T := hT

end FrameOps
end Model

/-- A positive fraction of ordered pairs have at most one apex. -/
theorem sparse_bisectors :
    ∃ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n → InGeneralPosition A →
      δ * (n : ℝ)^2 ≤ (#(bad A) : ℝ) := by
  obtain ⟨ε₁, hε₁, γ, hγ, hγ1, hlifted⟩ := Model.lifted_uniform
  let M : ℝ := 100 / γ
  have hM : 100 ≤ M := by
    unfold M
    rw [le_div_iff₀ hγ]
    nlinarith
  have hMpos : 0 < M := by linarith
  let r : ℝ := 1 / (8 * M^2)
  obtain ⟨K, hK⟩ := exists_nat_gt (24 / r)
  let L : ℝ := ((K + 1 : ℕ) : ℝ)^2
  have hLpos : 0 < L := by unfold L; positivity
  let η₀ : ℝ := min (1 / 10000) (min ε₁ (1 / (8192 * M^8 * L)))
  have hη₀ : 0 < η₀ := lt_min (by norm_num) (lt_min hε₁ (by positivity))
  let δ : ℝ := η₀ / 20
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (20 / η₀)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [eventually_ge_atTop (max 2 N)] with n hn A hA hgp
  by_contra! hbad
  have hn2 : 2 ≤ #A := by rw [hA]; exact (le_max_left 2 N).trans hn
  have hne : A.Nonempty := card_pos.mp (by omega)
  have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right 2 N).trans hn
  have hnr : 20 / η₀ < (n : ℝ) := hN.trans_le hnN
  have hnpos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hnr
  have hinv : 1 / (#A : ℝ) < η₀ / 20 := by
    rw [hA, div_lt_iff₀ hnpos]
    have hmul := (div_lt_iff₀ hη₀).mp hnr
    linarith
  let ε := δ + 1 / (#A : ℝ)
  have h9ε : 9 * ε < η₀ := by
    unfold ε δ
    linarith
  have h9_small : 9 * ε ≤ 1 / 10000 := h9ε.le.trans (min_le_left _ _)
  have h9_ε₁ : 9 * ε ≤ ε₁ := h9ε.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h9_low : 9 * ε < 1 / (8192 * M^8 * L) :=
    h9ε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hbad' : (#(bad A) : ℝ) < δ * (#A : ℝ)^2 := by
    rw [hA]
    exact hbad
  have hd : Dense A ε := dense_of_bad hne hbad'
  obtain ⟨B, ⟨m⟩⟩ := make_model hn2 hgp hd h9_small
  have hl : m.Lifted γ := hlifted m h9_ε₁
  obtain ⟨F⟩ := m.make_frame hγ hγ1 hl
  have hup : F.T ≤ 1 + 2 / 3 * (9 * ε) * M^2 := F.energy_upper
  have hlo : 1 - 2 / 3 * (9 * ε) * M^2 + 1 / (3072 * M^6 * L) ≤ F.T := F.energy_lower hM K hK
  have hineq : 1 / (3072 * M^6 * L) ≤ 4 / 3 * (9 * ε) * M^2 := by linarith only [hup, hlo]
  have hcontra : 4 / 3 * (9 * ε) * M^2 < 1 / (3072 * M^6 * L) := by
    have hmul := mul_lt_mul_of_pos_right h9_low (show 0 < 4 / 3 * M^2 by positivity)
    have hval : 1 / (8192 * M^8 * L) * (4 / 3 * M^2) = 1 / (6144 * M^6 * L) := by
      field_simp [hMpos.ne', hLpos.ne']
      ring
    have hlt : 1 / (6144 * M^6 * L) < 1 / (3072 * M^6 * L) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [pow_pos hMpos 6, hLpos]
    linarith only [hmul, hval, hlt]
  linarith only [hineq, hcontra]

/-- A finite test for one pin which works for the entire tail of the denominator range.
The term `2 * m * #A` includes the loss from excluding the pin itself. -/
theorem common_pin {A : Finset ℝ²} (hA : InGeneralPosition A) (m : ℕ)
    (hB : 2 * m * #A + 6 * #A ^ 2 < m * #(bad A)) :
    ∃ x ∈ A, ∀ k : ℕ, m ≤ k → (k + 3) * #A < 3 * k * distinctDistancesFrom A x := by
  have hg := global_count A fun p hp => bisector_bound hA.1 (mem_offDiag.mp hp).2.2
  change 4 * (#A * (#A - 1)) + #(bad A) ≤ 2 * (#A * #A - #A)
    + 6 * ∑ x ∈ A, distinctDistancesFrom A x at hg
  rw [Nat.mul_sub, Nat.mul_one] at hg
  have hcount : 2 * (#A * #A) + #(bad A) ≤ 2 * #A + 6 * ∑ x ∈ A, distinctDistancesFrom A x := by
    have := Nat.le_mul_self #A
    omega
  have hpin : ∃ x ∈ A, (m + 3) * #A < 3 * m * distinctDistancesFrom A x := by
    by_contra! hf
    have hs : 3 * m * (∑ x ∈ A, distinctDistancesFrom A x) ≤ #A * ((m + 3) * #A) := by
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ _x ∈ A, (m + 3) * #A := Finset.sum_le_sum hf
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    linarith only [hB, hs, Nat.mul_le_mul_left m hcount]
  obtain ⟨x, hx, hd⟩ := hpin
  refine ⟨x, hx, ?_⟩
  intro k hk
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hle : #A ≤ 3 * distinctDistancesFrom A x := by
    by_contra! h
    linarith only [hd, Nat.mul_le_mul_left m h.le, Nat.zero_le #A]
  linarith only [hd, Nat.mul_le_mul_left u hle]

/-- There is a single positive integer threshold for both set size and denominator.
Once the size reaches it, a single point works for every such denominator. -/
theorem uniform_threshold :
    ∃ m : ℕ, 0 < m ∧ ∀ A : Finset ℝ², m ≤ #A → InGeneralPosition A →
      ∃ x ∈ A, ∀ k : ℕ, m ≤ k → (k + 3) * #A < 3 * k * distinctDistancesFrom A x := by
  obtain ⟨δ, hδ, hev⟩ := sparse_bisectors
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  obtain ⟨r, hr⟩ := exists_nat_gt (8 / δ)
  let m := max r N
  have hmr : 8 / δ < (m : ℝ) := hr.trans_le (by exact_mod_cast le_max_left r N)
  have hm0 : 0 < m := by
    have hpos : 0 < (m : ℝ) := lt_trans (by positivity) hmr
    exact_mod_cast hpos
  refine ⟨m, hm0, ?_⟩
  intro A hn hA
  have hn0 : 0 < #A := hm0.trans_le hn
  have hb := hN #A ((le_max_right r N).trans hn) A rfl hA
  have hbig : 8 * (#A : ℝ)^2 < (m : ℝ) * (#(bad A) : ℝ) := calc
    _ < (m : ℝ) * δ * (#A : ℝ)^2 := mul_lt_mul_of_pos_right ((div_lt_iff₀ hδ).mp hmr) (by positivity)
    _ = (m : ℝ) * (δ * (#A : ℝ)^2) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  have hbNat : 8 * #A^2 < m * #(bad A) := by exact_mod_cast hbig
  apply common_pin hA m
  linarith only [hbNat, Nat.mul_le_mul_right #A hn]

end
end Erdos654GP

theorem OMA.solution : OMA.R_Erdos654_erdos_654_variants_general_position_R2.H2 := by
  obtain ⟨m, hm, h⟩ := Erdos654GP.uniform_threshold
  refine ⟨m, hm, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop m] with n hn A hA hgp
  subst n
  obtain ⟨x, hx, hxk⟩ := h A hn hgp
  exact ⟨x, hx, hxk m le_rfl⟩
